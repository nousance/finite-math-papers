module

public import Review.CorankLowProof.Star
public import Review.CorankLowProof.Many

@[expose] public section

/-! # Which tables occur at rank `r` -/

noncomputable section
namespace CorankLow

open Finset Matrix
open FiniteMath.Verification.ProductSplit (Stable Clique board Embeds Split Band)
open scoped Classical

variable {m n a b r : ℕ}

/-- The sizes of the table of a graph with a clique part of `k` vertices. -/
structure Sizes (r k S K : ℕ) : Prop where
  pos : 1 ≤ k
  room : k + 5 ≤ r
  largeS : r < S
  largeK : r < K
  first : S * K ≤ 2 * (r - 1) * (2^(r-2) + 1)
  later : 2 ≤ k → S * K ≤ (r - k) * (2^(r-k-1) + k) * 2^k ∧ 2 * (r-1) < S ∧ 2 * (r-1) < K
  one : k = 1 → K ≤ 2 * (r-1) - 1 ∧ ∃ t, S ≤ 2^(r-2) + 2^t ∧ 2 * t + 3 < r - 1

def SignRowsB {a b : ℕ} (T : Fin a → Fin b → Bool) : Prop :=
  FiniteMath.Verification.ProductComplete.SignRows (mat T)

/-- A table of small weight. -/
def Light (r : ℕ) (x : Rows m n) : Prop :=
  ∃ (a b : ℕ) (T : Fin a → Fin b → Bool), Reduced x T ∧ SignRowsB T ∧ SignRowsB (tr T) ∧
    a * b ≤ 3 * (r+1) * 2^(r-3) ∧ 16 * a ≤ 5 * 2^r ∧ 16 * b ≤ 5 * 2^r

/-- The array comes from the table of a graph that is not the star. -/
def Graphic (r : ℕ) (x : Rows m n) : Prop :=
  ∃ (k : ℕ) (E : Fin k → Fin (r-1) → Bool), Built x (bd (std k E)) ∧
    Sizes r k (Fintype.card (Stable (std k E))) (Fintype.card (Clique (std k E)))

theorem types_built {x : Rows m n} {T : Fin a → Fin b → Bool} (h : Built x T) : types x ≤ a := by
  obtain ⟨f, g, s, t, e⟩ := h
  have : x = build f s fun p j => xor (t j) (T p (g j)) := funext fun i => funext fun j => e i j
  rw [this]
  exact (types_build_le f s _).trans (by simp)

theorem types_image {I P J : Type} [Fintype I] (f : I → P) (s : I → Bool) (V : P → J → Bool) :
    types (build f s V) ≤ #(univ.image f) := by
  have : build f s V = build (P := ↥(univ.image f)) (fun i => ⟨f i, mem_image_of_mem _ (mem_univ _)⟩)
      s fun p => V p.1 := rfl
  rw [this]
  exact (types_build_le _ _ _).trans (by simp)

theorem distinct' {T : Fin a → Fin b → Bool} (h : Distinct T) (hb : 0 < b) :
    FiniteMath.Verification.ProductSplit.Distinct (mat T).row := by
  refine ⟨fun i j e => h i j (Or.inl (vec_inj (funext e))), fun i j e => ?_⟩
  have s : Same (T i) (T j) := Or.inr (vec_inj (by rw [vec_not]; exact funext e))
  obtain rfl := h i j s
  have := e ⟨0, hb⟩
  change sg _ = -sg _ at this
  exact sg_ne (T i ⟨0, hb⟩) (by linarith)

theorem band_grow {r : ℕ} : ∀ k, 2 ≤ k → k + 1 ≤ r → 4 * (r - 1) ≤ (r - k + 1) * 2^k
  | 0, h, _ => by omega
  | 1, h, _ => by omega
  | 2, _, _ => by
    have : r - 2 + 1 = r - 1 := by omega
    rw [this]; omega
  | k+3, _, h => by
    refine (band_grow (k+2) (by omega) (by omega)).trans ?_
    obtain ⟨d, rfl⟩ : ∃ d, r = k + 4 + d := ⟨r - (k+4), by omega⟩
    rw [show k + 4 + d - (k + 2) + 1 = d + 3 by omega, show k + 4 + d - (k + 3) + 1 = d + 2 by omega,
      pow_succ 2 (k+2)]
    nlinarith [Nat.two_pow_pos (k+2)]

theorem half (hr : 16 ≤ r) {x : Rows m n} (rk : (mat x).rank = r)
    (tx : r < types x) (ty : r < types (tr x)) {T : Fin a → Fin b → Bool} (red : Reduced x T)
    (R : SignRowsB T) (C : SignRowsB (tr T)) (ab : b ≤ a) :
    tr x ∈ famH (r+1) n m ∨ tr x ∈ famJ (r-1) n m ∨ tr x ∈ Miss (r-1) n m ∨ Light r x ∨
      Graphic r x := by
  have ha : r < a := tx.trans_le (types_built red.built)
  have hb : r < b := ty.trans_le (types_built red.built.tr)
  have rT : (mat T).rank = r := red.rank.trans rk
  by_cases big : 5 * 2^r < 16 * a
  · left
    obtain ⟨rfl, τ, hτ, ob⟩ := many red.rows red.cols rT hb big
    obtain ⟨f, g, s, t, e⟩ := red.built
    let V : Fin (r+1) → Fin m → Bool := fun p i => xor (s i) (T (f i) p)
    have ex : tr x = build g t V := funext fun j => funext fun i => by
      change x i j = xor (t j) (xor (s i) (T (f i) (g j)))
      rw [e]
      cases s i <;> cases t j <;> simp
    have sur : Function.Surjective g := by
      have := types_image g t V
      rw [← ex] at this
      have full : univ.image g = univ := eq_univ_of_card _ (by
        have q := lt_of_lt_of_le ty this
        have q : r < #(univ.image g) := by convert q
        have := card_le_univ (univ.image g)
        rw [Fintype.card_fin] at this ⊢
        omega)
      intro p
      obtain ⟨j, -, hj⟩ := mem_image.1 (full ▸ mem_univ p : p ∈ univ.image g)
      exact ⟨j, hj⟩
    refine mem_fam.2 ⟨g, t, V, mem_filter.2 ⟨mem_univ _, τ, hτ, fun i => mem_Wr.2 ?_⟩, sur, ex⟩
    change rv τ ⬝ᵥ vec (fun p => xor (s i) (T (f i) p)) = 0
    rw [sg_smul, dotProduct_smul, mem_Wr.1 (ob (f i)), smul_zero]
  · by_cases sm : a * b ≤ 3 * (r+1) * 2^(r-3)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, T, red, R, C, sm, by omega, by omega⟩)))
    · obtain ⟨h, rfl⟩ : ∃ h, r = h + 1 := ⟨r - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      have comp := FiniteMath.Verification.ProductSplit.completion (mat T) h (by omega)
        (mat_signs T) (distinct' red.rows (by omega)) (distinct' red.cols (by omega)) rT.le
        (by rw [Fintype.card_fin]; omega) (by simpa using ab) (by
          simp only [Fintype.card_fin]
          rw [show h + 1 - 3 = h - 2 by omega] at sm
          have : (h+2)*3*2^(h-2) = 3*(h+1+1)*2^(h-2) := by ring
          omega)
      obtain ⟨q, k, V, fV, g, C', hV, sp, hC, em, band, -⟩ := comp
      rw [Fintype.card_fin] at band
      obtain ⟨q5, k1, qk, low, -⟩ := band
      obtain ⟨E, bT, aS, bK⟩ := embeds_std hV sp hC em
      have bx := red.built.trans bT
      have eq1 : q + 1 = h + 1 - k + 1 := by omega
      rw [eq1] at low
      have low : 3 * ((h + 1 - k + 1) * 2^k) < 4 * b := by rw [← mul_assoc]; exact low
      -- the product bounds
      have p1 := board_product k E (l := 1) (by omega) (by omega) (by omega)
      have pk := board_product k E (l := k) (by omega) (by omega) (by omega)
      have first : Fintype.card (Stable (std k E)) * Fintype.card (Clique (std k E)) ≤
          2 * (h + 1 - 1) * (2^(h+1-2) + 1) := by
        refine p1.trans (le_of_eq ?_)
        rw [show h + 1 - 1 - 1 = h + 1 - 2 by omega]
        ring
      have lS : h + 1 < Fintype.card (Stable (std k E)) := by omega
      have lK : h + 1 < Fintype.card (Clique (std k E)) := by omega
      by_cases k2 : 2 ≤ k
      · have gr := band_grow (r := h+1) k k2 (by omega)
        have gS : 2 * (h + 1 - 1) < Fintype.card (Stable (std k E)) := by omega
        have gK : 2 * (h + 1 - 1) < Fintype.card (Clique (std k E)) := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, E, bx, k1, by omega, lS, lK, first,
          fun _ => ⟨pk, gS, gK⟩, fun e => by omega⟩)))
      · obtain rfl : k = 1 := by omega
        obtain ⟨t, sS, sK, st⟩ := one_sizes (show 1 ≤ h by omega) E
        rcases Nat.eq_zero_or_pos t with t0 | t1
        · rcases star_cases (by omega) (st t0) bx rk with s | s
          · exact Or.inr (Or.inl s)
          · exact Or.inr (Or.inr (Or.inl s))
        · have oK : Fintype.card (Clique (std 1 E)) ≤ 2 * (h + 1 - 1) - 1 := by omega
          have oS : Fintype.card (Stable (std 1 E)) ≤ 2^(h+1-2) + 2^t := by
            rw [show h + 1 - 2 = h - 1 by omega]
            exact sS
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨1, E, bx, k1, by omega, lS, lK, first,
            fun e => by omega, fun _ => ⟨oK, t, oS, by omega⟩⟩)))

/-- All arrays of rank `r` with more than `r` types on each side. -/
theorem all_cases (hr : 16 ≤ r) (hm : 0 < m) (hn : 0 < n) {x : Rows m n} (rk : (mat x).rank = r)
    (tx : r < types x) (ty : r < types (tr x)) :
    (x ∈ famH (r+1) m n ∨ tr x ∈ famH (r+1) n m) ∨ (x ∈ famJ (r-1) m n ∨ tr x ∈ famJ (r-1) n m) ∨
      (x ∈ Miss (r-1) m n ∨ tr x ∈ Miss (r-1) n m) ∨ Light r x ∨
      (Graphic r x ∨ Graphic r (tr x)) := by
  obtain ⟨a, b, T, red, R, C⟩ := exists_complete x hm hn
  rcases le_total b a with ab | ab
  · rcases half hr rk tx ty red R C ab with h | h | h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · rcases half (x := tr x) hr (by rw [rank_tr, rk]) ty tx red.tr C R ab with h | h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
    · obtain ⟨a, b, T, red, R, C, h1, h2, h3⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, a, tr T, red.tr, C, R, by rwa [mul_comm], h3, h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

end CorankLow
