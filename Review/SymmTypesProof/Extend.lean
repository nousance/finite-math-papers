module

public import Review.SymmTypesProof.Table
public import Mathlib.Data.Complex.Basic

@[expose] public section

/-! # Extending any core of nearly the right rank -/

noncomputable section
namespace FiniteMath.SymmTypes
open Finset Matrix Module
open scoped Classical

/-- The three models. -/
inductive Kind | free | hollow | alternating

/-- Transpose sign. -/
def Kind.sign : Kind → ℂ
  | .alternating => -1
  | _ => 1

/-- Allowed diagonal entries. -/
def Kind.diag (L : Finset ℂ) : Kind → ℂ → Prop
  | .free => fun x => x ∈ L
  | _ => fun x => x = 0

theorem Kind.sign_sq (k : Kind) : k.sign * k.sign = 1 := by cases k <;> simp [Kind.sign]

theorem Kind.sign_diag (L : Finset ℂ) (k : Kind) {x : ℂ} (h : k.diag L x) : k.sign * x = x := by
  cases k <;> simp_all [Kind.sign, Kind.diag]

variable {L : Finset ℂ}

/-- A table with letters in `L`. -/
abbrev tab (k : Kind) (n : ℕ) (ω : ℕ → ℕ → ↥L) (δ : ℕ → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  mat (Subtype.val : ↥L → ℂ) k.sign n ω δ

theorem tab_transpose (k : Kind) (n : ℕ) (ω : ℕ → ℕ → ↥L) (δ : ℕ → ℂ) (hδ : ∀ i < n, k.diag L (δ i)) :
    (tab k n ω δ)ᵀ = k.sign • tab k n ω δ :=
  mat_transpose _ k.sign_sq n ω δ fun i hi => k.sign_diag L (hδ i hi)

theorem cnt_add (q u : ℕ) (ω : ℕ → ℕ → ↥L) (a : ↥L) : cnt (q+u) ω a ≤ cnt q ω a + u*(q+u) := by
  rw [cnt_new (Nat.le_add_right q u)]
  refine Nat.add_le_add_left ?_ _
  refine (card_le_card (t := range (q+u) ×ˢ Ico q (q+u)) fun e he => ?_).trans (by simp [mul_comm])
  simp only [mem_filter, mem_prs, mem_product, mem_range, mem_Ico] at he ⊢
  omega

theorem rank_le_visible {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) : P.rank ≤ SymmLaws.visible P c := by
  have : P = fromCols (P - Matrix.of fun _ _ => c) (Matrix.of fun (_ : Fin N) (_ : Unit) => c) *
      fromRows (1 : Matrix (Fin N) (Fin N) ℂ) (Matrix.of fun (_ : Unit) (_ : Fin N) => (1:ℂ)) := by
    rw [fromCols_mul_fromRows, Matrix.mul_one]
    ext i j
    simp [Matrix.mul_apply]
  unfold SymmLaws.visible
  conv_lhs => rw [this]
  exact rank_mul_le_left _ _

theorem visible_le {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) : SymmLaws.visible P c ≤ P.rank + 2 := by
  unfold SymmLaws.visible
  have h1 := rank_cols_le (P - Matrix.of fun _ _ => c) (Matrix.of fun (_ : Fin N) (_ : Unit) => c)
  have h2 : (P - Matrix.of fun _ _ => c).rank ≤ P.rank + 1 := by
    rw [sub_eq_add_neg]
    refine (rank_add _ _).trans (Nat.add_le_add_left ?_ _)
    have := rank_classes (univ : Finset Unit) (-(Matrix.of fun _ _ => c) : Matrix (Fin N) (Fin N) ℂ) (fun _ => ()) (fun _ => mem_univ _)
      (fun _ _ => -c) fun i j => by simp
    simpa using this
  simp at h1
  omega

/-- Join `u ≥ 3` vertices to a symmetric table with a rank gain that is exactly known. -/
theorem join_table (hL : 2 ≤ L.card) (k : Kind) (hk : k ≠ .alternating) {N u : ℕ} (hu : 3 ≤ u) (ω : ℕ → ℕ → ↥L) (δ : ℕ → ℂ)
    (hδ : ∀ i < N, k.diag L (δ i)) (c : ℂ) (hc : c ∈ L) (h0 : (0:ℂ) ∈ L → c = 0) :
    ∃ (ω' : ℕ → ℕ → ↥L) (δ' : ℕ → ℂ), (∀ i j, i < j → j < N → ω' i j = ω i j) ∧ (∀ i < N + u, k.diag L (δ' i)) ∧
      (tab k (N+u) ω' δ').rank = SymmLaws.visible (tab k N ω δ) c + u := by
  have sg : k.sign = 1 := by cases k <;> simp_all [Kind.sign]
  have hs : (tab k N ω δ).IsSymm := by
    have := tab_transpose k N ω δ hδ
    rwa [sg, one_smul] at this
  obtain ⟨A, hA, hr⟩ := SymmLaws.short_completion (u := u) L hL (decide (k = .hollow)) c hc h0 _ hs hu
  have hr' := SymmLaws.join_upper (tab k N ω δ) hs A c
  obtain ⟨A1, A2, A3⟩ := hA
  let ω' : ℕ → ℕ → ↥L := fun i j => if j < N then ω i j else if h : N ≤ i ∧ i < j ∧ j < N + u then
    ⟨A ⟨i-N, by omega⟩ ⟨j-N, by omega⟩, A2 _ _ (by intro h'; have := congrArg Fin.val h'; simp at this; omega)⟩ else ⟨c, hc⟩
  let δ' : ℕ → ℂ := fun i => if i < N then δ i else if h : i - N < u then A ⟨i-N, h⟩ ⟨i-N, h⟩ else 0
  have old : ∀ i j, i < j → j < N → ω' i j = ω i j := fun i j _ h => by simp [ω', h]
  have old' : ∀ i < N, δ' i = δ i := fun i h => by simp [δ', h]
  refine ⟨ω', δ', old, fun i hi => ?_, ?_⟩
  · by_cases h : i < N
    · rw [old' i h]; exact hδ i h
    · have h1 : i - N < u := by omega
      have := A3 ⟨i-N, h1⟩
      simp only [δ', h, ite_false, h1, dite_true]
      cases k <;> simp_all [Kind.diag]
  · have key : (tab k (N+u) ω' δ').submatrix finSumFinEquiv finSumFinEquiv = SymmLaws.join (tab k N ω δ) A c := by
      rw [tab, mat_blocks]
      unfold SymmLaws.join
      have cr : ∀ (i : Fin N) (j : Fin u), (ω' i (N+j) : ℂ) = c := fun i j => by
        have h1 : ¬ N + j.1 < N := by omega
        have h2 : ¬ (N ≤ i.1 ∧ i.1 < N + j.1 ∧ N + j.1 < N + u) := by omega
        simp only [ω', h1, ite_false, h2, dite_false]
      congr 1
      · exact mat_congr _ _ old old'
      · ext i j; simp only [of_apply, cr]
      · ext i j; simp only [of_apply, cr, sg, one_mul]
      · have en : ∀ i j : Fin u, i < j → (ω' (N+i) (N+j) : ℂ) = A i j := fun i j h => by
          have h1 : ¬ N + j.1 < N := by omega
          have h2 : N ≤ N + i.1 ∧ N + i.1 < N + j.1 ∧ N + j.1 < N + u := by omega
          simp only [ω', h1, ite_false, h2, and_self, dite_true]
          congr 1 <;> exact Fin.ext (by simp)
        ext i j
        simp only [mat, of_apply]
        rcases lt_trichotomy i j with h | h | h
        · simp only [h, ite_true, en]
        · subst h
          have h1 : ¬ N + i.1 < N := by omega
          have h2 : N + i.1 - N < u := by omega
          simp only [lt_irrefl, ite_false, δ', h1, h2, dite_true]
          congr 1 <;> exact Fin.ext (by simp)
        · simp only [h, h.not_gt, ite_true, ite_false, en, sg, one_mul]
          exact A1.apply i j
    rw [← rank_submatrix _ finSumFinEquiv finSumFinEquiv, key]
    exact le_antisymm hr' hr

/-- Adding zero rows and columns. -/
theorem pad_table (k : Kind) {N u : ℕ} (ω : ℕ → ℕ → ↥L) (δ : ℕ → ℂ) (h0 : (0:ℂ) ∈ L) (hδ : ∀ i < N, k.diag L (δ i)) :
    ∃ (ω' : ℕ → ℕ → ↥L) (δ' : ℕ → ℂ), (∀ i j, i < j → j < N → ω' i j = ω i j) ∧ (∀ i < N + u, k.diag L (δ' i)) ∧
      (tab k (N+u) ω' δ').rank = (tab k N ω δ).rank := by
  refine ⟨fun i j => if j < N then ω i j else ⟨0, h0⟩, fun i => if i < N then δ i else 0, fun i j _ h => by simp [h], fun i _ => ?_, ?_⟩
  · by_cases h : i < N
    · simpa [h] using hδ i h
    · cases k <;> simp [h, Kind.diag, h0]
  · rw [← rank_submatrix _ finSumFinEquiv finSumFinEquiv, tab, mat_blocks]
    have e1 : mat (Subtype.val : ↥L → ℂ) k.sign N (fun i j => if j < N then ω i j else ⟨0, h0⟩) (fun i => if i < N then δ i else 0) = tab k N ω δ :=
      mat_congr _ _ (fun i j _ h => by simp [h]) fun i h => by simp [h]
    rw [e1]
    have e2 : fromBlocks (tab k N ω δ) (Matrix.of fun (i : Fin N) (j : Fin u) => (((if N + j.1 < N then ω i (N+j) else ⟨0, h0⟩ : ↥L)) : ℂ))
        (Matrix.of fun (j : Fin u) (i : Fin N) => k.sign * (((if N + j.1 < N then ω i (N+j) else ⟨0, h0⟩ : ↥L)) : ℂ))
        (mat (Subtype.val : ↥L → ℂ) k.sign u (fun i j => if N + j < N then ω (N+i) (N+j) else ⟨0, h0⟩) fun i => if N + i < N then δ (N+i) else 0) =
        (fromRows (1 : Matrix (Fin N) (Fin N) ℂ) 0) * tab k N ω δ * (fromCols (1 : Matrix (Fin N) (Fin N) ℂ) (0 : Matrix (Fin N) (Fin u) ℂ)) := by
      ext (i | i) (j | j)
      · simp [fromRows_mul]
      · simp [mul_fromCols]
      · simp [fromRows_mul]
      · simp [mat, fromRows_mul]
    rw [e2]
    refine le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)) ?_
    rw [← e2]
    have : tab k N ω δ = (fromBlocks (tab k N ω δ) (Matrix.of fun (i : Fin N) (j : Fin u) => (((if N + j.1 < N then ω i (N+j) else ⟨0, h0⟩ : ↥L)) : ℂ))
        (Matrix.of fun (j : Fin u) (i : Fin N) => k.sign * (((if N + j.1 < N then ω i (N+j) else ⟨0, h0⟩ : ↥L)) : ℂ))
        (mat (Subtype.val : ↥L → ℂ) k.sign u (fun i j => if N + j < N then ω (N+i) (N+j) else ⟨0, h0⟩) fun i => if N + i < N then δ (N+i) else 0)).submatrix Sum.inl Sum.inl := by
      ext i j; rfl
    conv_lhs => rw [this]
    exact rank_submatrix_le _ _ _

/-- Any core with rank in a window extends to order `n = N + B`, rank `T` and the prescribed counts. -/
theorem extend (hL : 2 ≤ L.card) (k : Kind) (h0 : k = .alternating → (0:ℂ) ∈ L) {N B p T : ℕ} (ω : ℕ → ℕ → ↥L) (δ : ℕ → ℂ)
    (hδ : ∀ i < N, k.diag L (δ i)) (hT : T ≤ N + B) (hp : p ≤ B)
    (hr1 : T + 3 ≤ 2*B + (tab k N ω δ).rank) (hr2 : 2*B + (tab k N ω δ).rank + 2 ≤ T + p)
    (hpar : k = .alternating → Even T ∧ Even (tab k N ω δ).rank)
    (m : ↥L → ℕ) (hm : ∑ a, m a = (N+B).choose 2) (hc : ∀ a, cnt N ω a + p*(N+B) + (N+B) ≤ m a)
    (hB : L.card * (N+B) ≤ (B-p).choose 2) :
    ∃ (ω' : ℕ → ℕ → ↥L) (δ' : ℕ → ℂ), (∀ i j, i < j → j < N → ω' i j = ω i j) ∧ (∀ i < N + B, k.diag L (δ' i)) ∧
      (tab k (N+B) ω' δ').rank = T ∧ ∀ a, cnt (N+B) ω' a = m a := by
  -- first the vertices that repair rank and parity
  have step : ∃ (v : ℕ) (ω₁ : ℕ → ℕ → ↥L) (δ₁ : ℕ → ℂ), v ≤ p ∧ (∀ i j, i < j → j < N → ω₁ i j = ω i j) ∧ (∀ i < N + v, k.diag L (δ₁ i)) ∧
      (tab k (N+v) ω₁ δ₁).rank + 2*(B-v) = T := by
    by_cases hk : k = .alternating
    · obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hpar hk
      obtain ⟨ω₁, δ₁, h1, h2, h3⟩ := pad_table (u := B + y - x) k ω δ (h0 hk) hδ
      exact ⟨B + y - x, ω₁, δ₁, by omega, h1, h2, by rw [h3]; omega⟩
    · obtain ⟨c, hc, hc0⟩ : ∃ c ∈ L, (0:ℂ) ∈ L → c = 0 := by
        by_cases h : (0:ℂ) ∈ L
        · exact ⟨0, h, fun _ => rfl⟩
        · obtain ⟨c, hc⟩ := Finset.card_pos.1 (show 0 < L.card by omega)
          exact ⟨c, hc, fun h' => absurd h' h⟩
      have v1 := rank_le_visible (tab k N ω δ) c
      have v2 := visible_le (tab k N ω δ) c
      obtain ⟨ω₁, δ₁, h1, h2, h3⟩ := join_table hL k hk (u := 2*B + SymmLaws.visible (tab k N ω δ) c - T) (by omega) ω δ hδ c hc hc0
      exact ⟨_, ω₁, δ₁, by omega, h1, h2, by rw [h3]; omega⟩
  obtain ⟨v, ω₁, δ₁, hv, h1, h2, h3⟩ := step
  have e : N + B = (N + v) + (B - v) := by omega
  have two : ∃ c d : ↥L, (c:ℂ) ≠ d := by
    obtain ⟨c, hc, d, hd, h⟩ := Finset.one_lt_card.1 (show 1 < L.card by omega)
    exact ⟨⟨c, hc⟩, ⟨d, hd⟩, h⟩
  let δ' : ℕ → ℂ := fun i => if i < N + v then δ₁ i else if k = .free then (two.choose : ℂ) else 0
  have dδ : ∀ i < N + v, δ' i = δ₁ i := fun i hi => by simp [δ', hi]
  have re : mat (Subtype.val : ↥L → ℂ) k.sign (N+v) ω₁ δ' = tab k (N+v) ω₁ δ₁ := mat_congr _ _ (fun _ _ _ _ => rfl) dδ
  obtain ⟨ω', g1, g2, g3⟩ := last_hubs (H := B - v) (Subtype.val : ↥L → ℂ) two k.sign_sq ω₁ δ' (fun i hi => by
      rw [dδ i hi]; exact k.sign_diag L (h2 i hi))
    (by rw [re]; omega) m (by rw [hm, e]) (fun a => by
      have := cnt_add N v ω₁ a
      rw [cnt_congr h1] at this
      have h4 := hc a
      have : v * (N+v) ≤ p * (N+B) := Nat.mul_le_mul hv (by omega)
      omega) (by
      rw [Fintype.card_coe]
      calc L.card * (N+v) ≤ L.card * (N+B) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ (B-p).choose 2 := hB
        _ ≤ _ := Nat.choose_le_choose 2 (by omega))
  rw [re, h3] at g3
  refine ⟨ω', δ', fun i j hij hj => (g1 i j hij (by omega)).trans (h1 i j hij hj), fun i hi => ?_, by rw [e]; exact g3, fun a => by rw [e]; exact g2 a⟩
  by_cases h : i < N + v
  · rw [dδ i h]; exact h2 i h
  · cases k <;> simp [δ', h, Kind.diag]

end FiniteMath.SymmTypes
