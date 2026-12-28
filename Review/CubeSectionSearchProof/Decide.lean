module

public import Review.CubeSectionSearchProof.Certs
public import Review.CubeSectionStrictProof.Assemble
public import Review.CubeSectionRateProof.RateSizes

@[expose] public section
/-! # Deciding membership in the two sets of densities -/

namespace CubeSearch
open Finset
open scoped Classical

/-- A dimension that suffices for `a / b`. -/
def big (b : ℕ) : ℕ := 4*b*b + 2^(4*b*b) * ((2^(4*b*b) + 1) * b + 2^(4*b*b))

lemma prim_big : Primrec big := by
  change Primrec fun b => 4*b*b + 2^(4*b*b) * ((2^(4*b*b) + 1) * b + 2^(4*b*b))
  prim

lemma pbig {α : Type} [Primcodable α] {f : α → ℕ} (h : Primrec f) : Primrec fun a => big (f a) := prim_big.comp h
macro_rules | `(tactic| prim_step) => `(tactic| with_reducible refine pbig ?_)

section
variable {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
include ha hb

lemma big_controls : (4:ℝ) < ((a:ℝ)/b)^2 * (4 + ((4*b*b : ℕ) + 1)) := by
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (1:ℝ) ≤ (a:ℝ)^2 := one_le_pow₀ h1
  rw [div_pow, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
  push_cast
  nlinarith

lemma big_cut : CubeStrict.Cut ((a:ℝ)/b) ((2^(4*b*b) + 1) * b) (2^(4*b*b)) := by
  have h := CubeStrict.rational_ones ha hb (2^(4*b*b) + 1)
  have h2 : CubeStrict.Cut ((a:ℝ)/b) ((2^(4*b*b) + 1) * Nat.clog 2 (b+1)) (2^(4*b*b)) := h
  refine h2.mono (Nat.mul_le_mul_left _ ?_)
  exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self
end

lemma bdd {K : ℕ} {Q : ℕ → ℕ → Prop} (mono : ∀ x B B', B ≤ B' → Q x B → Q x B')
    (h : ∀ x < K, ∃ B, Q x B) : ∃ B, ∀ x < K, Q x B := by
  induction K with
  | zero => exact ⟨0, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  | succ K ih =>
    obtain ⟨B, hB⟩ := ih fun x hx => h x (by omega)
    obtain ⟨B', hB'⟩ := h K (by omega)
    refine ⟨max B B', fun x hx => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | rfl
    · exact mono _ _ _ (le_max_left _ _) (hB x hx)
    · exact mono _ _ _ (le_max_right _ _) hB'

lemma pt_sum {n : ℕ} (y : ℕ) (f : Fin n → ℚ) : ∑ i, f i * bit y i = ∑ i ∈ pt n y, f i := by
  rw [pt, sum_filter]
  exact sum_congr rfl fun i _ => by rcases bit_le y i with h | h <;> simp [h]

/-- The positive sizes of sections in terms of certificates. -/
lemma sizes_iff {n q : ℕ} (hq : 0 < q) : q ∈ CubeSections.linearSizes n ↔
    ∃ c < 2^(2^n), cnt n c = q ∧ ∀ x < 2^n, bit c x = 1 ∨ ∃ t : Tc, TCert t n c x := by
  constructor
  · intro h
    obtain ⟨J, _, A, b, rfl⟩ := CubeRate.sizes_tests (CubeSections.linear_subset n h)
    obtain ⟨c, hc, hc'⟩ := exists_bits (2^n) fun x => pt n x ∈ CubeRate.sols A b
    refine ⟨c, hc, cnt_eq _ hc', fun x hx => ?_⟩
    by_cases h1 : bit c x = 1
    · exact Or.inl h1
    right
    have h2 : pt n x ∉ CubeRate.sols A b := fun h => h1 ((hc' x hx).mpr h)
    rw [CubeRate.mem_sols] at h2
    push Not at h2
    obtain ⟨j, hj⟩ := h2
    have hf : ∀ y, ∑ i, (fun o : Option (Fin n) => o.elim (b j) (A j)) i * vec n y i = b j + ∑ i ∈ pt n y, A j i := by
      intro y; rw [vec_dot, ← pt_sum]; rfl
    refine tcert_of_form (fun o => o.elim (b j) (A j)) (fun y hy hcy => ?_) ?_
    · rw [hf]; exact (CubeRate.mem_sols A b _).mp ((hc' y hy).mp hcy) j
    · rw [hf]; tauto
  · rintro ⟨c, hc, rfl, h⟩
    have h1 : ∀ x : Fin (2^n), ∃ t : Tc, bit c x = 1 ∨ TCert t n c x := fun x => by
      rcases h x x.2 with h | ⟨t, ht⟩
      · exact ⟨default, Or.inl h⟩
      · exact ⟨t, Or.inr ht⟩
    choose t ht using h1
    let A : Fin (2^n) → Fin n → ℝ := fun j i => if bit c j = 1 then 0 else
      (((t j).2.1.getD i 0 : ℝ) - (t j).2.2.getD i 0) / (t j).1.2.2
    let b : Fin (2^n) → ℝ := fun j => if bit c j = 1 then 0 else (((t j).1.1 : ℝ) - (t j).1.2.1) / (t j).1.2.2
    have key : ∀ (j : Fin (2^n)) (y : ℕ), bit c j ≠ 1 →
        (CubeSections.bit (b j + ∑ i ∈ pt n y, A j i) ↔ TPass (t j) n y) := by
      intro j y hj
      have he : 1 ≤ (t j).1.2.2 := ((ht j).resolve_left hj).1
      have he0 : ((t j).1.2.2 : ℝ) ≠ 0 := by positivity
      have e1 : b j + ∑ i ∈ pt n y, A j i = (((t j).1.1 + ∑ i ∈ range n, (t j).2.1.getD i 0 * bit y i : ℕ) -
          ((t j).1.2.1 + ∑ i ∈ range n, (t j).2.2.getD i 0 * bit y i : ℕ) : ℝ) / (t j).1.2.2 := by
        simp only [A, b, hj, ite_false]
        rw [← sum_div, ← add_div, ← Fin.sum_univ_eq_sum_range (fun i => (t j).2.1.getD i 0 * bit y i),
          ← Fin.sum_univ_eq_sum_range (fun i => (t j).2.2.getD i 0 * bit y i), pt, sum_filter]
        congr 1
        push_cast
        have : ∀ i : Fin n, (if bit y i = 1 then ((t j).2.1.getD i 0 : ℝ) - (t j).2.2.getD i 0 else 0) =
            ((t j).2.1.getD i 0 : ℝ) * bit y i - (t j).2.2.getD i 0 * bit y i := by
          intro i; rcases bit_le y i with h | h <;> simp [h]
        simp only [this, sum_sub_distrib]; ring
      unfold CubeSections.bit TPass
      rw [e1, div_eq_zero_iff, div_eq_one_iff_eq he0]
      set P := (t j).1.1 + ∑ i ∈ range n, (t j).2.1.getD i 0 * bit y i
      set Q := (t j).1.2.1 + ∑ i ∈ range n, (t j).2.2.getD i 0 * bit y i
      constructor
      · rintro ((h | h) | h)
        · left; exact_mod_cast sub_eq_zero.mp h
        · exact absurd h he0
        · right; have : (P:ℝ) = Q + (t j).1.2.2 := by linarith
          exact_mod_cast this
      · rintro (h | h)
        · left; left; rw [h, sub_self]
        · right; rw [h]; push_cast; ring
    have hcnt : cnt n c = #(CubeSections.solutions univ A b) := by
      refine cnt_eq _ fun x hx => ?_
      rw [CubeSections.mem_solutions]
      constructor
      · intro hcx
        refine ⟨subset_univ _, fun j => ?_⟩
        by_cases hj : bit c j = 1
        · left; simp [A, b, hj]
        · exact (key j x hj).mpr (((ht j).resolve_left hj).2.1 x hx hcx)
      · rintro ⟨-, h2⟩
        by_contra hcx
        exact ((ht ⟨x, hx⟩).resolve_left hcx).2.2 ((key ⟨x, hx⟩ x hcx).mp (h2 ⟨x, hx⟩))
    rw [hcnt] at hq ⊢
    have := CubeSections.of_affine A b
    rw [Fintype.card_fin] at this
    exact CubeSections.linear_of_pos this hq

/-- The two sets, with the text of the statement file. -/
def sectionD : Set ℝ := {y | ∃ k, 1 ≤ k ∧ ∃ a ∈ CubeSections.linearSizes k, y = a / 2^k} ∪ {0}
def graphD : Set ℝ :=
  {y | ∃ k, ∃ a ∈ {q : ℕ | ∃ G : SimpleGraph (Fin k), q = {S : Finset (Fin k) | G.IsIndepSet (S : Set (Fin k))}.ncard},
    y = a / 2^k}

lemma section_dim {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : (a:ℝ)/b ∈ sectionD ↔
    ∃ c < 2^(2^big b), cnt (big b) c * b = a * 2^big b ∧
      ∀ x < 2^big b, bit c x = 1 ∨ ∃ t : Tc, TCert t (big b) c x := by
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have haR : (0:ℝ) < a := by exact_mod_cast ha
  have h1 : (a:ℝ)/b ∈ sectionD ↔ ∃ q ∈ CubeSections.linearSizes (big b), q * b = a * 2^big b := by
    constructor
    · rintro (⟨k, _, q, hq, h⟩ | h)
      · obtain ⟨q', hq', h'⟩ := CubeStrict.sections_at (by positivity) (big_controls ha hb) (big_cut ha hb) hq
          (by rw [h]; field_simp) (N := big b) le_rfl
        refine ⟨q', hq', ?_⟩
        rw [div_mul_eq_mul_div, eq_div_iff hbR.ne'] at h'
        exact_mod_cast h'
      · exact absurd h (div_pos haR hbR).ne'
    · rintro ⟨q, hq, h⟩
      refine Or.inl ⟨big b, ?_, q, hq, ?_⟩
      · unfold big; have := Nat.mul_pos hb hb; nlinarith [Nat.zero_le (2^(4*b*b) * ((2^(4*b*b) + 1) * b + 2^(4*b*b)))]
      · rw [div_eq_div_iff hbR.ne' (by positivity)]; exact_mod_cast h.symm
  rw [h1]
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨c, hc, rfl, h3⟩ := (sizes_iff (CubeSections.linear_pos hq)).mp hq
    exact ⟨c, hc, h, h3⟩
  · rintro ⟨c, hc, h, h3⟩
    refine ⟨_, (sizes_iff ?_).mpr ⟨c, hc, rfl, h3⟩, h⟩
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, zero_mul] at h
    have : 0 < a * 2^big b := by positivity
    omega

/-- The section densities are at most one. -/
lemma section_le {y : ℝ} (h : y ∈ sectionD) : y ≤ 1 := by
  rcases h with ⟨k, _, q, hq, rfl⟩ | h
  · obtain ⟨J, _, A, b, rfl⟩ := CubeRate.sizes_tests (CubeSections.linear_subset k hq)
    rw [div_le_one (by positivity)]
    have := card_le_univ (CubeRate.sols A b)
    rw [Fintype.card_finset, Fintype.card_fin] at this
    exact_mod_cast this
  · rw [Set.mem_singleton_iff.mp h]; norm_num

def dT (s : ℕ) : Tc := (Encodable.decode s : Option Tc).getD default
def dD (s : ℕ) : Dc := (Encodable.decode s : Option Dc).getD default
lemma dT_encode (t : Tc) : dT (Encodable.encode t) = t := by unfold dT; rw [Encodable.encodek]; rfl
lemma prim_dT : Primrec dT := pdec (β := Tc) pid
lemma dD_encode (t : Dc) : dD (Encodable.encode t) = t := by unfold dD; rw [Encodable.encodek]; rfl
lemma prim_dD : Primrec dD := pdec (β := Dc) pid

lemma pdT {α : Type} [Primcodable α] {f : α → ℕ} (h : Primrec f) : Primrec fun a => dT (f a) := prim_dT.comp h
lemma pdD {α : Type} [Primcodable α] {f : α → ℕ} (h : Primrec f) : Primrec fun a => dD (f a) := prim_dD.comp h
macro_rules | `(tactic| prim_step) => `(tactic| with_reducible first | refine pdT ?_ | refine pdD ?_)

def yes (p : ℕ × ℕ) (B : ℕ) : Prop := p.1 = 0 ∨ p.2 = 0 ∨
  ∃ c < 2^(2^big p.2), cnt (big p.2) c * p.2 = p.1 * 2^big p.2 ∧
    ∀ x < 2^big p.2, bit c x = 1 ∨ ∃ s < B, TCert (dT s) (big p.2) c x

def no (p : ℕ × ℕ) (B : ℕ) : Prop := ¬ p.1 = 0 ∧ ¬ p.2 = 0 ∧
  ∀ c < 2^(2^big p.2), cnt (big p.2) c * p.2 = p.1 * 2^big p.2 →
    ∃ x < 2^big p.2, ¬ bit c x = 1 ∧ ∀ χ < 2^(2^big p.2), ∃ s < B, DCert (dD s) (big p.2) c x χ

lemma prim_yes : PrimrecPred fun q : (ℕ × ℕ) × ℕ => yes q.1 q.2 := by unfold yes; prim

lemma prim_no : PrimrecPred fun q : (ℕ × ℕ) × ℕ => no q.1 q.2 := by unfold no; prim

/-- Membership in the set of section densities is decidable. -/
theorem sections_computable : ComputablePred fun p : ℕ × ℕ => (p.1:ℝ)/p.2 ∈ sectionD := by
  refine decide_by_search prim_yes prim_no ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ B (h | h | ⟨c, hc, h1, h2⟩)
    · right; dsimp only at h ⊢; rw [h]; simp
    · right; dsimp only at h ⊢; rw [h]; simp
    · dsimp only at *
      by_cases ha : a = 0
      · right; rw [ha]; simp
      by_cases hb : b = 0
      · right; rw [hb]; simp
      refine (section_dim (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)).mpr ⟨c, hc, h1, fun x hx => ?_⟩
      exact (h2 x hx).imp_right fun ⟨s, _, hs⟩ => ⟨_, hs⟩
  · rintro ⟨a, b⟩ B ⟨ha, hb, h⟩ hP
    dsimp only at *
    obtain ⟨c, hc, h1, h2⟩ := (section_dim (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)).mp hP
    obtain ⟨x, hx, hcx, h3⟩ := h c hc h1
    obtain ⟨t, ht⟩ := (h2 x hx).resolve_left hcx
    obtain ⟨χ, hχ, h4⟩ := not_both ht
    obtain ⟨s, _, hs⟩ := h3 χ hχ
    exact h4 _ hs
  · rintro ⟨a, b⟩ hP
    dsimp only at *
    by_cases ha : a = 0
    · exact ⟨0, Or.inl ha⟩
    by_cases hb : b = 0
    · exact ⟨0, Or.inr (Or.inl hb)⟩
    obtain ⟨c, hc, h1, h2⟩ := (section_dim (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)).mp hP
    obtain ⟨B, hB⟩ := bdd (K := 2^big b) (Q := fun x B => bit c x = 1 ∨ ∃ s < B, TCert (dT s) (big b) c x)
      (fun x B B' hBB => Or.imp_right fun ⟨s, hs, h⟩ => ⟨s, hs.trans_le hBB, h⟩)
      (fun x hx => by
        rcases h2 x hx with h | ⟨t, ht⟩
        · exact ⟨0, Or.inl h⟩
        · exact ⟨Encodable.encode t + 1, Or.inr ⟨_, Nat.lt_succ_self _, by rwa [dT_encode]⟩⟩)
    exact ⟨B, Or.inr (Or.inr ⟨c, hc, h1, hB⟩)⟩
  · rintro ⟨a, b⟩ hP
    dsimp only at *
    by_cases ha : a = 0
    · exact absurd (Or.inr (by rw [ha]; simp)) hP
    by_cases hb : b = 0
    · exact absurd (Or.inr (by rw [hb]; simp)) hP
    rw [section_dim (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)] at hP
    push Not at hP
    obtain ⟨B, hB⟩ := bdd (K := 2^(2^big b)) (Q := fun c B => cnt (big b) c * b = a * 2^big b →
        ∃ x < 2^big b, ¬ bit c x = 1 ∧ ∀ χ < 2^(2^big b), ∃ s < B, DCert (dD s) (big b) c x χ)
      (fun c B B' hBB h h' => by
        obtain ⟨x, hx, h1, h2⟩ := h h'
        exact ⟨x, hx, h1, fun χ hχ => (h2 χ hχ).imp fun s hs => ⟨hs.1.trans_le hBB, hs.2⟩⟩)
      (fun c hc => by
        by_cases h1 : cnt (big b) c * b = a * 2^big b
        · obtain ⟨x, hx, hcx, h2⟩ := hP c hc h1
          have h3 := one_of h2
          obtain ⟨B, hB⟩ := bdd (K := 2^(2^big b)) (Q := fun χ B => ∃ s < B, DCert (dD s) (big b) c x χ)
            (fun χ B B' hBB ⟨s, hs, h⟩ => ⟨s, hs.trans_le hBB, h⟩)
            (fun χ hχ => by
              obtain ⟨d, hd⟩ := h3 χ hχ
              exact ⟨Encodable.encode d + 1, _, Nat.lt_succ_self _, by rwa [dD_encode]⟩)
          exact ⟨B, fun _ => ⟨x, hx, hcx, hB⟩⟩
        · exact ⟨0, fun h => absurd h h1⟩)
    exact ⟨B, ha, hb, hB⟩

end CubeSearch
