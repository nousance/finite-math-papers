module

public import Review.SymmPrimeProof.Fejer

@[expose] public section

/-! # Close dimensions at two primes force short relations -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmPrime
open FiniteMath.SymmCount FiniteMath.SymmNaming Finset Module Matrix
open scoped Classical

/-- `M` serves in radix lifting for `p`, `K`, `η`. -/
def RadixAt (p : ℕ) (K η : ℝ) (M : ℕ) : Prop :=
  ∀ (t : ℕ) (Y : Finset (Fin t → ℤ)), Y.Nonempty → (∀ y ∈ Y, ∀ i, y i = 0 ∨ y i = 1) →
    SpreadOn p K (red p t) Y → ∀ m : ℕ, M ≤ m →
    (m:ℝ)^((finrank (ZMod p) (direction p (red p t) Y) : ℝ) - η*t) ≤ (sums m Y).card

theorem close {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {α η K : ℝ} (α0 : 0 < α) (η0 : 0 < η)
    {M : ℕ} (hM : RadixAt p K η M) (hB2 : 2 ≤ ⌊(q:ℝ)^α⌋₊)
    (hm2 : 2 ≤ (q:ℝ)/(4*⌊(q:ℝ)^α⌋₊)) (hlB : α/2 * Real.logb 2 q ≤ Real.logb 2 ⌊(q:ℝ)^α⌋₊)
    (hlq : 5/η ≤ Real.logb 2 q) (hmM : M ≤ ⌊(q:ℝ)/(4*⌊(q:ℝ)^α⌋₊)⌋₊)
    {t : ℕ} (Y : Finset (Fin t → ℤ)) (hY : Y.Nonempty) (h01 : ∀ y ∈ Y, ∀ i, y i = 0 ∨ y i = 1)
    (hs : SpreadOn p K (red p t) Y)
    (hd : |(finrank (ZMod q) (direction q (red q t) Y) : ℝ) -
      finrank (ZMod p) (direction p (red p t) Y)| ≤ η*t) :
    finrank (ZMod q) (direction q (red q t) Y) +
        finrank (ZMod q) (shortWords ⌊(q:ℝ)^α⌋₊ (direction q (red q t) Y)) ≤ t ∧
    (t:ℝ) - finrank (ZMod q) (direction q (red q t) Y) -
        finrank (ZMod q) (shortWords ⌊(q:ℝ)^α⌋₊ (direction q (red q t) Y)) ≤ 6*η/α*t := by
  set B := ⌊(q:ℝ)^α⌋₊ with hB
  set m := ⌊(q:ℝ)/(4*B)⌋₊ with hm
  set D := direction q (red q t) Y with hD
  set dq := finrank (ZMod q) D with hdq
  set dp := finrank (ZMod p) (direction p (red p t) Y) with hdp
  set c := finrank (ZMod q) (shortWords B D) with hc
  have dims : dq + c ≤ t := (Nat.add_le_add_left (Submodule.finrank_mono (short_le B D)) _).trans
    (perp_dim D)
  refine ⟨dims, ?_⟩
  have q0 : (0:ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have B2 : (2:ℝ) ≤ B := by exact_mod_cast hB2
  have B0 : (0:ℝ) < B := by linarith
  have m1 : 2 ≤ m := Nat.le_floor (by exact_mod_cast hm2)
  have mR : (2:ℝ) ≤ m := by exact_mod_cast m1
  have mle : (m:ℝ) ≤ q/(4*B) := Nat.floor_le (by positivity)
  have mgt : (q:ℝ)/(4*B) < m + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at mle hm2
  rw [div_lt_iff₀ (by positivity)] at mgt
  have small : 2*B*m < q := by
    have : (2*B*m : ℝ) < q := by nlinarith
    exact_mod_cast this
  obtain ⟨y₀, hy₀⟩ := hY
  have key := fejer (by omega : 1 ≤ B) (by omega : 1 ≤ m) small D (m • red q t y₀) (sums m Y) (by
    intro z hz
    obtain ⟨g, hg, rfl⟩ := mem_sums.mp hz
    constructor
    · intro i
      rw [Finset.sum_apply]
      constructor
      · exact sum_nonneg fun j _ => by rcases h01 _ (hg j) i with h | h <;> rw [h]; norm_num
      · calc ∑ j, g j i ≤ ∑ _j : Fin m, (1:ℤ) :=
              sum_le_sum fun j _ => by rcases h01 _ (hg j) i with h | h <;> rw [h]; norm_num
          _ = m := by simp
    · have e : red q t (∑ j, g j) - m • red q t y₀ = ∑ j, (red q t (g j) - red q t y₀) := by
        rw [map_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin]
      rw [e]
      exact D.sum_mem fun j _ => Submodule.subset_span ⟨g j, hg j, y₀, hy₀, rfl⟩)
  have low := hM t Y ⟨y₀, hy₀⟩ h01 hs m hmM
  have k2 : (m:ℝ)^((dp:ℝ) - η*t) * (B:ℝ)^t ≤ (q:ℝ)^dq * 4^t * (B:ℝ)^c := by
    refine le_trans ?_ key; gcongr
  have L := Real.logb_le_logb_of_le one_lt_two (by positivity) k2
  have m0 : (0:ℝ) < m := by linarith
  have l4 : Real.logb 2 4 = 2 := by
    rw [show (4:ℝ) = 2^(2:ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
  have l8 : Real.logb 2 8 = 3 := by
    rw [show (8:ℝ) = 2^(3:ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_rpow_eq_mul_logb_of_pos m0, Real.logb_pow,
    Real.logb_pow, Real.logb_pow, Real.logb_pow, l4] at L
  set lB := Real.logb 2 (B:ℝ)
  set lm := Real.logb 2 (m:ℝ)
  set lq := Real.logb 2 (q:ℝ)
  have lm0 : 0 ≤ lm := Real.logb_nonneg one_lt_two (by linarith)
  have h1 : lq ≤ 3 + lB + lm := by
    have h2 : (q:ℝ) ≤ 8*B*m := by nlinarith
    have := Real.logb_le_logb_of_le one_lt_two q0 h2
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by norm_num) (by positivity), l8] at this
    exact this
  have h2 : lm ≤ lq := Real.logb_le_logb_of_le one_lt_two m0 (by nlinarith)
  have lq0 : 0 < lq := lt_of_lt_of_le (by positivity) hlq
  have t0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
  have dqt : (dq:ℝ) ≤ t := by exact_mod_cast (Nat.le_add_right _ _).trans dims
  have dq0 : (0:ℝ) ≤ dq := Nat.cast_nonneg _
  have h3 : (dq:ℝ)*(lq - lB - lm) ≤ 3*t := by
    calc (dq:ℝ)*(lq - lB - lm) ≤ dq*3 := by gcongr; linarith
      _ ≤ _ := by linarith
  have h4 : ((dq:ℝ) - dp)*lm ≤ η*t*lq := by
    calc ((dq:ℝ) - dp)*lm ≤ (η*t)*lm :=
          mul_le_mul_of_nonneg_right ((le_abs_self _).trans hd) lm0
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h5 : η*t*lm ≤ η*t*lq := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h6 : 5*(t:ℝ) ≤ η*t*lq := by
    rw [div_le_iff₀ η0] at hlq
    calc 5*(t:ℝ) ≤ (lq*η)*t := mul_le_mul_of_nonneg_right hlq t0
      _ = _ := by ring
  set u := (t:ℝ) - dq - c with hu
  have u0 : 0 ≤ u := by
    have : (dq:ℝ) + c ≤ t := by exact_mod_cast dims
    rw [hu]; linarith
  have h7 : u*lB ≤ 3*(η*t*lq) := by
    have : u*lB = t*lB - dq*lB - c*lB := by rw [hu]; ring
    rw [this]; nlinarith
  have h8 : u*(α/2*lq) ≤ 3*(η*t*lq) := (mul_le_mul_of_nonneg_left hlB u0).trans h7
  have h9 : u*(α/2) ≤ 3*(η*t) := le_of_mul_le_mul_right (by linarith) lq0
  have e : 6*η/α*t = (3*(η*t))/(α/2) := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]; exact h9

end FiniteMath.SymmPrime
