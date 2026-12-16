module

public import FiniteMath.FiniteLaw.JSSGreedy
public import FiniteMath.FiniteLaw.JSSUniform

@[expose] public section

/-!
# Weighted hit tails for random graph maps

Double count ordered independent tuples. The lower count uses only
the mass of a hit set and a bound on the largest atom. The upper
count uses joint uniformity and total mass at most one.
-/

noncomputable section
namespace JSS

open Finset
open scoped Classical BigOperators

variable {X V Ω Y : Type*} [Fintype X] [Fintype Ω] [Fintype Y]
variable {q j : ℕ} [Fact q.Prime] {τ M : ℝ}

private lemma all_flags (p : Fin j → Prop) : (∏ i, flag (p i)) = flag (∀ i, p i) := by
  by_cases h : ∀ i, p i <;> simp [flag, prod_boole, h]

/-- A weighted tuple estimate for any finite random family satisfying the
independent-row test. No normalization of the surviving masks occurs. -/
theorem weighted_tuple_tail [AddCommGroup V] [Module (ZMod q) V]
    {row : X → V} (hinj : Function.Injective row)
    (f : Ω → X → Y) {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hM : ∀ x, μ x ≤ M)
    (hsum : ∑ x, μ x ≤ 1) (E : Y → Prop) (hτ : 0 < τ)
    (hsize : 2 * (q : ℝ) ^ j * M ≤ τ)
    (hu : ∀ t : Fin j → X, LinearIndependent (ZMod q) (row ∘ t) →
      pr (fun ω => ∀ i, E (f ω (t i))) ≤ (pr E) ^ j) :
    pr (fun ω => τ ≤ hitMass μ (fun x => E (f ω x))) ≤ (2 * pr E / τ) ^ j := by
  let p := fun (ω : Ω) (x : X) => E (f ω x)
  let ν := fun (ω : Ω) (x : X) => μ x * flag (p ω x)
  let good := fun t : Fin j → X => LinearIndependent (ZMod q) (row ∘ t)
  let count := fun (ω : Ω) (t : Fin j → X) => (∏ i, ν ω (t i)) * flag (good t)
  have hν (ω : Ω) (x : X) : 0 ≤ ν ω x :=
    mul_nonneg (hμ x) (Smooth.flag_nonneg _)
  have hlo (ω : Ω) : flag (τ ≤ hitMass μ (p ω)) * (τ / 2) ^ j ≤ ∑ t, count ω t := by
    by_cases hb : τ ≤ hitMass μ (p ω)
    · rw [flag, ite_eq_left hb, one_mul]
      have hM0 : 0 ≤ M := by
        by_contra hneg
        have hnn : hitMass μ (p ω) ≤ 0 :=
          sum_nonpos fun x _ => mul_nonpos_of_nonpos_of_nonneg
            ((hM x).trans (le_of_not_ge hneg)) (Smooth.flag_nonneg _)
        exact (not_lt_of_ge hnn) (hτ.trans_le hb)
      have hνM (x : X) : ν ω x ≤ M := by
        by_cases hx : p ω x
        · simpa [ν, flag, hx] using hM x
        · simpa [ν, flag, hx] using hM0
      refine (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hb (by norm_num)) j).trans ?_
      exact independent_mask_mass (q := q) hinj (hν ω) hνM hM0 (hsize.trans hb)
    · rw [flag, ite_eq_right hb, zero_mul]
      exact sum_nonneg fun t _ =>
        mul_nonneg (prod_nonneg fun i _ => hν ω (t i)) (Smooth.flag_nonneg _)
  have hhi (t : Fin j → X) : (𝔼 ω, count ω t) ≤ (∏ i, μ (t i)) * (pr E) ^ j := by
    have hprod : 0 ≤ ∏ i, μ (t i) := prod_nonneg fun _ _ => hμ _
    by_cases ht : good t
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu t ht) hprod)
      rw [pr, mul_expect]
      apply expect_le_expect
      intro ω _
      simp only [count, ν, flag, ite_eq_left ht, mul_one, prod_mul_distrib]
      exact le_of_eq (congrArg ((∏ i, μ (t i)) * ·) (all_flags (fun i => p ω (t i))))
    · have : ∀ ω, count ω t = 0 := by intro ω; simp [count, flag, ht]
      simp_rw [this, expect_const_zero]
      exact mul_nonneg hprod (pow_nonneg (Smooth.pr_nonneg E) j)
  have hmass : (∑ t : Fin j → X, ∏ i, μ (t i)) ≤ 1 := by
    rw [← Fintype.prod_sum (fun _ : Fin j => μ), prod_const, card_univ, Fintype.card_fin]
    exact pow_le_one₀ (sum_nonneg fun x _ => hμ x) hsum
  apply le_of_mul_le_mul_right _ (show 0 < (τ / 2) ^ j by positivity)
  calc
    _ = 𝔼 ω, flag (τ ≤ hitMass μ (p ω)) * (τ / 2) ^ j := expect_mul _ _ _
    _ ≤ 𝔼 ω, ∑ t, count ω t := expect_le_expect fun ω _ => hlo ω
    _ = ∑ t, 𝔼 ω, count ω t := expect_sum_comm _ _ _
    _ ≤ ∑ t : Fin j → X, (∏ i, μ (t i)) * (pr E) ^ j :=
      sum_le_sum fun t _ => hhi t
    _ ≤ 1 * (pr E) ^ j := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hmass (pow_nonneg (Smooth.pr_nonneg E) j)
    _ = _ := by
      rw [one_mul, ← mul_pow]
      congr 1
      field_simp

variable {ι : Type} [Fintype ι] {a : ι → ℤ_[q]} {b J r : ℕ} {μ : (Fin b → ι) → ℝ}

/-- The non-strict event is useful when all the lower count guarantees is equality. -/
theorem mask_tail_le (ha : Function.Injective (fun x => PadicInt.toZMod (a x)))
    (hμ : ∀ x, 0 ≤ μ x) (hM : ∀ x, μ x ≤ M) (hsum : ∑ x, μ x ≤ 1)
    (E : G q J r → Prop) (hτ : 0 < τ) (hsize : 2 * (q : ℝ) ^ j * M ≤ τ) :
    pr (fun v : Fin b → G q J r => τ ≤ hitMass μ (fun x => E (maskSum a v x))) ≤
      (2 * pr E / τ) ^ j := by
  have hinj : Function.Injective (maskRow (b := b) a) := by
    intro x y h
    exact funext fun i => ha (congrFun h i)
  exact weighted_tuple_tail hinj (maskSum a) hμ hM hsum E hτ hsize
    (fun _ ht => (mask_tuple_hits ht E).le)

theorem mask_tail (ha : Function.Injective (fun x => PadicInt.toZMod (a x)))
    (hμ : ∀ x, 0 ≤ μ x) (hM : ∀ x, μ x ≤ M) (hsum : ∑ x, μ x ≤ 1)
    (E : G q J r → Prop) (hτ : 0 < τ) (hsize : 2 * (q : ℝ) ^ j * M ≤ τ) :
    pr (fun v : Fin b → G q J r => τ < hitMass μ (fun x => E (maskSum a v x))) ≤
      (2 * pr E / τ) ^ j := by
  refine (Smooth.pr_mono ?_).trans (mask_tail_le ha hμ hM hsum E hτ hsize)
  intro v h
  exact le_of_lt h

end JSS
