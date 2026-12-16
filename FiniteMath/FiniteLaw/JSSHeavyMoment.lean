module

public import FiniteMath.FiniteLaw.JSSHeavyChoose
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A fractional moment bound without an exception threshold

When the original row tests are required everywhere we can sum over
all exact atypical sets and interpolate before the binomial expansion.
The cost of the rare graph event is raised to the power α, allowing
its denominators to cancel against the row tests at the same power.
-/

noncomputable section
namespace JSS
open Finset
open scoped BigOperators Classical

variable {X V : Type*} [Fintype X] [Fintype V] {wRow : X → ℝ}
variable {m n q k r B C : ℕ} {p u d D t g a σ α ν : ℝ}

private lemma min_one_le_rpow {z : ℝ} (hz : 0 ≤ z) (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    min 1 z ≤ z ^ α := by
  rcases le_total z 1 with h | h
  · exact (min_le_right 1 z).trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hz h hα hα1)
  · exact (min_le_left 1 z).trans (Real.one_le_rpow h hα)

/-- Interpolate between charging only the exceptional rows and summing over all graphs. -/
theorem heavy_clipped_sum_le (m : ℕ) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hp : 0 ≤ p) (hu : 0 ≤ u) (hd : 0 ≤ d) :
    (∑ ℓ ∈ range (m+1), (m.choose ℓ : ℝ) * (p ^ ℓ * min 1 (d * u ^ (m - ℓ)))) ≤
      d ^ α * (p + u ^ α) ^ m := by
  rw [add_pow, mul_sum]
  refine sum_le_sum fun ℓ _ => ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (min_one_le_rpow (mul_nonneg hd (pow_nonneg hu (m - ℓ))) hα hα1)
    (pow_nonneg hp ℓ)) (Nat.cast_nonneg (m.choose ℓ))).trans_eq ?_
  rw [Real.mul_rpow hd (pow_nonneg hu _), ← Real.rpow_pow_comm hu α (m - ℓ)]
  ring

/-- A simultaneous graph test on every row, with a cost only for typical hits. -/
theorem heavy_moment (hα : 0 ≤ α) (hα1 : α ≤ 1) (hpos : ∀ x, 0 < wRow x)
    (hsum : ∑ x, wRow x = 1) (hp : 0 ≤ p) (hu : 0 ≤ u)
    (A : Fin m → X → Prop) (B : V → Prop) (G : Fin m → X → V → Prop)
    (hA : ∀ i, hitMass wRow (A i) ≤ p) (hB : pr B ≤ σ)
    (hG : ∀ v, B v → ∀ i, hitMass wRow (fun x => ¬A i x ∧ G i x v) ≤ u) :
    hitMass (rowProduct wRow) (fun x => ∃ v, B v ∧ ∀ i, G i (x i) v) ≤
      (Fintype.card V * σ) ^ α * (p + u ^ α) ^ m := by
  refine (heavy_rows_choose (m+1) hpos hsum hp hu A B G hA hB hG).trans ?_
  rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero, zero_mul, zero_add]
  exact heavy_clipped_sum_le m hα hα1 hp hu
    (mul_nonneg (Nat.cast_nonneg _) ((Smooth.pr_nonneg B).trans hB))

/-- Cancel a common graph scale g before estimating each row. -/
theorem heavy_moment_scale (hα : 0 ≤ α) (hg : 0 ≤ g)
    (hd : 0 ≤ d) (hD : 0 ≤ D) (hd' : d ≤ D * g ^ m)
    (hp : 0 ≤ p) (hp' : p * g ^ α ≤ t) (hu : 0 ≤ u) (hu' : u * g ≤ a) :
    d ^ α * (p + u ^ α) ^ m ≤ D ^ α * (t + a ^ α) ^ m := by
  have hrow : (p + u ^ α) * g ^ α ≤ t + a ^ α := by
    rw [add_mul, ← Real.mul_rpow hu hg]
    exact add_le_add hp' (Real.rpow_le_rpow (mul_nonneg hu hg) hu' hα)
  calc
    _ ≤ (D * g ^ m) ^ α * (p + u ^ α) ^ m := by
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd hd' hα) (by positivity)
    _ = D ^ α * ((p + u ^ α) * g ^ α) ^ m := by
      rw [Real.mul_rpow hD (pow_nonneg hg _), ← Real.rpow_pow_comm hg α m, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrow _) (by positivity)

/-- Specialize to an exponentially rare graph set and exponentially rare atypical rows.
The term q^((α-ν)n) tends to zero whenever α < ν. -/
theorem heavy_moment_cost (hq : 2 ≤ q) (hm : n ≤ m) (hm' : m ≤ 2 * n)
    (hα : 0 ≤ α) (hg : 1 ≤ g) (hgq : g ≤ (q : ℝ) ^ n)
    (hC : (C : ℝ) ≤ g ^ (n-r)) (hσ : 0 ≤ σ) (hσq : σ ≤ 2 / (q : ℝ) ^ (B*n))
    (hp : 0 ≤ p) (hpq : p ≤ (q : ℝ) ^ (-(ν * n)))
    (hu : 0 ≤ u) (huq : u ≤ (q : ℝ) ^ (k+1) / g) :
    (C * σ) ^ α * (p + u ^ α) ^ m ≤
      (2 : ℝ)^α * ((q : ℝ) ^ (2 * (k+1) * n) / (q : ℝ) ^ (B*n)) ^ α *
        (1 + (q : ℝ) ^ ((α-ν) * n)) ^ (2*n) := by
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hq₀ : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hq₁
  have hg₀ : 0 < g := lt_of_lt_of_le zero_lt_one hg
  have hd : C * σ ≤ (2 / (q : ℝ) ^ (B*n)) * g ^ m := by
    rw [mul_comm (C : ℝ)]
    exact mul_le_mul hσq (hC.trans (pow_le_pow_right₀ hg (by omega))) (by positivity)
      (by positivity)
  have ht : p * g ^ α ≤ (q : ℝ) ^ ((α-ν) * n) := by
    refine (mul_le_mul hpq (Real.rpow_le_rpow hg₀.le hgq hα) (by positivity)
      (by positivity)).trans_eq ?_
    rw [← Real.rpow_natCast_mul hq₀.le n α, ← Real.rpow_add hq₀]
    congr 1
    ring
  refine (heavy_moment_scale hα hg₀.le (by positivity) (by positivity) hd hp ht hu
    ((le_div_iff₀ hg₀).mp huq)).trans ?_
  let z := (q : ℝ) ^ ((α-ν) * n)
  let y := (q : ℝ) ^ (k+1)
  have hz : 0 ≤ z := by unfold z; positivity
  have hy : 1 ≤ y := one_le_pow₀ hq₁
  have hy' : 1 ≤ y ^ α := Real.one_le_rpow hy hα
  have hy₀ := le_trans zero_le_one hy
  have hrow : z + y ^ α ≤ y ^ α * (1 + z) := by
    rw [mul_add, mul_one, add_comm z]
    exact add_le_add le_rfl (le_mul_of_one_le_left hz hy')
  calc
    _ ≤ (2 / (q : ℝ) ^ (B*n)) ^ α * (y ^ α * (1 + z)) ^ (2*n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (pow_le_pow_left₀ (by positivity) hrow m).trans
        (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hy' (le_add_of_nonneg_right hz)) hm')
    _ = _ := by
      rw [mul_pow, Real.rpow_pow_comm hy₀, Real.div_rpow (by norm_num) (by positivity),
        Real.div_rpow (by positivity) (by positivity)]
      have hy2 : y ^ (2*n) = (q : ℝ) ^ (2 * (k+1) * n) := by
        unfold y
        rw [← pow_mul]
        congr 1
        ring
      rw [hy2]
      unfold z
      ring

/-- Choose α = ν - log_q(n)/n. When α is negative the target already exceeds one. -/
theorem heavy_moment_envelope {s : ℕ} {P : ℝ} (hq : 2 ≤ q) (hn : 0 < n)
    (hν : ν ≤ 1) (hbudget : B = 2 * (k+1) + s) (hP : P ≤ 1)
    (hmoment : ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      P ≤ (2 : ℝ)^α * ((q : ℝ) ^ (2 * (k+1) * n) / (q : ℝ) ^ (B*n)) ^ α *
        (1 + (q : ℝ) ^ ((α-ν) * n)) ^ (2*n)) :
    P ≤ 2 * Real.exp 2 * ((n : ℝ) / (q : ℝ) ^ (ν * n)) ^ s := by
  have hq₁ : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hq₀ : (0 : ℝ) < q := lt_trans zero_lt_one hq₁
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn₁
  have hlq := Real.log_pos hq₁
  let α := ν - Real.log n / (n * Real.log q)
  have hα1 : α ≤ 1 :=
    (sub_le_self ν (div_nonneg (Real.log_nonneg hn₁) (by positivity))).trans hν
  have he : (q : ℝ)^((ν-α)*n) = n := by
    rw [Real.rpow_def_of_pos hq₀]
    refine Eq.trans (congrArg Real.exp ?_) (Real.exp_log hn₀)
    unfold α
    rw [sub_sub_cancel]
    field_simp
  have hr : (n : ℝ) / (q : ℝ)^(ν*n) = (q : ℝ)^(-(α*n)) := by
    calc
      _ = (q : ℝ)^((ν-α)*n) / (q : ℝ)^(ν*n) := by rw [he]
      _ = _ := by rw [← Real.rpow_sub hq₀]; congr 1; ring
  by_cases hα : 0 ≤ α
  · have ht : (q : ℝ)^((α-ν)*n) = 1 / n := by
      rw [show (α-ν)*n = -((ν-α)*n) by ring, Real.rpow_neg hq₀.le, he, one_div]
    have hfirst : (2 : ℝ)^α ≤ 2 := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1)
    have hmid : ((q : ℝ) ^ (2 * (k+1) * n) / (q : ℝ) ^ (B*n)) ^ α =
        ((n : ℝ) / (q : ℝ) ^ (ν*n)) ^ s := by
      rw [hr, ← Real.rpow_natCast _ (2 * (k+1) * n), ← Real.rpow_natCast _ (B*n),
        ← Real.rpow_sub hq₀, ← Real.rpow_mul hq₀.le, ← Real.rpow_mul_natCast hq₀.le]
      congr 1
      rw [hbudget]
      push_cast
      ring
    have hlast : (1 + (q : ℝ) ^ ((α-ν) * n)) ^ (2*n) ≤ Real.exp 2 := by
      rw [ht, add_comm]
      refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1 / (n : ℝ))) _).trans_eq ?_
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      field_simp
    refine (hmoment α hα hα1).trans ?_
    rw [hmid, mul_right_comm (2 : ℝ) (Real.exp 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hfirst (by positivity)) hlast
      (by positivity) (by positivity)
  · refine hP.trans (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_exp (by norm_num))) ?_)
    rw [hr]
    exact one_le_pow₀ (Real.one_le_rpow hq₁.le
      (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hα) hn₀.le)))

/-- An explicit charged-graph estimate for the original all-row event.
No discrete cutoff R or fractional power α remains in the conclusion. -/
theorem heavy_rows_envelope {s : ℕ}
    (hq : 2 ≤ q) (hn : 0 < n) (hm : n ≤ m) (hm' : m ≤ 2 * n)
    (hν : ν ≤ 1) (hbudget : B = 2 * (k+1) + s)
    (hg : 1 ≤ g) (hgq : g ≤ (q : ℝ) ^ n)
    (hC : (Fintype.card V : ℝ) ≤ g ^ (n-r))
    (hpos : ∀ x, 0 < wRow x) (hsum : ∑ x, wRow x = 1)
    (A : Fin m → X → Prop) (Eligible : V → Prop) (G : Fin m → X → V → Prop)
    (hA : ∀ i, hitMass wRow (A i) ≤ (q : ℝ) ^ (-(ν * n)))
    (hB : pr Eligible ≤ 2 / (q : ℝ) ^ (B*n))
    (hG : ∀ v, Eligible v → ∀ i, hitMass wRow (fun x => ¬A i x ∧ G i x v) ≤
      (q : ℝ) ^ (k+1) / g) :
    hitMass (rowProduct wRow) (fun x => ∃ v, Eligible v ∧ ∀ i, G i (x i) v) ≤
      2 * Real.exp 2 * ((n : ℝ) / (q : ℝ) ^ (ν * n)) ^ s := by
  refine heavy_moment_envelope hq hn hν hbudget ?_ ?_
  · refine (hitMass_mono (rowProduct_nonneg hpos) (p' := fun _ => True)
      (fun _ _ => trivial)).trans_eq ?_
    simp [hitMass, flag, rowProduct_sum hsum]
  · intro α hα hα1
    have hg₀ := lt_of_lt_of_le zero_lt_one hg
    exact (heavy_moment hα hα1 hpos hsum (by positivity) (by positivity) A Eligible G
      hA hB hG).trans (heavy_moment_cost hq hm hm' hα hg hgq hC (by positivity) le_rfl
        (by positivity) le_rfl (by positivity) le_rfl)

end JSS
