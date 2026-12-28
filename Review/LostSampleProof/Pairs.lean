module

public import Review.LostSampleProof.Chain

@[expose] public section

/-!
# Empirical errors over sets cut out by thresholds
-/

noncomputable section
open Finset
open scoped Classical
namespace LostSample

variable {X : Type*} [Fintype X]
set_option linter.unusedSectionVars false

/-- Probability of independent draws. -/
def draws (P : X → ℝ) {N : ℕ} (x : Fin N → X) : ℝ := ∏ i, P (x i)

theorem draws_nonneg {P : X → ℝ} (P0 : ∀ x, 0 ≤ P x) {N : ℕ} (x : Fin N → X) : 0 ≤ draws P x :=
  Finset.prod_nonneg fun _ _ => P0 _

theorem draws_total {P : X → ℝ} (P1 : ∑ x, P x = 1) (N : ℕ) : ∑ x : Fin N → X, draws P x = 1 := by
  unfold draws
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum fun _ : Fin N => univ]
  simp [P1]

/-- The mean of a function of one draw. -/
theorem draws_one {P : X → ℝ} (P1 : ∑ x, P x = 1) {N : ℕ} (i : Fin N) (g : X → ℝ) :
    ∑ x : Fin N → X, draws P x * g (x i) = ∑ x, P x * g x := by
  have e (x : Fin N → X) : draws P x * g (x i) = ∏ j, P (x j) * (if j = i then g (x j) else 1) := by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' univ i]
    simp [draws]
  simp only [e]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ : Fin N => univ)
    fun j x => P x * (if j = i then g x else 1)]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, P1]
  · simp

/-- The empirical mean minus the true mean. -/
def error (P : X → ℝ) (g : X → ℝ) {N : ℕ} (x : Fin N → X) : ℝ :=
  (∑ i, g (x i)) / N - ∑ y, P y * g y

theorem error_eq {P : X → ℝ} (P1 : ∑ x, P x = 1) (g : X → ℝ) {N : ℕ} (hN : 1 ≤ N) (x : Fin N → X) :
    error P g x = ∑ y : Fin N → X, draws P y * ((∑ i, (g (x i) - g (y i))) / N) := by
  have N0 : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have e (y : Fin N → X) : draws P y * ((∑ i, (g (x i) - g (y i))) / N) =
      draws P y * ((∑ i, g (x i)) / N) - (∑ i, draws P y * g (y i)) / N := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  simp only [e]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, draws_total P1, one_mul, ← Finset.sum_div,
    Finset.sum_comm]
  simp only [draws_one P1]
  rw [error]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

variable {Θ : Type*} [Fintype Θ] [Nonempty Θ]

theorem le_sup (F : Θ → ℝ) (t : Θ) : F t ≤ ⨆ t, F t := le_ciSup (Set.finite_range _).bddAbove t

theorem sup_nonneg (F : Θ → ℝ) : 0 ≤ ⨆ t, |F t| :=
  (abs_nonneg _).trans (le_sup (fun t => |F t|) (Classical.arbitrary Θ))

/-- Symmetrisation: random signs in place of the true mean. -/
theorem symmetrise {P : X → ℝ} (P0 : ∀ x, 0 ≤ P x) (P1 : ∑ x, P x = 1) (g : Θ → X → ℝ) {N : ℕ}
    (hN : 1 ≤ N) {B : ℝ}
    (hB : ∀ x : Fin N → X, mean (fun e => ⨆ t, |signed e (fun i => g t (x i))|) ≤ B) :
    ∑ x : Fin N → X, draws P x * (⨆ t, |error P (g t) x|) ≤ 2 * B / N := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  -- the difference with an independent copy
  let F (z : Fin N → X × X) : ℝ := ⨆ t, |∑ i, (g t (z i).1 - g t (z i).2)|
  have h1 (x : Fin N → X) : (⨆ t, |error P (g t) x|) ≤
      ∑ y : Fin N → X, draws P y * (F (fun i => (x i, y i)) / N) := by
    refine ciSup_le fun t => ?_
    rw [error_eq P1 _ hN]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_of_nonneg (draws_nonneg P0 y), abs_div, abs_of_pos N0]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (le_sup (fun t => |∑ i, (g t (x i) - g t (y i))|) t) N0.le) (draws_nonneg P0 y)
  let W (z : Fin N → X × X) : ℝ := ∏ i, P (z i).1 * P (z i).2
  have W0 (z) : 0 ≤ W z := Finset.prod_nonneg fun _ _ => mul_nonneg (P0 _) (P0 _)
  have split (H : (Fin N → X × X) → ℝ) : ∑ x : Fin N → X, ∑ y : Fin N → X, draws P x * (draws P y *
      H (fun i => (x i, y i))) = ∑ z, W z * H z := by
    rw [← Fintype.sum_prod_type', ← (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => X)
      (fun _ => X)).sum_comp]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← mul_assoc, draws, draws, ← Finset.prod_mul_distrib]
    rfl
  have h2 : ∑ x : Fin N → X, draws P x * (⨆ t, |error P (g t) x|) ≤ (∑ z, W z * F z) / N := by
    calc _ ≤ ∑ x : Fin N → X, ∑ y : Fin N → X, draws P x * (draws P y * (F (fun i => (x i, y i)) / N)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (h1 x) (draws_nonneg P0 x)
      _ = ∑ z, W z * (F z / N) := split fun z => F z / N
      _ = _ := by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun z _ => (mul_div_assoc _ _ _).symm
  -- exchange the pairs with negative sign
  let flip (e : Fin N → Bool) : (Fin N → X × X) ≃ (Fin N → X × X) :=
    Equiv.piCongrRight fun i => if e i then Equiv.refl _ else Equiv.prodComm X X
  have h3 (e : Fin N → Bool) : ∑ z, W z * F z =
      ∑ z, W z * ⨆ t, |signed e (fun i => g t (z i).1) + -signed e (fun i => g t (z i).2)| := by
    rw [← (flip e).sum_comp]
    refine Finset.sum_congr rfl fun z _ => ?_
    have w : W (flip e z) = W z := by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h : e i <;> simp [flip, h, mul_comm]
    rw [w]
    refine congrArg (W z * ·) (iSup_congr fun t => congrArg abs ?_)
    simp only [signed]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : e i <;> simp [flip, h, sign] <;> ring
  have h4 : ∑ z, W z * F z ≤ 2 * B := by
    have k : ∑ z, W z * F z = mean (fun e => ∑ z, W z *
        ⨆ t, |signed e (fun i => g t (z i).1) + -signed e (fun i => g t (z i).2)|) := by
      rw [← mean_const (N := N) (∑ z, W z * F z)]
      congr 1
      funext e
      exact h3 e
    have sm : ∑ z, W z = 1 := by
      have := split fun _ => 1
      simp only [mul_one] at this
      rw [← this]
      simp only [← Finset.mul_sum, draws_total P1, mul_one]
    rw [k, mean_sum]
    calc _ ≤ ∑ z, W z * (B + B) := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [mean_mul]
          refine mul_le_mul_of_nonneg_left ?_ (W0 z)
          refine le_trans (mean_mono fun e => ?_) ((mean_add _ _).le.trans
            (add_le_add (hB fun i => (z i).1) (hB fun i => (z i).2)))
          refine ciSup_le fun t => (abs_add_le _ _).trans ?_
          rw [abs_neg]
          exact add_le_add (le_sup (fun t => |signed e (fun i => g t (z i).1)|) t)
            (le_sup (fun t => |signed e (fun i => g t (z i).2)|) t)
      _ = _ := by rw [← Finset.sum_mul, sm]; ring
  exact h2.trans (div_le_div_of_nonneg_right h4 N0.le)

/-- The expected largest empirical error over sets given by thresholds in a coordinates is at
most 92a/√N. -/
theorem orthants {P : X → ℝ} (P0 : ∀ x, 0 ≤ P x) (P1 : ∑ x, P x = 1) {C : Type*} [Fintype C]
    [Nonempty C] (f : X → C → ℕ) (θ : Θ → C → ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ x : Fin N → X, draws P x *
      (⨆ t, |error P (fun x => if ∀ c, θ t c ≤ f x c then 1 else 0) x|) ≤
      92 * Fintype.card C / √N := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have h : ∀ x : Fin N → X, mean (fun e => ⨆ t, |signed e (fun i =>
      if ∀ c, θ t c ≤ f (x i) c then (1:ℝ) else 0)|) ≤ 46 * Fintype.card C * √N :=
    fun x => chain (fun i => f (x i)) hN θ
  refine (symmetrise P0 P1 (fun t x => if ∀ c, θ t c ≤ f x c then (1:ℝ) else 0) hN h).trans
    (le_of_eq ?_)
  have s := Real.sqrt_pos.mpr N0
  have q : (N:ℝ) = √N * √N := (Real.mul_self_sqrt N0.le).symm
  rw [div_eq_div_iff N0.ne' s.ne']
  conv_rhs => rw [q]
  ring

end LostSample
