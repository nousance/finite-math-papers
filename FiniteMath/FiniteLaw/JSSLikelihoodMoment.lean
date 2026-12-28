module

public import FiniteMath.FiniteLaw.JSSMultiplicityLawStability
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

/-!
# Likelihood moments and a Hölder change of law

A pointwise likelihood bound for a whole matrix costs `exp (n^2 d)`. A
likelihood moment costs `exp (K n^2 d^2)`, because the linear term cancels
for two normalized laws. Hölder's inequality transfers the weight of one
event at a time, so no bound on a combined error budget is needed.
-/

noncomputable section
namespace JSS.Multiplicity
open Finset Filter Matrix
open scoped Classical

/-- The `p`-th moment of the likelihood ratio `v / w` under `w`. -/
def likelihoodMoment {Ω : Type*} [Fintype Ω] (v w : Ω → ℝ) (p : ℕ) : ℝ :=
  ∑ x, w x * (v x / w x) ^ p

theorem likelihoodMoment_nonneg {Ω : Type*} [Fintype Ω] (v w : Ω → ℝ)
    (hv : ∀ x, 0 ≤ v x) (hw : ∀ x, 0 < w x) (p : ℕ) :
    0 ≤ likelihoodMoment v w p :=
  sum_nonneg fun x _ => mul_nonneg (hw x).le (pow_nonneg (div_nonneg (hv x) (hw x).le) p)

/-- Hölder's inequality for the weight of one event under a second law. -/
theorem eventMass_holder {Ω : Type*} [Fintype Ω] (v w : Ω → ℝ)
    (hv : ∀ x, 0 ≤ v x) (hw : ∀ x, 0 < w x) {p : ℕ} (hp : 1 ≤ p) (E : Ω → Prop) :
    eventMass v E ≤
      (eventMass w E) ^ (1 - (p : ℝ)⁻¹) * (likelihoodMoment v w p) ^ ((p : ℝ)⁻¹) := by
  have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h := Real.inner_le_weight_mul_Lp_of_nonneg (Finset.univ : Finset Ω) hp'
    (fun x => if E x then w x else 0) (fun x => v x / w x)
    (fun x => by split <;> simp [(hw x).le]) (fun x => div_nonneg (hv x) (hw x).le)
  have hleft : eventMass v E = ∑ x, (if E x then w x else 0) * (v x / w x) := by
    unfold eventMass
    refine sum_congr rfl fun x _ => ?_
    by_cases hE : E x
    · simp only [hE, ite_true]
      field_simp [(hw x).ne']
    · simp [hE]
  have hmom : (∑ x, (if E x then w x else 0) * (v x / w x) ^ (p : ℝ)) ≤
      likelihoodMoment v w p := by
    unfold likelihoodMoment
    refine sum_le_sum fun x _ => ?_
    rw [Real.rpow_natCast]
    by_cases hE : E x
    · simp [hE]
    · simp only [hE, ite_false, zero_mul]
      exact mul_nonneg (hw x).le (pow_nonneg (div_nonneg (hv x) (hw x).le) p)
  have hmom0 : 0 ≤ ∑ x, (if E x then w x else 0) * (v x / w x) ^ (p : ℝ) :=
    sum_nonneg fun x _ => mul_nonneg (by split <;> simp [(hw x).le])
      (Real.rpow_nonneg (div_nonneg (hv x) (hw x).le) _)
  have hmass0 : 0 ≤ eventMass w E :=
    sum_nonneg fun x _ => by split <;> simp [(hw x).le]
  rw [hleft]
  refine h.trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hmom0 hmom (inv_nonneg.mpr (by positivity)))
    (Real.rpow_nonneg hmass0 _)

/-- Sum of a product weight over all matrices. -/
theorem weight_sum_pow {I J ι : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] [Fintype ι] (f : ι → ℝ) :
    (∑ X : Matrix I J ι, JSS.Sparse.weight f X) =
      (∑ x, f x) ^ (Fintype.card I * Fintype.card J) := by
  have row : (∑ x : J → ι, ∏ j, f (x j)) = (∑ x, f x) ^ Fintype.card J := by
    rw [← Fintype.prod_sum (fun (_ : J) (x : ι) => f x)]
    simp
  rw [← Equiv.sum_comp Matrix.of]
  change (∑ X : I → J → ι, ∏ i, ∏ j, f (X i j)) = _
  rw [← Fintype.prod_sum (fun (_ : I) (x : J → ι) => ∏ j, f (x j))]
  simp [row, ← pow_mul, Nat.mul_comm]

/-- The likelihood moment of a product law is a power of the one-letter moment. -/
theorem likelihoodMoment_matrix {ι : Type} [Fintype ι] (v w : ι → ℝ) (p m n : ℕ) :
    likelihoodMoment (JSS.Sparse.weight v) (JSS.Sparse.weight w (I := Fin m) (J := Fin n)) p =
      (likelihoodMoment v w p) ^ (m * n) := by
  have hcell (X : Matrix (Fin m) (Fin n) ι) :
      JSS.Sparse.weight w X * (JSS.Sparse.weight v X / JSS.Sparse.weight w X) ^ p =
        JSS.Sparse.weight (fun i => w i * (v i / w i) ^ p) X := by
    simp only [JSS.Sparse.weight, ← Finset.prod_div_distrib, ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
  unfold likelihoodMoment
  simp_rw [hcell]
  rw [weight_sum_pow]
  simp [Fintype.card_fin]

/-- A second-order bound for an integer power near one. -/
theorem one_add_pow_le_quadratic (p : ℕ) {t : ℝ} (h₁ : -1 ≤ t) (h₂ : t ≤ 1) :
    (1 + t) ^ p ≤ 1 + p * t + (4 : ℝ) ^ p * t ^ 2 := by
  induction p with
  | zero => simp; positivity
  | succ p ih =>
    have h0 : 0 ≤ 1 + t := by linarith
    have hp4 : (p : ℝ) ≤ (4 : ℝ) ^ p := by
      have : (p : ℝ) < (4 : ℝ) ^ p := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 4)
      exact this.le
    have h4 : (0 : ℝ) < (4 : ℝ) ^ p := by positivity
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    have ht3 : t ^ 3 ≤ t ^ 2 := by nlinarith
    calc
      (1 + t) ^ (p + 1) = (1 + t) ^ p * (1 + t) := pow_succ _ _
      _ ≤ (1 + p * t + (4 : ℝ) ^ p * t ^ 2) * (1 + t) := mul_le_mul_of_nonneg_right ih h0
      _ = 1 + (p + 1) * t + (p + (4 : ℝ) ^ p) * t ^ 2 + (4 : ℝ) ^ p * t ^ 3 := by ring
      _ ≤ 1 + (p + 1) * t + (p + (4 : ℝ) ^ p) * t ^ 2 + (4 : ℝ) ^ p * t ^ 2 := by
        nlinarith
      _ ≤ 1 + ((p + 1 : ℕ) : ℝ) * t + (4 : ℝ) ^ (p + 1) * t ^ 2 := by
        push_cast
        nlinarith [pow_succ (4 : ℝ) p]

/-- For two normalized laws within `d ≤ 1/2` in log-weights, the linear term
of the likelihood moment cancels and a quadratic term remains. -/
theorem likelihoodMoment_le_exp {ι : Type} [Fintype ι] (v w : ι → ℝ)
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) (hvs : ∑ i, v i = 1) (hws : ∑ i, w i = 1)
    {d : ℝ} (hd : 0 ≤ d) (hd2 : d ≤ 1 / 2)
    (hvw : ∀ i, v i ≤ Real.exp d * w i) (hwv : ∀ i, w i ≤ Real.exp d * v i) (p : ℕ) :
    likelihoodMoment v w p ≤ Real.exp ((4 : ℝ) ^ (p + 1) * d ^ 2) := by
  have hexp : Real.exp d ≤ 1 + 2 * d := by
    have h := Real.exp_bound_div_one_sub_of_interval hd (by linarith : d < 1)
    have h1 : 1 / (1 - d) ≤ 1 + 2 * d := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    exact h.trans h1
  have hexp1 : 1 ≤ Real.exp d := Real.one_le_exp hd
  have ht (i : ι) : -(2 * d) ≤ v i / w i - 1 ∧ v i / w i - 1 ≤ 2 * d := by
    have hwi := hw i
    have hvi := hv i
    constructor
    · have h1 : w i ≤ (1 + 2 * d) * v i := (hwv i).trans (mul_le_mul_of_nonneg_right hexp hvi.le)
      have h2 : (1 - 2 * d) * w i ≤ v i := by
        have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - 2 * d)
        nlinarith [mul_nonneg (mul_nonneg hd hd) hvi.le]
      have h4 : 1 - 2 * d ≤ v i / w i := by
        rw [le_div_iff₀ hwi]
        exact h2
      linarith
    · have h1 : v i ≤ (1 + 2 * d) * w i := (hvw i).trans (mul_le_mul_of_nonneg_right hexp hwi.le)
      rw [sub_le_iff_le_add, div_le_iff₀ hwi]
      linarith
  have hcancel : ∑ i, w i * (v i / w i - 1) = 0 := by
    have : ∀ i, w i * (v i / w i - 1) = v i - w i := fun i => by
      field_simp [(hw i).ne']
    simp_rw [this, sum_sub_distrib, hvs, hws, sub_self]
  have hterm (i : ι) : w i * (v i / w i) ^ p ≤
      w i * (1 + p * (v i / w i - 1) + (4 : ℝ) ^ p * (2 * d) ^ 2) := by
    obtain ⟨hl, hu⟩ := ht i
    have hq := one_add_pow_le_quadratic p (t := v i / w i - 1) (by linarith) (by linarith)
    have hsq : (v i / w i - 1) ^ 2 ≤ (2 * d) ^ 2 := by
      apply sq_le_sq'
      · linarith
      · exact hu
    have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ p := by positivity
    have : (v i / w i) ^ p ≤ 1 + p * (v i / w i - 1) + (4 : ℝ) ^ p * (2 * d) ^ 2 := by
      have e : v i / w i = 1 + (v i / w i - 1) := by ring
      rw [e] at hq ⊢
      simp only [add_sub_cancel_left] at hq ⊢
      nlinarith [mul_le_mul_of_nonneg_left hsq h4]
    exact mul_le_mul_of_nonneg_left this (hw i).le
  have hsum : likelihoodMoment v w p ≤ 1 + (4 : ℝ) ^ (p + 1) * d ^ 2 := by
    unfold likelihoodMoment
    calc
      (∑ i, w i * (v i / w i) ^ p) ≤
          ∑ i, w i * (1 + p * (v i / w i - 1) + (4 : ℝ) ^ p * (2 * d) ^ 2) :=
        sum_le_sum fun i _ => hterm i
      _ = (∑ i, w i) + p * (∑ i, w i * (v i / w i - 1)) +
          (4 : ℝ) ^ p * (2 * d) ^ 2 * ∑ i, w i := by
        simp only [mul_add, sum_add_distrib, mul_sum]
        congr 1
        · congr 1
          · simp
          · exact sum_congr rfl fun i _ => by ring
        · exact sum_congr rfl fun i _ => by ring
      _ = 1 + (4 : ℝ) ^ (p + 1) * d ^ 2 := by
        rw [hcancel, hws, pow_succ]
        ring
  exact hsum.trans (by linarith [Real.add_one_le_exp ((4 : ℝ) ^ (p + 1) * d ^ 2)])

end JSS.Multiplicity
