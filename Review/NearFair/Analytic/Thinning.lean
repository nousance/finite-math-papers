module

public import Review.Tikhomirov.Levy
public import Review.Tikhomirov.Rogozin.Indep

@[expose] public section

/-!
# Exact thinning for the near-fair lattice estimate

This file proves the probability step of Lemma A, §2 of
`near-fair-crossover/proof.md`. A Bernoulli(`p`) vector is the coordinatewise
product of an independent fair vector and a Bernoulli(`2*p`) mask. The
identity is proved for every event, before passing to concentration
functions. The last theorem separates a bad-mask probability from a bound
that holds on every good mask. No asymptotic input is assumed here.
-/

namespace FiniteMath.NearFair.Analytic

open Tikhomirov Finset

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Split a vector of pairs into its two coordinate vectors. -/
def splitPairs : (ι → Bool × Bool) ≃ (ι → Bool) × (ι → Bool) where
  toFun z := (fun i => (z i).1, fun i => (z i).2)
  invFun z i := (z.1 i, z.2 i)
  left_inv z := by funext i; exact Prod.eta (z i)
  right_inv z := by cases z; rfl

/-- The one-coordinate image law of fair-bit thinning, as an exact algebraic
identity. The equality itself is valid for all real `p`. -/
theorem thinning_coordinate (p : ℝ) (v : Bool) :
    (∑ z : Bool × Bool,
      if (z.1 && z.2) = v then bern (1 / 2) z.1 * bern (2 * p) z.2 else 0)
      = bern p v := by
  cases v <;> simp [Fintype.sum_prod_type, bern]
  ring

/-- Exact expectation identity for independent Bernoulli thinning. -/
theorem expect_thinning (p : ℝ) (f : (ι → Bool) → ℝ) :
    (∑ v, bernVec p ι v * f v) =
      ∑ θ, bernVec (2 * p) ι θ *
        ∑ b, bernVec (1 / 2) ι b * f (fun i => b i && θ i) := by
  let w : ι → (Bool × Bool) → ℝ :=
    fun _ z => bern (1 / 2) z.1 * bern (2 * p) z.2
  have hmap := Tikhomirov.Rogozin.sum_pw_map w (fun z : Bool × Bool => z.1 && z.2) f
  have himage : (fun i v => ∑ z : Bool × Bool,
      if (z.1 && z.2) = v then w i z else 0) = fun _ : ι => bern p := by
    funext i v
    exact thinning_coordinate p v
  rw [himage] at hmap
  have hsplit := splitPairs.sum_comp (fun z : (ι → Bool) × (ι → Bool) =>
    bernVec (1 / 2) ι z.1 * bernVec (2 * p) ι z.2 *
      f (fun i => z.1 i && z.2 i))
  have hweight (z : ι → Bool × Bool) :
      Tikhomirov.Rogozin.pw w z =
        bernVec (1 / 2) ι (fun i => (z i).1) *
          bernVec (2 * p) ι (fun i => (z i).2) := by
    exact Finset.prod_mul_distrib
  calc (∑ v, bernVec p ι v * f v)
      = ∑ z : ι → Bool × Bool,
          Tikhomirov.Rogozin.pw w z * f (fun i => (z i).1 && (z i).2) := hmap.symm
    _ = ∑ z : (ι → Bool) × (ι → Bool),
          bernVec (1 / 2) ι z.1 * bernVec (2 * p) ι z.2 *
            f (fun i => z.1 i && z.2 i) := by
      simpa only [splitPairs, Equiv.coe_fn_mk, hweight] using hsplit
    _ = ∑ θ, bernVec (2 * p) ι θ *
          ∑ b, bernVec (1 / 2) ι b * f (fun i => b i && θ i) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring

/-- Exact event-law version of thinning. -/
theorem prob_thinning (p : ℝ) (E : (ι → Bool) → Prop) :
    prob (bernVec p ι) E =
      ∑ θ, bernVec (2 * p) ι θ *
        prob (bernVec (1 / 2) ι) (fun b => E (fun i => b i && θ i)) :=
  expect_thinning p (fun v => ind (E v))

/-- Equation (2.1) of the near-fair note, with a supremum on the left and
the average of the conditional suprema on the right. -/
theorem bernLevy_le_thinning {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (x : ι → ℝ) (t : ℝ) :
    bernLevy p x t ≤
      ∑ θ, bernVec (2 * p) ι θ *
        levy (bernVec (1 / 2) ι) (fun b => bsum x (fun i => b i && θ i)) t := by
  have hmask := isLaw_bernVec (show 0 ≤ 2 * p by linarith)
    (show 2 * p ≤ 1 by linarith) ι
  refine levy_le fun lam => ?_
  rw [prob_thinning]
  exact Finset.sum_le_sum fun θ _ =>
    mul_le_mul_of_nonneg_left (prob_le_levy _ _ _ lam) (hmask.nonneg θ)

omit [DecidableEq ι] in
/-- The mask acts by deleting its zero coordinates. -/
theorem bsum_thinned (x : ι → ℝ) (b θ : ι → Bool) :
    bsum x (fun i => b i && θ i) =
      ∑ i ∈ Finset.univ.filter (fun i => θ i = true), bit (b i) * x i := by
  unfold bsum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : θ i <;> simp [h, bit]

/-- Removing more independent fair summands can only increase concentration.
This is the precise deletion inequality used for the canonical subfamily. -/
theorem thinned_levy_le_subset (x : ι → ℝ) (θ : ι → Bool) (t : ℝ)
    (G : Finset ι) (hG : G ⊆ Finset.univ.filter (fun i => θ i = true)) :
    levy (bernVec (1 / 2) ι) (fun b => bsum x (fun i => b i && θ i)) t ≤
      levy (bernVec (1 / 2) ι) (fun b => ∑ i ∈ G, bit (b i) * x i) t := by
  simp_rw [bsum_thinned]
  exact levy_bern_sum_mono (by norm_num) (by norm_num) x t hG

/-- An interval of radius `2*r` is covered by two intervals of radius `r`.
This works for closed intervals too: overlap at the common endpoint causes
no problem because the probability bound is a union bound. -/
theorem levy_two_mul_le {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → ℝ) {r : ℝ} (_hr : 0 ≤ r) :
    levy μ X (2 * r) ≤ 2 * levy μ X r := by
  refine levy_le fun lam => ?_
  have hcover : ∀ ω, |X ω - lam| ≤ 2 * r →
      |X ω - (lam - r)| ≤ r ∨ |X ω - (lam + r)| ≤ r := by
    intro ω hω
    rw [abs_le] at hω
    by_cases hside : X ω ≤ lam
    · left; rw [abs_le]; constructor <;> linarith
    · right; rw [abs_le]; constructor <;> linarith
  calc prob μ (fun ω => |X ω - lam| ≤ 2 * r)
      ≤ prob μ (fun ω => |X ω - (lam - r)| ≤ r ∨ |X ω - (lam + r)| ≤ r) :=
        prob_mono hμ hcover
    _ ≤ prob μ (fun ω => |X ω - (lam - r)| ≤ r) +
          prob μ (fun ω => |X ω - (lam + r)| ≤ r) := prob_or_le hμ _ _
    _ ≤ 2 * levy μ X r := by
      have h₁ := prob_le_levy μ X r (lam - r)
      have h₂ := prob_le_levy μ X r (lam + r)
      linarith

/-- The bad-mask probability is an additive term in the concentration of
one fixed vector. It is not an exceptional lattice-point fraction. -/
theorem bernLevy_le_good_mask_add_bad {p u : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hu : 0 ≤ u) (x : ι → ℝ) (t : ℝ) (Good : (ι → Bool) → Prop)
    (hgood : ∀ θ, Good θ →
      levy (bernVec (1 / 2) ι) (fun b => bsum x (fun i => b i && θ i)) t ≤ u) :
    bernLevy p x t ≤ u + prob (bernVec (2 * p) ι) (fun θ => ¬Good θ) := by
  classical
  have hmask := isLaw_bernVec (show 0 ≤ 2 * p by linarith)
    (show 2 * p ≤ 1 by linarith) ι
  have hfair := isLaw_bernVec (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) ≤ 1 by norm_num) ι
  calc bernLevy p x t
      ≤ ∑ θ, bernVec (2 * p) ι θ *
          levy (bernVec (1 / 2) ι) (fun b => bsum x (fun i => b i && θ i)) t :=
        bernLevy_le_thinning hp0 hp1 x t
    _ ≤ ∑ θ, bernVec (2 * p) ι θ * (u + ind (¬Good θ)) := by
      refine Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left ?_ (hmask.nonneg θ)
      by_cases hθ : Good θ
      · simpa [ind, hθ] using hgood θ hθ
      · have hle := hfair.levy_le_one (fun b => bsum x (fun i => b i && θ i)) t
        simp only [ind, hθ, not_false_eq_true, ite_true]
        linarith
    _ = u + prob (bernVec (2 * p) ι) (fun θ => ¬Good θ) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hmask.sum_one, one_mul]
      rfl

end

end FiniteMath.NearFair.Analytic
