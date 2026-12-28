module

public import Review.RareZero.Mask.Basic
public import Review.NearFair.Analytic.Thinning

@[expose] public section

/-!
# Exact decomposition into a zero mask and fair signs

`retainedVector θ b` retains the fair sign at the true coordinates of `θ`
and sets the other coordinates to zero. Its law, when the coordinates of
`θ` have retention probability `1-ρ`, is exactly `ternaryVec ρ`.

This equality is proved for every finite test function and every event.
It is stronger than an identity for the distribution of one linear form.
The last identity records the affine conversion from signs to fair bits.
-/

namespace RareZero

open Finset Tikhomirov
open FiniteMath.NearFair.Analytic

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- True coordinates are retained; false coordinates are set to zero. -/
def retainedVector (θ b : ι → Bool) : ι → Option Bool :=
  fun i => if θ i then some (b i) else none

/-- True coordinates are deleted. This is the zero-set convention in the
rare-zero paper. -/
def maskVector (d b : ι → Bool) : ι → Option Bool :=
  retainedVector (fun i => !(d i)) b

/-- The deletion mask of an actual ternary outcome. -/
def zeroMask (v : ι → Option Bool) : ι → Bool := fun i => (v i).isNone

omit [Fintype ι] [DecidableEq ι] in
theorem zeroMask_retainedVector (θ b : ι → Bool) :
    zeroMask (retainedVector θ b) = fun i => !(θ i) := by
  funext i
  cases h : θ i <;> simp [zeroMask, retainedVector, h]

omit [Fintype ι] [DecidableEq ι] in
theorem zeroMask_maskVector (d b : ι → Bool) :
    zeroMask (maskVector d b) = d := by
  rw [maskVector, zeroMask_retainedVector]
  funext i
  simp

/-- The coordinate pushforward, without restrictions on the real parameter. -/
theorem retained_coordinate (ρ : ℝ) (v : Option Bool) :
    (∑ z : Bool × Bool,
      if (if z.2 then some z.1 else none) = v
      then bern (1 / 2) z.1 * bern (1 - ρ) z.2 else 0) = ternary ρ v := by
  cases v with
  | none => simp [Fintype.sum_prod_type, bern]; ring
  | some b => cases b <;> simp [Fintype.sum_prod_type, bern] <;> ring

/-- The independent mask/fair-sign representation of the entire ternary
product law. Equality of weights does not require `0 ≤ ρ ≤ 1`. -/
theorem expect_ternary_retained (ρ : ℝ) (f : (ι → Option Bool) → ℝ) :
    (∑ v, ternaryVec ρ ι v * f v) =
      ∑ θ, bernVec (1 - ρ) ι θ *
        ∑ b, bernVec (1 / 2) ι b * f (retainedVector θ b) := by
  let w : ι → (Bool × Bool) → ℝ :=
    fun _ z => bern (1 / 2) z.1 * bern (1 - ρ) z.2
  have hmap := Tikhomirov.Rogozin.sum_pw_map w
    (fun z : Bool × Bool => if z.2 then some z.1 else none) f
  have himage : (fun i v => ∑ z : Bool × Bool,
      if (if z.2 then some z.1 else none) = v then w i z else 0) =
        fun _ : ι => ternary ρ := by
    funext i v
    exact retained_coordinate ρ v
  rw [himage] at hmap
  have hsplit := splitPairs.sum_comp (fun z : (ι → Bool) × (ι → Bool) =>
    bernVec (1 / 2) ι z.1 * bernVec (1 - ρ) ι z.2 *
      f (retainedVector z.2 z.1))
  have hweight (z : ι → Bool × Bool) :
      Tikhomirov.Rogozin.pw w z =
        bernVec (1 / 2) ι (fun i => (z i).1) *
          bernVec (1 - ρ) ι (fun i => (z i).2) := by
    exact Finset.prod_mul_distrib
  calc (∑ v, ternaryVec ρ ι v * f v)
      = ∑ z : ι → Bool × Bool,
          Tikhomirov.Rogozin.pw w z *
            f (retainedVector (fun i => (z i).2) (fun i => (z i).1)) := hmap.symm
    _ = ∑ z : (ι → Bool) × (ι → Bool),
          bernVec (1 / 2) ι z.1 * bernVec (1 - ρ) ι z.2 *
            f (retainedVector z.2 z.1) := by
      simpa only [splitPairs, Equiv.coe_fn_mk, hweight] using hsplit
    _ = ∑ θ, bernVec (1 - ρ) ι θ *
          ∑ b, bernVec (1 / 2) ι b * f (retainedVector θ b) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring

theorem prob_ternary_retained (ρ : ℝ) (E : (ι → Option Bool) → Prop) :
    prob (ternaryVec ρ ι) E =
      ∑ θ, bernVec (1 - ρ) ι θ *
        prob (bernVec (1 / 2) ι) (fun b => E (retainedVector θ b)) :=
  expect_ternary_retained ρ (fun v => ind (E v))

/-- Complementing every bit changes a Bernoulli parameter from `ρ` to
`1-ρ`. The identity also holds for signed real weights. -/
theorem expect_bernVec_not (ρ : ℝ) (f : (ι → Bool) → ℝ) :
    (∑ d, bernVec ρ ι d * f (fun i => !(d i))) =
      ∑ θ, bernVec (1 - ρ) ι θ * f θ := by
  let e : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun d i => !(d i)
      invFun := fun d i => !(d i)
      left_inv := fun d => by funext i; simp
      right_inv := fun d => by funext i; simp }
  have hw (d : ι → Bool) : bernVec (1 - ρ) ι (e d) = bernVec ρ ι d := by
    apply prod_congr rfl
    intro i _
    cases h : d i <;> simp [e, bern, h]
  have hs := e.sum_comp (fun θ => bernVec (1 - ρ) ι θ * f θ)
  simp_rw [hw] at hs
  exact hs

/-- The same representation with true bits marking the deleted set `F`. -/
theorem expect_ternary_mask (ρ : ℝ) (f : (ι → Option Bool) → ℝ) :
    (∑ v, ternaryVec ρ ι v * f v) =
      ∑ d, bernVec ρ ι d *
        ∑ b, bernVec (1 / 2) ι b * f (maskVector d b) := by
  rw [expect_ternary_retained]
  exact (expect_bernVec_not ρ (fun θ =>
    ∑ b, bernVec (1 / 2) ι b * f (retainedVector θ b))).symm

theorem prob_ternary_mask (ρ : ℝ) (E : (ι → Option Bool) → Prop) :
    prob (ternaryVec ρ ι) E =
      ∑ d, bernVec ρ ι d *
        prob (bernVec (1 / 2) ι) (fun b => E (maskVector d b)) :=
  expect_ternary_mask ρ (fun v => ind (E v))

/-- The zero positions are exactly independent Bernoulli(`ρ`) coordinates.
This is an identity for every event of the zero set. -/
theorem prob_zeroMask (ρ : ℝ) (E : (ι → Bool) → Prop) :
    prob (ternaryVec ρ ι) (fun v => E (zeroMask v)) = prob (bernVec ρ ι) E := by
  rw [prob_ternary_mask]
  simp_rw [zeroMask_maskVector]
  unfold prob
  apply sum_congr rfl
  intro d _
  rw [← sum_mul, (isLaw_bernVec (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) ι).sum_one, one_mul]

omit [DecidableEq ι] in
/-- Exact affine identity at a fixed mask: a retained sign sum is twice
the retained bit sum minus the deterministic sum of retained coefficients. -/
theorem ternarySum_retainedVector (x : ι → ℝ) (θ b : ι → Bool) :
    ternarySum x (retainedVector θ b) =
      2 * bsum x (fun i => b i && θ i) - ∑ i, if θ i then x i else 0 := by
  simp only [ternarySum, bsum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases hθ : θ i <;> cases hb : b i <;>
    simp [retainedVector, hθ, hb, bit]
  ring

end

end RareZero
