module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Product weights on a finite product: symmetry, independence, images

`pw w ω = ∏ i, w i (ω i)` is the weight of the outcome `ω : ι → α` when the
coordinates are independent and coordinate `i` has weight `w i` on the finite
type `α`. This file has the four facts about such weights that the block
argument for the Kolmogorov–Rogozin inequality needs, each proved by an
explicit rearrangement of finite sums:

* `sum_pw_coord`: the law of one coordinate;
* `sum_pw_comp_invol`: invariance under coordinatewise involutions that
  preserve the weights;
* `sum_pw_mul_of_indep`: `E[f g] = E[f] E[g]` when `f` depends only on the
  coordinates in `S` and `g` only on the coordinates outside `S`;
* `sum_pw_map`: the image of a product weight under a coordinatewise map.
-/

namespace Tikhomirov.Rogozin

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α]

/-- Weight of the outcome `ω` under independent coordinates with weights `w i`. -/
def pw (w : ι → α → ℝ) (ω : ι → α) : ℝ := ∏ i, w i (ω i)

omit [DecidableEq ι] [Fintype α] in
theorem pw_nonneg {w : ι → α → ℝ} (hw : ∀ i x, 0 ≤ w i x) (ω : ι → α) : 0 ≤ pw w ω :=
  Finset.prod_nonneg fun i _ => hw i (ω i)

/-- The expectation of a product of functions of the single coordinates. -/
theorem sum_pw_mul_prod (w f : ι → α → ℝ) :
    ∑ ω : ι → α, pw w ω * ∏ i, f i (ω i) = ∏ i, ∑ x, w i x * f i x := by
  refine ((Fintype.prod_sum (κ := fun _ : ι => α) (fun i x => w i x * f i x)).trans
    (Finset.sum_congr rfl fun ω _ => ?_)).symm
  show ∏ i, w i (ω i) * f i (ω i) = (∏ i, w i (ω i)) * ∏ i, f i (ω i)
  exact Finset.prod_mul_distrib

theorem sum_pw {w : ι → α → ℝ} (hw1 : ∀ i, ∑ x, w i x = 1) : ∑ ω : ι → α, pw w ω = 1 := by
  have h := sum_pw_mul_prod w (fun _ _ => 1)
  have h1 : ∀ ω : ι → α, pw w ω * ∏ _i : ι, (1 : ℝ) = pw w ω := fun ω => by
    rw [Finset.prod_const_one, mul_one]
  calc ∑ ω : ι → α, pw w ω = ∑ ω : ι → α, pw w ω * ∏ _i : ι, (1 : ℝ) :=
        Finset.sum_congr rfl fun ω _ => (h1 ω).symm
    _ = ∏ i, ∑ x, w i x * 1 := h
    _ = 1 := Finset.prod_eq_one fun i _ => by
        simp only [mul_one]
        exact hw1 i

/-- The law of the coordinate `j`. -/
theorem sum_pw_coord {w : ι → α → ℝ} (hw1 : ∀ i, ∑ x, w i x = 1) (j : ι) (h : α → ℝ) :
    ∑ ω : ι → α, pw w ω * h (ω j) = ∑ x, w j x * h x := by
  have e := sum_pw_mul_prod w (fun i x => if i = j then h x else 1)
  have e1 : ∀ ω : ι → α, ∏ i, (if i = j then h (ω i) else 1) = h (ω j) := fun ω =>
    Fintype.prod_ite_eq' j (fun i => h (ω i))
  have e2 : ∀ i, ∑ x, w i x * (if i = j then h x else 1)
      = if i = j then ∑ x, w j x * h x else 1 := by
    intro i
    by_cases hij : i = j
    · rw [ite_eq_left hij, hij]
      exact Finset.sum_congr rfl fun x _ => by rw [ite_eq_left rfl]
    · rw [ite_eq_right hij]
      exact (Finset.sum_congr rfl fun x _ => by rw [ite_eq_right hij, mul_one]).trans (hw1 i)
  calc ∑ ω : ι → α, pw w ω * h (ω j)
      = ∑ ω : ι → α, pw w ω * ∏ i, (if i = j then h (ω i) else 1) :=
        Finset.sum_congr rfl fun ω _ => by rw [e1 ω]
    _ = ∏ i, ∑ x, w i x * (if i = j then h x else 1) := e
    _ = ∏ i, (if i = j then ∑ x, w j x * h x else 1) := Finset.prod_congr rfl fun i _ => e2 i
    _ = ∑ x, w j x * h x := Fintype.prod_ite_eq' j (fun _ => ∑ x, w j x * h x)

/-- Invariance under coordinatewise involutions that preserve the weights. -/
theorem sum_pw_comp_invol (w : ι → α → ℝ) (σ : ι → α → α) (hσ : ∀ i x, σ i (σ i x) = x)
    (hw : ∀ i x, w i (σ i x) = w i x) (F : (ι → α) → ℝ) :
    ∑ ω : ι → α, pw w ω * F (fun i => σ i (ω i)) = ∑ ω : ι → α, pw w ω * F ω := by
  let Φ : (ι → α) → (ι → α) := fun ω i => σ i (ω i)
  have hΦ : Function.Involutive Φ := fun ω => funext fun i => hσ i (ω i)
  have hpw : ∀ ω, pw w (Φ ω) = pw w ω := fun ω =>
    Finset.prod_congr rfl fun i _ => hw i (ω i)
  calc ∑ ω : ι → α, pw w ω * F (fun i => σ i (ω i))
      = ∑ ω : ι → α, pw w (Φ ω) * F (Φ ω) :=
        Finset.sum_congr rfl fun ω _ => by rw [hpw ω]
    _ = ∑ ω : ι → α, pw w ω * F ω :=
        Equiv.sum_comp (hΦ.toPerm Φ) (fun ω => pw w ω * F ω)

/-- **Independence.** If `f` depends only on the coordinates in `S` and `g`
only on the coordinates outside `S`, then `E[f g] = E[f] E[g]`. -/
theorem sum_pw_mul_of_indep {w : ι → α → ℝ} (hw1 : ∀ i, ∑ x, w i x = 1) (S : Finset ι)
    (f g : (ι → α) → ℝ)
    (hf : ∀ ω ω' : ι → α, (∀ i ∈ S, ω i = ω' i) → f ω = f ω')
    (hg : ∀ ω ω' : ι → α, (∀ i, i ∉ S → ω i = ω' i) → g ω = g ω') :
    ∑ ω : ι → α, pw w ω * (f ω * g ω)
      = (∑ ω : ι → α, pw w ω * f ω) * ∑ ω : ι → α, pw w ω * g ω := by
  let mix : (ι → α) → (ι → α) → (ι → α) := fun ω ω' i => if i ∈ S then ω i else ω' i
  let Φ : (ι → α) × (ι → α) → (ι → α) × (ι → α) := fun z => (mix z.1 z.2, mix z.2 z.1)
  have hΦ : Function.Involutive Φ := by
    intro z
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · show (if i ∈ S then (if i ∈ S then z.1 i else z.2 i)
        else (if i ∈ S then z.2 i else z.1 i)) = z.1 i
      split_ifs <;> rfl
    · show (if i ∈ S then (if i ∈ S then z.2 i else z.1 i)
        else (if i ∈ S then z.1 i else z.2 i)) = z.2 i
      split_ifs <;> rfl
  have hpw : ∀ z : (ι → α) × (ι → α),
      pw w (Φ z).1 * pw w (Φ z).2 = pw w z.1 * pw w z.2 := by
    intro z
    show (∏ i, w i (if i ∈ S then z.1 i else z.2 i))
        * (∏ i, w i (if i ∈ S then z.2 i else z.1 i))
      = (∏ i, w i (z.1 i)) * ∏ i, w i (z.2 i)
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs
    · rfl
    · exact mul_comm _ _
  have hf' : ∀ z : (ι → α) × (ι → α), f z.1 = f (Φ z).1 := fun z =>
    hf _ _ fun i hi => by
      show z.1 i = (if i ∈ S then z.1 i else z.2 i)
      rw [ite_eq_left hi]
  have hg' : ∀ z : (ι → α) × (ι → α), g z.2 = g (Φ z).1 := fun z =>
    hg _ _ fun i hi => by
      show z.2 i = (if i ∈ S then z.1 i else z.2 i)
      rw [ite_eq_right hi]
  have hsum : ∑ z : (ι → α) × (ι → α), pw w z.1 * pw w z.2 * (f z.1 * g z.1)
      = ∑ ω : ι → α, pw w ω * (f ω * g ω) :=
    calc ∑ z : (ι → α) × (ι → α), pw w z.1 * pw w z.2 * (f z.1 * g z.1)
        = ∑ x : ι → α, ∑ y : ι → α, pw w x * pw w y * (f x * g x) :=
          Fintype.sum_prod_type _
      _ = ∑ x : ι → α, pw w x * (f x * g x) * ∑ y : ι → α, pw w y :=
          Finset.sum_congr rfl fun x _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ x : ι → α, pw w x * (f x * g x) :=
          Finset.sum_congr rfl fun x _ => by rw [sum_pw hw1, mul_one]
  calc ∑ ω : ι → α, pw w ω * (f ω * g ω)
      = ∑ z : (ι → α) × (ι → α), pw w z.1 * pw w z.2 * (f z.1 * g z.1) := hsum.symm
    _ = ∑ z : (ι → α) × (ι → α),
          pw w (Φ z).1 * pw w (Φ z).2 * (f (Φ z).1 * g (Φ z).1) :=
        (Equiv.sum_comp (hΦ.toPerm Φ)
          (fun z : (ι → α) × (ι → α) => pw w z.1 * pw w z.2 * (f z.1 * g z.1))).symm
    _ = ∑ z : (ι → α) × (ι → α), (pw w z.1 * f z.1) * (pw w z.2 * g z.2) :=
        Finset.sum_congr rfl fun z _ => by
          rw [hpw z, ← hf' z, ← hg' z]
          ring
    _ = (∑ ω : ι → α, pw w ω * f ω) * ∑ ω : ι → α, pw w ω * g ω :=
        (Fintype.sum_prod_type
          (fun z : (ι → α) × (ι → α) => (pw w z.1 * f z.1) * (pw w z.2 * g z.2))).trans
          (Finset.sum_mul_sum univ univ (fun ω : ι → α => pw w ω * f ω)
            (fun ω : ι → α => pw w ω * g ω)).symm

/-- **Image of a product weight.** The image of `pw w` under the coordinatewise
map `φ` is the product of the image weights. -/
theorem sum_pw_map {β : Type*} [Fintype β] [DecidableEq β] (w : ι → α → ℝ) (φ : α → β)
    (F : (ι → β) → ℝ) :
    ∑ ω : ι → α, pw w ω * F (fun i => φ (ω i))
      = ∑ v : ι → β, pw (fun i b => ∑ x, if φ x = b then w i x else 0) v * F v := by
  have h1 : ∀ v : ι → β, pw (fun i b => ∑ x, if φ x = b then w i x else 0) v
      = ∑ ω : ι → α, if (fun i => φ (ω i)) = v then pw w ω else 0 := by
    intro v
    refine (Fintype.prod_sum (κ := fun _ : ι => α)
      (fun i x => if φ x = v i then w i x else 0)).trans (Finset.sum_congr rfl fun ω _ => ?_)
    show (∏ i, if φ (ω i) = v i then w i (ω i) else 0)
      = if (fun i => φ (ω i)) = v then ∏ i, w i (ω i) else 0
    rw [Fintype.prod_ite_zero]
    by_cases hv : (fun i => φ (ω i)) = v
    · rw [ite_eq_left hv, ite_eq_left (fun i => congrFun hv i)]
    · rw [ite_eq_right hv, ite_eq_right (fun h' => hv (funext h'))]
  calc ∑ ω : ι → α, pw w ω * F (fun i => φ (ω i))
      = ∑ ω : ι → α, ∑ v : ι → β, (if (fun i => φ (ω i)) = v then pw w ω else 0) * F v :=
        Finset.sum_congr rfl fun ω _ => by
          rw [Finset.sum_eq_single (fun i => φ (ω i))]
          · rw [ite_eq_left rfl]
          · intro v _ hv
            rw [ite_eq_right (Ne.symm hv), zero_mul]
          · intro h
            exact absurd (Finset.mem_univ _) h
    _ = ∑ v : ι → β, ∑ ω : ι → α, (if (fun i => φ (ω i)) = v then pw w ω else 0) * F v :=
        Finset.sum_comm
    _ = ∑ v : ι → β, pw (fun i b => ∑ x, if φ x = b then w i x else 0) v * F v :=
        Finset.sum_congr rfl fun v _ => by rw [h1 v, Finset.sum_mul]

end Tikhomirov.Rogozin
