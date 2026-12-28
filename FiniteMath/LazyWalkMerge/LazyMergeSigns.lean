module

public import FiniteMath.LazyWalkMerge.LazyMergeCore

@[expose] public section

/-!
# Fair signs under a pair relation

The sign relation either equates a pair of coordinates or requires them
to be opposite. Fixing either relation halves the number of free words.
The mass in the merged system is therefore twice the joint mass of
hitting the target and satisfying the relation in the original system.
-/

noncomputable section
namespace LazyWalk

open Finset
open scoped Classical

variable {I N R : Type}

namespace Merge

/-- True selects equal signs and false selects opposite signs. -/
def direction (same : Bool) : ℚ := if same then 1 else -1

def mate (same : Bool) (x : Bit) : Bit := if same then x else 1 - x

private lemma bit_cases (x : Bit) : x = 0 ∨ x = 1 :=
  (show ∀ y : Bit, y = 0 ∨ y = 1 by decide) x

private lemma sign0 : sign 0 = -1 := by decide
private lemma sign1 : sign 1 = 1 := by decide

theorem mate_iff (same : Bool) (x y : Bit) :
    x = mate same y ↔ (sign x : ℚ) = direction same * sign y := by
  rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;>
    cases same <;> norm_num [mate, direction, sign0, sign1]

theorem mate_sign (same : Bool) (x : Bit) :
    (sign (mate same x) : ℚ) = direction same * sign x :=
  (mate_iff same _ _).mp rfl

private lemma mate_indicator (same : Bool) (x y : Bit) :
    2 * (if x = mate same y then (1 : ℝ) else 0) =
      1 + (if same then (1 : ℝ) else -1) * ((sign x : ℝ) * sign y) := by
  rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;>
    cases same <;> norm_num [mate, sign0, sign1]

variable [Fintype I]

/-- Number of fair-sign words attaining the target. -/
def hits (A : Matrix N I ℚ) (b : N → ℚ) : ℝ :=
  ∑ x : I → Bit, if A.mulVec (fun i => (sign (x i) : ℚ)) = b then 1 else 0

/-- Sum of the indicated sign products over the same words. -/
def products (A : Matrix N I ℚ) (b : N → ℚ) (i j : I) : ℝ :=
  ∑ x : I → Bit, if A.mulVec (fun l => (sign (x l) : ℚ)) = b
    then (sign (x i) : ℝ) * sign (x j) else 0

/-- Count only hits satisfying the prescribed relation. -/
def linked (A : Matrix N I ℚ) (b : N → ℚ) (i j : I) (same : Bool) : ℝ :=
  ∑ x : I → Bit, if A.mulVec (fun l => (sign (x l) : ℚ)) = b ∧ x i = mate same (x j)
    then 1 else 0

theorem signMass_hits (A : Matrix N I ℚ) (b : N → ℚ) :
    signMass A b = hits A b / 2 ^ Fintype.card I := rfl

theorem hits_pos {A : Matrix N I ℚ} {b : N → ℚ} (h : 0 < signMass A b) :
    0 < hits A b := by
  rw [signMass_hits, lt_div_iff₀ (by positivity), zero_mul] at h
  exact h

theorem hits_range {A : Matrix N I ℚ} {b : N → ℚ} (h : 0 < signMass A b) :
    b ∈ A.mulVecLin.range := by
  have hh := hits_pos h
  by_contra hn
  have he (x : I → Bit) : A.mulVec (fun i => (sign (x i) : ℚ)) ≠ b :=
    fun h' => hn ⟨_, h'⟩
  simp [hits, he] at hh

theorem twice_linked (A : Matrix N I ℚ) (b : N → ℚ) (i j : I) (same : Bool) :
    2 * linked A b i j same =
      hits A b + (if same then (1 : ℝ) else -1) * products A b i j := by
  rw [linked, hits, products, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : A.mulVec (fun l => (sign (x l) : ℚ)) = b
  · simpa only [h, and_true, true_and, ite_true] using mate_indicator same (x i) (x j)
  · simp [h]

variable [Fintype R]

/-- A linked sign word is uniquely specified by a word on the merged matrix. -/
theorem hits_combine (A : Matrix N I ℚ) (e : Order I R) (same : Bool) (b : N → ℚ) :
    hits (combine A e (direction same)) b = linked A b (e none) (e (some none)) same := by
  let f (x : I → Bit) : ℝ :=
    if A.mulVec (fun l => (sign (x l) : ℚ)) = b ∧
      x (e none) = mate same (x (e (some none))) then 1 else 0
  change hits _ _ = ∑ x, f x
  rw [hits]
  rw [← (assemble e).sum_comp f, Fintype.sum_prod_type]
  refine sum_congr (by ext; simp) ?_
  intro x _
  rw [Fintype.sum_eq_single (mate same (x none))]
  · let y := assemble e (x, mate same (x none))
    have hs : A.mulVec (fun l => (sign (y l) : ℚ)) =
        (combine A e (direction same)).mulVec (fun l => (sign (x l) : ℚ)) := by
      rw [on_slice A e (direction same) _ (by simp [y, mate_sign])]
      simp [y]
    change _ = f y
    simp only [f, hs]
    simp [y]
  · intro u hu
    simp [f, hu]

theorem signMass_combine (A : Matrix N I ℚ) (e : Order I R) (same : Bool) (b : N → ℚ) :
    signMass (combine A e (direction same)) b =
      2 * linked A b (e none) (e (some none)) same / 2 ^ Fintype.card I := by
  rw [signMass_hits, hits_combine, card_formula e, pow_succ]
  ring

/-- When the rank drops, a nonempty merged fiber exhausts the original one. -/
theorem double_of_drop (A : Matrix N I ℚ) (e : Order I R) (same : Bool) (b : N → ℚ)
    (hr : (combine A e (direction same)).rank < A.rank)
    (hm : 0 < signMass (combine A e (direction same)) b) :
    signMass (combine A e (direction same)) b = 2 * signMass A b := by
  have hb := hits_range hm
  have he : linked A b (e none) (e (some none)) same = hits A b := by
    apply sum_congr rfl
    intro x _
    by_cases h : A.mulVec (fun l => (sign (x l) : ℚ)) = b
    · have hre : x (e none) = mate same (x (e (some none))) :=
        (mate_iff same _ _).mpr
          (forced_slice A e _ hr (fun l => (sign (x l) : ℚ)) (by rw [h]; exact hb))
      simp [h, hre]
    · simp [h]
  rw [signMass_combine, he, signMass_hits, mul_div_assoc]

end Merge

/-- The conditional sign product given that the target is reached.
We use it only when the number of hits is positive. -/
def condPair [Fintype I] (A : Matrix N I ℚ) (b : N → ℚ) (i j : I) : ℝ :=
  Merge.products A b i j / Merge.hits A b

theorem Merge.signMass_condPair [Fintype I] [Fintype R]
    (A : Matrix N I ℚ) (e : Merge.Order I R) (same : Bool) (b : N → ℚ)
    (hm : 0 < signMass A b) :
    signMass (combine A e (direction same)) b =
      (1 + (if same then (1 : ℝ) else -1) * condPair A b (e none) (e (some none))) *
        signMass A b := by
  have hh := (hits_pos hm).ne'
  rw [signMass_combine, twice_linked, condPair, signMass_hits]
  field_simp

end LazyWalk
