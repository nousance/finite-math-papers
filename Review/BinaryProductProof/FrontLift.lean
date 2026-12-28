module

public import Review.BinaryProductProof.FrontCover
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # Two fields and integer representatives

Choose actual columns for a basis modulo two. To lift independent vectors,
apply an integer matrix representing a left inverse modulo two. -/

noncomputable section
namespace SignProjection.Front.Parity

open Set Module
open scoped Classical


def rep (z : K) : ℤ := z.val

@[simp] theorem rep_zero : rep 0 = 0 := by simp [rep]
@[simp] theorem rep_one : rep 1 = 1 := rfl
@[simp] theorem rep_cast (z : K) : (rep z : K) = z := by simp [rep]
@[simp] theorem rep_mul (a b : K) : rep (a*b) = rep a * rep b := by
  rcases bit a with rfl | rfl <;> simp

theorem rep_add (a b : K) : rep (a+b) + 2 * rep (a*b) = rep a + rep b := by
  have two : (1:K) + 1 = 0 := rfl
  rcases bit a with rfl | rfl <;> rcases bit b with rfl | rfl <;> simp [two]

variable {X Y I : Type} [Fintype X] [Fintype I]

theorem to_singles (v : X → K) :
    ∑ x, v x • (Pi.single x 1 : X → K) = v := by
  funext x
  simp [Finset.sum_apply, Pi.single_apply]

/-- A family of integral columns independent modulo two is independent over the reals. -/
theorem lift_independent (a : I → X → ℤ)
    (h : LinearIndependent K (fun i x => (a i x : K))) :
    LinearIndependent ℝ (fun i x => (a i x : ℝ)) := by
  let p : I → X → K := fun i x => a i x
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination K p)
    (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 h))
  have eval (i : I) : f (p i) = Pi.single i 1 := by
    have e := LinearMap.congr_fun hf (Pi.single i 1)
    simpa [Fintype.linearCombination_apply, Pi.single_apply] using e
  let v (i : I) (x : X) := rep (f (Pi.single x 1) i)
  let B : Matrix I I ℤ := Matrix.of fun i j => ∑ x, v i x * a j x
  have red : B.map (fun z => (z : K)) = 1 := by
    ext i j
    have e := congrFun (eval j) i
    rw [← to_singles (p j)] at e
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply] at e
    simpa [B, v, Matrix.one_apply, p, mul_comm, eq_comm] using e
  have nz : B.det ≠ 0 := by
    have e := Int.cast_det (R := K) B
    rw [red, Matrix.det_one] at e
    intro he
    simp [he] at e
  have nz' : (B.map (fun z => (z : ℝ))).det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast nz
  refine Fintype.linearIndependent_iff.2 ?_
  intro c hc i
  have ker : (B.map (fun z => (z : ℝ))).mulVec c = 0 := by
    funext j
    simp only [Matrix.mulVec, dotProduct, B, Matrix.map_apply, Matrix.of_apply, Int.cast_sum,
      Int.cast_mul, Finset.sum_mul, mul_assoc, Pi.zero_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro x _
    have eq := congrFun hc x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at eq
    rw [← Finset.mul_sum]
    convert mul_eq_zero_of_right (v j x : ℝ) eq using 2
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero nz' ker) i

/-- Take actual columns, so their integral representatives are still columns. -/
theorem choose_columns (N : Matrix X Y K) :
    ∃ (p : Fin N.rank → X → K) (q : Fin N.rank → Y → K),
      LinearIndependent K p ∧ (∀ i, ∃ y, p i = N.col y) ∧
      ∀ x y, N x y = ∑ i, p i x * q i y := by
  obtain ⟨s, sub, eq, ind⟩ := exists_linearIndependent K (range N.col)
  have count : Fintype.card s = N.rank := by
    rw [← finrank_span_eq_card ind, Subtype.range_coe, eq, Matrix.finrank_span_range_col]
  let e := (Fintype.equivFinOfCardEq count).symm
  let p : Fin N.rank → X → K := fun i => e i
  have ra : range p = s := by
    change range (Subtype.val ∘ e) = s
    rw [Function.Surjective.range_comp e.surjective, Subtype.range_coe]
  have expand : ∀ y, ∃ v : Fin N.rank → K, ∑ i, v i • p i = N.col y := by
    intro y
    rw [← Submodule.mem_span_range_iff_exists_fun K, ra, eq]
    exact Submodule.subset_span ⟨y, rfl⟩
  choose c hc using expand
  refine ⟨p, fun i y => c y i, ind.comp e e.injective, ?_, ?_⟩
  · intro i
    exact (sub (e i).property).imp fun y hy => hy.symm
  · intro x y
    simpa [Finset.sum_apply, mul_comm, Matrix.col] using (congrFun (hc y) x).symm

end SignProjection.Front.Parity
