module

public import Review.NearFair.Fiber
public import Review.NearFair.Relations
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

/-!
# Largest-atom bound for affine linear constraints on a sign vector

Independent columns provide the coordinates uniquely determined by the
remaining ones. The product-law fiber theorem then gives `h^rank(A)` for
every affine system `A x = b`, including arbitrary deterministic shifts.
-/

namespace NearFair

open Finset Matrix Tikhomirov

noncomputable section

theorem signBool_injective : Function.Injective (fun b : Bool => if b then (1 : ℝ) else -1) := by
  intro a b h
  cases a <;> cases b <;> norm_num at h <;> rfl

/-- Rank-many pivot coordinates determine every vector in an affine fiber. -/
theorem exists_linear_fiber_coordinates {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix κ ι ℝ) :
    ∃ S : Finset ι, S.card = A.rank ∧ ∀ x y : ι → ℝ,
      A *ᵥ x = A *ᵥ y → (∀ i, i ∉ S → x i = y i) → x = y := by
  classical
  obtain ⟨τ, a, ha, hspan, hLI⟩ := exists_linearIndependent' ℝ A.col
  let : Finite τ := Finite.of_injective a ha
  let : Fintype τ := Fintype.ofFinite τ
  let S := univ.image a
  have hcard : S.card = A.rank := by
    have hd := finrank_span_eq_card hLI
    rw [hspan, Matrix.finrank_span_range_col] at hd
    dsimp only [S]
    rw [Finset.card_image_of_injective _ ha, card_univ]
    exact hd.symm
  refine ⟨S, hcard, fun x y hxy hkeep => ?_⟩
  let d : ι → ℝ := x - y
  have hzero : A *ᵥ d = 0 := by
    rw [show d = x - y from rfl, Matrix.mulVec_sub, hxy, sub_self]
  have hoff (i : ι) (hi : i ∉ S) : d i = 0 := by
    change x i - y i = 0
    rw [hkeep i hi, sub_self]
  have hsum : (∑ i : ι, d i • A.col i) = 0 := by
    funext k
    have hk := congrFun hzero k
    change (∑ i, A k i * d i) = 0 at hk
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.zero_apply, mul_comm] using hk
  have hrestrict : (∑ j : τ, d (a j) • A.col (a j)) = ∑ i : ι, d i • A.col i := by
    rw [← Finset.sum_image (f := fun i => d i • A.col i) (s := univ) (g := a)
      (fun i _ j _ hij => ha hij)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    rw [hoff i hi, zero_smul]
  have hselected : (∑ j : τ, d (a j) • (A.col ∘ a) j) = 0 := hrestrict.trans hsum
  have hcoeff := Fintype.linearIndependent_iff.mp hLI (fun j => d (a j)) hselected
  funext i
  by_cases hi : i ∈ S
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact sub_eq_zero.mp (hcoeff j)
  · exact hkeep i hi

theorem sign_affine_mass_le_rank {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (A : Matrix κ ι ℝ) (b : κ → ℝ) :
    columnMass p (fun x => A *ᵥ (fun i => if x i then (1 : ℝ) else -1) = b) ≤ h ^ A.rank := by
  classical
  obtain ⟨S, hcard, huniq⟩ := exists_linear_fiber_coordinates A
  let : Fintype {i // i ∈ S} := Subtype.fintype _
  have hc : Fintype.card {i // i ∈ S} = A.rank := by simpa [Fintype.card_subtype] using hcard
  rw [← hc]
  apply columnMass_le_of_unique_fibers hp0 hp1 hh hp hpc (fun i => i ∈ S)
  intro x y hx hy hkeep
  have heq := huniq (fun i => if x i then (1 : ℝ) else -1)
    (fun i => if y i then (1 : ℝ) else -1) (hx.trans hy.symm)
    (fun i hi => by rw [hkeep i hi])
  funext i
  exact signBool_injective (congrFun heq i)

end

end NearFair
