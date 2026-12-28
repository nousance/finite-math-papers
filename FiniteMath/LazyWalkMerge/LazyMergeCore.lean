module

public import FiniteMath.LazyWalk.LazyWalk

@[expose] public section

/-!
# Replacing two columns by one

An equivalence names the distinguished columns first and second. The
merged matrix acts on the slice where the first coordinate is a fixed
multiple of the second. The discarded column accounts for at most one
dimension of the image.
-/

noncomputable section
namespace LazyWalk.Merge

open Finset Matrix Submodule
open scoped Classical

variable {I N R T : Type}

/-- The two designated indices are `e none` and `e (some none)`. -/
abbrev Order (I R : Type) := Option (Option R) ≃ I

/-- Place any two distinct indices first, in the indicated order. -/
theorem order_exists [Fintype I] {i j : I} (h : i ≠ j) :
    ∃ (R : Type) (_ : Fintype R) (e : Order I R),
      e none = i ∧ e (some none) = j := by
  let j' : {x : I // x ≠ i} := ⟨j, h.symm⟩
  let R := {x : {x : I // x ≠ i} // x ≠ j'}
  exact ⟨R, inferInstance, (Equiv.optionCongr (Equiv.optionSubtypeNe j')).trans
    (Equiv.optionSubtypeNe i), rfl, rfl⟩

/-- Fill the distinguished coordinate and the remaining coordinates independently. -/
def assemble (e : Order I R) : ((Option R → T) × T) ≃ (I → T) where
  toFun x i := (e.symm i).elim x.2 x.1
  invFun y := (fun j => y (e (some j)), y (e none))
  left_inv x := by simp
  right_inv y := by
    funext i
    obtain ⟨u, rfl⟩ := e.surjective i
    cases u <;> simp

@[simp] theorem assemble_none (e : Order I R) (x : Option R → T) (v : T) :
    assemble e (x, v) (e none) = v := by simp [assemble]

@[simp] theorem assemble_some (e : Order I R) (x : Option R → T) (v : T) (j : Option R) :
    assemble e (x, v) (e (some j)) = x j := by simp [assemble]

/-- Replace the first two columns of A by s times the first plus the second. -/
def combine (A : Matrix N I ℚ) (e : Order I R) (s : ℚ) : Matrix N (Option R) ℚ :=
  Matrix.of fun n j => j.elim (s * A n (e none) + A n (e (some none)))
    (fun r => A n (e (some (some r))))

/-- Matrix after discarding both distinguished columns. -/
def residual (A : Matrix N I ℚ) (e : Order I R) : Matrix N R ℚ :=
  A.submatrix id (fun r => e (some (some r)))

variable [Fintype I] [Fintype R]

theorem card_formula (e : Order I R) :
    Fintype.card I = Fintype.card (Option R) + 1 := by
  rw [← Fintype.card_congr e, Fintype.card_option]

omit [Fintype I] in
theorem combine_apply (A : Matrix N I ℚ) (e : Order I R) (s : ℚ) (x : Option R → ℚ) :
    (combine A e s).mulVec x =
      x none • (combine A e s).col none +
      (residual A e).mulVec (fun r => x (some r)) := by
  funext n
  simp [Matrix.mulVec, dotProduct, Fintype.sum_option, combine, residual,
    Function.swap, mul_comm]

/-- The omitted direction is the first column. Its coefficient measures
the discrepancy in the prescribed linear relation on the pair. -/
theorem decompose (A : Matrix N I ℚ) (e : Order I R) (s : ℚ) (x : I → ℚ) :
    A.mulVec x = (combine A e s).mulVec (fun j => x (e (some j))) +
      (x (e none) - s * x (e (some none))) • A.col (e none) := by
  funext n
  rw [Matrix.mulVec, dotProduct, ← e.sum_comp (fun j => A n j * x j)]
  simp only [Fintype.sum_option, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, combine, Matrix.of_apply, Option.elim_none,
    Option.elim_some, Matrix.col_apply]
  ring

theorem on_slice (A : Matrix N I ℚ) (e : Order I R) (s : ℚ) (x : I → ℚ)
    (hx : x (e none) = s * x (e (some none))) :
    A.mulVec x = (combine A e s).mulVec (fun j => x (e (some j))) := by
  rw [decompose A e s x, hx, sub_self, zero_smul, add_zero]

theorem range_le (A : Matrix N I ℚ) (e : Order I R) (s : ℚ) :
    (combine A e s).mulVecLin.range ≤ A.mulVecLin.range := by
  rintro y ⟨x, rfl⟩
  refine ⟨assemble e (x, s * x none), ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
    on_slice A e s _ (by simp)]
  simp

theorem range_le_sup (A : Matrix N I ℚ) (e : Order I R) (s : ℚ) :
    A.mulVecLin.range ≤
      (combine A e s).mulVecLin.range ⊔ Submodule.span ℚ {A.col (e none)} := by
  rintro y ⟨x, rfl⟩
  rw [Matrix.mulVecLin_apply, decompose A e s x]
  exact Submodule.mem_sup.mpr ⟨_, ⟨_, rfl⟩, _, Submodule.mem_span_singleton.mpr
    ⟨_, rfl⟩, rfl⟩



/-- Merging either preserves rank or lowers it by exactly one. -/
theorem rank_cases [Fintype N] (A : Matrix N I ℚ) (e : Order I R) (s : ℚ) :
    (combine A e s).rank = A.rank ∨ A.rank = (combine A e s).rank + 1 := by
  have h₁ := Submodule.finrank_mono (range_le A e s)
  have h₂ := (Submodule.finrank_mono (range_le_sup A e s)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have h₃ : Module.finrank ℚ (Submodule.span ℚ {A.col (e none)}) ≤ 1 := by
    by_cases h : A.col (e none) = 0
    · rw [h, span_zero_singleton, finrank_bot]
      norm_num
    · exact (finrank_span_singleton h).le
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
  omega

/-- A rank drop forces the relation on the entire preimage of the
merged image, in particular on every point of any affine fiber meeting it. -/
theorem forced_slice (A : Matrix N I ℚ) (e : Order I R) (s : ℚ)
    (hr : (combine A e s).rank < A.rank) (x : I → ℚ)
    (hx : A.mulVec x ∈ (combine A e s).mulVecLin.range) :
    x (e none) = s * x (e (some none)) := by
  by_contra h
  let B := (combine A e s).mulVecLin.range
  have hc : A.col (e none) ∈ B := by
    apply (B.smul_mem_iff (sub_ne_zero.mpr h)).mp
    rw [decompose A e s x] at hx
    exact (B.add_mem_iff_right ⟨_, rfl⟩).mp hx
  have hAB : A.mulVecLin.range ≤ B :=
    (range_le_sup A e s).trans (sup_le le_rfl ((Submodule.span_singleton_le_iff_mem _ _).mpr hc))
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin] at hr
  exact (not_le.mpr hr) (Submodule.finrank_mono hAB)

end LazyWalk.Merge
