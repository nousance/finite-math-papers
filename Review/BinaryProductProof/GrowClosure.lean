module

public import Review.BinaryProductProof.SpanningFormula

@[expose] public section

/-! # The completion of a set of points -/

noncomputable section
namespace SignProjection.Grow

open Finset Spanning
open scoped Classical

variable {r : ℕ}

abbrev spanP (P : Finset (Space r)) : Submodule ℝ (Space r) := Submodule.span ℝ (P : Set (Space r))

def Q (V : Submodule ℝ (Space r)) (P : Finset (Space r)) : Set (V →ₗ[ℝ] ℝ) :=
  {f | ∀ x : V, (x : Space r) ∈ P → IsSign (f x)}

def completion (P : Finset (Space r)) : Finset (Space r) :=
  (half r).filter fun x => ∃ h : x ∈ spanP P, ∀ f ∈ Q (spanP P) P, IsSign (f ⟨x, h⟩)

/-- All of `f` takes sign values on `P`. -/
def Good (f : Space r) (P : Finset (Space r)) : Prop := ∀ x ∈ P, IsSign (f ⬝ᵥ x)

/-- The same completion with forms of the whole space. -/
def cl (P : Finset (Space r)) : Finset (Space r) :=
  (half r).filter fun x => ∀ f, Good f P → IsSign (f ⬝ᵥ x)

theorem exists_dot (φ : Space r →ₗ[ℝ] ℝ) : ∃ f : Space r, ∀ x, φ x = f ⬝ᵥ x := by
  refine ⟨fun i => φ (Pi.single i 1), fun x => ?_⟩
  conv_lhs => rw [show x = ∑ i, x i • Pi.single i (1 : ℝ) by funext j; simp [Pi.single_apply]]
  rw [map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- The restriction of a form to a subspace. -/
def dotForm (f : Space r) (V : Submodule ℝ (Space r)) : V →ₗ[ℝ] ℝ where
  toFun y := f ⬝ᵥ (y : Space r)
  map_add' y z := by simp [dotProduct_add]
  map_smul' c y := by simp [dotProduct_smul]

/-- Every form on a subspace is the restriction of a form of the space. -/
theorem exists_form {V : Submodule ℝ (Space r)} (φ : V →ₗ[ℝ] ℝ) :
    ∃ f : Space r, ∀ x : V, φ x = f ⬝ᵥ (x : Space r) := by
  obtain ⟨ψ, h⟩ := LinearMap.exists_extend φ
  obtain ⟨f, hf⟩ := exists_dot ψ
  exact ⟨f, fun x => by rw [← hf, ← h]; rfl⟩

/-- A point outside a subspace is separated from it by a form. -/
theorem exists_separate {V : Submodule ℝ (Space r)} {x : Space r} (h : x ∉ V) :
    ∃ g : Space r, (∀ y ∈ V, g ⬝ᵥ y = 0) ∧ g ⬝ᵥ x = 1 := by
  obtain ⟨φ, nz, hφ⟩ := Submodule.exists_le_ker_of_notMem h
  obtain ⟨f, hf⟩ := exists_dot φ
  refine ⟨(φ x)⁻¹ • f, fun y hy => ?_, ?_⟩
  · rw [smul_dotProduct, ← hf, hφ hy, smul_zero]
  · rw [smul_dotProduct, ← hf, smul_eq_mul, inv_mul_cancel₀ nz]

theorem dot_span {f g : Space r} {P : Finset (Space r)} (h : ∀ x ∈ P, f ⬝ᵥ x = g ⬝ᵥ x) {x : Space r}
    (hx : x ∈ spanP P) : f ⬝ᵥ x = g ⬝ᵥ x := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => rw [dotProduct_add, dotProduct_add, hx, hy]
  | smul c x _ hx => rw [dotProduct_smul, dotProduct_smul, hx]

theorem not_sign_three : ¬ IsSign (3 : ℝ) := by rintro (h | h) <;> norm_num at h

theorem axis_good {P : Finset (Space r)} (hP : P ⊆ half r) (i : Fin r) : Good (Pi.single i 1) P :=
  fun x hx => by rw [single_one_dotProduct]; exact (mem_half.mp (hP hx)).1 i

theorem cl_span {P : Finset (Space r)} (hP : P ⊆ half r) {x : Space r} (hx : x ∈ cl P) : x ∈ spanP P := by
  by_contra no
  obtain ⟨g, zero, one⟩ := exists_separate no
  have nz : x ≠ 0 := fun h => no (h ▸ Submodule.zero_mem _)
  obtain ⟨i, -⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    exact nz (funext fun i => by by_contra e; exact h ⟨i, e⟩)
  have good : Good (Pi.single i 1 + (3 - x i) • g) P := by
    intro y hy
    rw [add_dotProduct, smul_dotProduct, zero y (Submodule.subset_span hy), smul_zero, add_zero]
    exact axis_good hP i y hy
  have h := (mem_filter.mp hx).2 _ good
  rw [add_dotProduct, smul_dotProduct, one, single_one_dotProduct, smul_eq_mul, mul_one,
    add_sub_cancel] at h
  exact not_sign_three h

theorem completion_eq {P : Finset (Space r)} (hP : P ⊆ half r) : completion P = cl P := by
  ext x
  constructor
  · intro hx
    obtain ⟨hx, h, all⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx, fun f good => ?_⟩
    exact all (dotForm f (spanP P)) fun y hy => good y hy
  · intro hx
    refine mem_filter.mpr ⟨(mem_filter.mp hx).1, cl_span hP hx, fun φ good => ?_⟩
    obtain ⟨f, hf⟩ := exists_form φ
    rw [hf]
    exact (mem_filter.mp hx).2 f fun y hy => by
      have := good ⟨y, Submodule.subset_span hy⟩ hy
      rwa [hf] at this

theorem subset_cl {P : Finset (Space r)} (hP : P ⊆ half r) : P ⊆ cl P :=
  fun _ hx => mem_filter.mpr ⟨hP hx, fun _ good => good _ hx⟩

theorem cl_half (P : Finset (Space r)) : cl P ⊆ half r := filter_subset _ _

theorem good_cl {P : Finset (Space r)} (hP : P ⊆ half r) {f : Space r} : Good f (cl P) ↔ Good f P :=
  ⟨fun h x hx => h x (subset_cl hP hx), fun h _ hx => (mem_filter.mp hx).2 f h⟩

theorem cl_congr {P P' : Finset (Space r)} (h : ∀ f, Good f P ↔ Good f P') : cl P = cl P' := by
  unfold cl
  simp only [h]

theorem cl_cl {P : Finset (Space r)} (hP : P ⊆ half r) : cl (cl P) = cl P := cl_congr fun _ => good_cl hP

theorem good_insert {P : Finset (Space r)} {f x : Space r} : Good f (insert x P) ↔ IsSign (f ⬝ᵥ x) ∧ Good f P := by
  unfold Good; simp

theorem cl_insert {P : Finset (Space r)} (hP : P ⊆ half r) (x : Space r) :
    cl (insert x (cl P)) = cl (insert x P) :=
  cl_congr fun f => by rw [good_insert, good_insert, good_cl hP]

theorem span_cl {P : Finset (Space r)} (hP : P ⊆ half r) : spanP (cl P) = spanP P :=
  le_antisymm (Submodule.span_le.mpr fun _ hx => cl_span hP hx)
    (Submodule.span_mono (coe_subset.mpr (subset_cl hP)))

theorem spans_cl {P : Finset (Space r)} (hP : P ⊆ half r) : Spans (cl P) ↔ Spans P := by
  unfold Spans
  rw [show Submodule.span ℝ (cl P : Set (Space r)) = Submodule.span ℝ (P : Set (Space r)) from span_cl hP]

theorem tests_cl {P : Finset (Space r)} (hP : P ⊆ half r) : tests (cl P) = tests P := by
  ext f
  exact and_congr Iff.rfl (good_cl hP)

theorem insert_half {P : Finset (Space r)} (hP : P ⊆ half r) {x : Space r} (hx : x ∈ half r) :
    insert x P ⊆ half r := insert_subset hx hP

/-- The case of a point outside the span. -/
theorem cl_outside {P : Finset (Space r)} (hP : P ⊆ half r) {x : Space r} (hx : x ∈ half r)
    (out : x ∉ spanP P) : cl (insert x P) = insert x (cl P) := by
  have hP' := insert_half hP hx
  apply Subset.antisymm
  · intro y hy
    have hy' := cl_span hP' hy
    rw [spanP, coe_insert, Submodule.mem_span_insert] at hy'
    obtain ⟨c, u, hu, rfl⟩ := hy'
    obtain ⟨g, zero, one⟩ := exists_separate out
    obtain ⟨yh, all⟩ := mem_filter.mp hy
    -- every form with sign values on `P` extends with either sign on `x`
    have key : ∀ f, Good f P → ∀ s, IsSign s → IsSign (c * s + f ⬝ᵥ u) := by
      intro f good s hs
      have h := all (f + (s - f ⬝ᵥ x) • g) (good_insert.mpr ⟨?_, fun z hz => ?_⟩)
      · rw [dotProduct_add, dotProduct_smul, add_dotProduct, add_dotProduct, smul_dotProduct,
          smul_dotProduct, zero u hu, one] at h
        simpa using h
      · rw [add_dotProduct, smul_dotProduct, one]
        simpa using hs
      · rw [add_dotProduct, smul_dotProduct, zero z (Submodule.subset_span hz), smul_zero, add_zero]
        exact good z hz
    by_cases hc : c = 0
    · subst hc
      refine mem_insert_of_mem (mem_filter.mpr ⟨yh, fun f good => ?_⟩)
      have := key f good 1 (Or.inl rfl)
      simpa using this
    · have both : ∀ f, Good f P → f ⬝ᵥ u = 0 ∧ IsSign c := by
        intro f good
        have a := key f good 1 (Or.inl rfl)
        have b := key f good (-1) (Or.inr rfl)
        rw [mul_one] at a
        rw [mul_neg, mul_one] at b
        rcases a with a | a <;> rcases b with b | b
        · exact (hc (by linarith)).elim
        · exact ⟨by linarith, Or.inl (by linarith)⟩
        · exact ⟨by linarith, Or.inr (by linarith)⟩
        · exact (hc (by linarith)).elim
      have u0 : u = 0 := funext fun i => by
        have := (both _ (axis_good hP i)).1
        rwa [single_one_dotProduct] at this
      subst u0
      rw [add_zero] at yh ⊢
      have ex : ∃ i, x i ≠ 0 := by
        by_contra h
        refine out ?_
        rw [show x = 0 from funext fun i => by by_contra e; exact h ⟨i, e⟩]
        exact Submodule.zero_mem _
      obtain ⟨i, -⟩ := ex
      have hr : r-1 < r := by have := i.isLt; omega
      have a := (mem_half.mp yh).2 ⟨r-1, hr⟩ (by simp; omega)
      have b := (mem_half.mp hx).2 ⟨r-1, hr⟩ (by simp; omega)
      rw [Pi.smul_apply, b, smul_eq_mul, mul_one] at a
      rw [a, one_smul]
      exact mem_insert_self _ _
  · intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact subset_cl hP' (mem_insert_self _ _)
    · refine mem_filter.mpr ⟨cl_half _ hy, fun f good => ?_⟩
      exact (mem_filter.mp hy).2 f (good_insert.mp good).2

/-- The case of a point inside the span. -/
theorem cl_inside {P : Finset (Space r)} (hP : P ⊆ half r) {x : Space r} (hx : x ∈ half r)
    (h : x ∈ spanP P) : cl (insert x P) = (half r).filter fun y =>
      ∃ h' : y ∈ spanP P, ∀ f ∈ Q (spanP P) P, IsSign (f ⟨x, h⟩) → IsSign (f ⟨y, h'⟩) := by
  have hP' := insert_half hP hx
  have same : spanP (insert x P) = spanP P := by
    rw [spanP, coe_insert, Submodule.span_insert_eq_span h]
  ext y
  constructor
  · intro hy
    refine mem_filter.mpr ⟨cl_half _ hy, same ▸ cl_span hP' hy, fun φ good hφ => ?_⟩
    obtain ⟨f, hf⟩ := exists_form φ
    rw [hf] at hφ ⊢
    refine (mem_filter.mp hy).2 f (good_insert.mpr ⟨hφ, fun z hz => ?_⟩)
    have := good ⟨z, Submodule.subset_span hz⟩ hz
    rwa [hf] at this
  · intro hy
    obtain ⟨yh, h', all⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨yh, fun f good => ?_⟩
    obtain ⟨hf, good⟩ := good_insert.mp good
    exact all (dotForm f (spanP P)) (fun z hz => good z hz) hf

/-! ## The statements for `completion` -/

theorem completion_properties {P : Finset (Space r)} (hP : P ⊆ half r) :
    P ⊆ completion P ∧ spanP (completion P) = spanP P ∧
      Q (spanP P) (completion P) = Q (spanP P) P ∧ completion (completion P) = completion P := by
  rw [completion_eq hP]
  refine ⟨subset_cl hP, span_cl hP, ?_, by rw [completion_eq (cl_half P), cl_cl hP]⟩
  ext φ
  refine ⟨fun h x hx => h x (subset_cl hP hx), fun h x hx => ?_⟩
  obtain ⟨f, hf⟩ := exists_form φ
  rw [hf]
  refine (mem_filter.mp hx).2 f fun y hy => ?_
  have := h ⟨y, Submodule.subset_span hy⟩ hy
  rwa [hf] at this

theorem one_more_row {P : Finset (Space r)} (hP : P ⊆ half r) {x : Space r} (hx : x ∈ half r) :
    completion (insert x P) = completion (insert x (completion P)) ∧
    (∀ h : x ∈ spanP P, completion (insert x P) = (half r).filter fun y =>
      ∃ h' : y ∈ spanP P, ∀ f ∈ Q (spanP P) P, IsSign (f ⟨x, h⟩) → IsSign (f ⟨y, h'⟩)) ∧
    (x ∉ spanP P → completion (insert x P) = insert x (completion P)) := by
  rw [completion_eq hP, completion_eq (insert_half hP hx), completion_eq (insert_half (cl_half P) hx)]
  exact ⟨(cl_insert hP x).symm, cl_inside hP hx, cl_outside hP hx⟩

end SignProjection.Grow
