module

public import Review.ProductCompleteProof.Test

@[expose] public section

/-! # Labels relative to a nonsingular submatrix

An entry is `x ⬝ A⁻¹ y`, where `x` is the row on the columns of a nonsingular submatrix `A` and
`y` is the column on its rows. -/

noncomputable section
namespace SignProjection.Complete

open Set Module

variable {d : ℕ} {I J : Type}

/-- A nonsingular submatrix that determines all entries. -/
structure Frame (M : Matrix I J ℝ) (d : ℕ) where
  r : Fin d → I
  c : Fin d → J
  det : (M.submatrix r c).det ≠ 0
  fac : ∀ i j, M i j = (fun k => M i (c k)) ⬝ᵥ ((M.submatrix r c)⁻¹).mulVec (fun k => M (r k) j)

namespace Frame

variable {M : Matrix I J ℝ} (f : Frame M d)

abbrev A : Matrix (Fin d) (Fin d) ℝ := M.submatrix f.r f.c
abbrev x (i : I) : Fin d → ℝ := fun k => M i (f.c k)
abbrev y (j : J) : Fin d → ℝ := fun k => M (f.r k) j

theorem unit : IsUnit f.A.det := isUnit_iff_ne_zero.2 f.det

theorem entry (i : I) (j : J) : M i j = f.x i ⬝ᵥ f.A⁻¹.mulVec (f.y j) := f.fac i j

theorem entry' (i : I) (j : J) : M i j = Matrix.vecMul (f.x i) f.A⁻¹ ⬝ᵥ f.y j := by
  rw [← Matrix.dotProduct_mulVec]; exact f.entry i j

theorem read_row (v : Fin d → ℝ) (k : Fin d) : v ⬝ᵥ f.A⁻¹.mulVec (f.y (f.c k)) = v k := by
  rw [Matrix.dotProduct_mulVec]
  have : Matrix.vecMul (Matrix.vecMul v f.A⁻¹) f.A = v := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ f.unit, Matrix.vecMul_one]
  exact congrFun this k

theorem read_col (v : Fin d → ℝ) (k : Fin d) : f.x (f.r k) ⬝ᵥ f.A⁻¹.mulVec v = v k := by
  have : f.A.mulVec (f.A⁻¹.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ f.unit, Matrix.one_mulVec]
  exact congrFun this k

theorem row_mem (v : Fin d → ℝ) :
    (fun j => v ⬝ᵥ f.A⁻¹.mulVec (f.y j)) ∈ Submodule.span ℝ (range M.row) := by
  have : (fun j => v ⬝ᵥ f.A⁻¹.mulVec (f.y j)) = ∑ k, Matrix.vecMul v f.A⁻¹ k • M.row (f.r k) := by
    funext j
    rw [Matrix.dotProduct_mulVec, Finset.sum_apply]
    rfl
  rw [this]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem col_mem (v : Fin d → ℝ) :
    (fun i => f.x i ⬝ᵥ f.A⁻¹.mulVec v) ∈ Submodule.span ℝ (range M.col) := by
  have : (fun i => f.x i ⬝ᵥ f.A⁻¹.mulVec v) = ∑ k, f.A⁻¹.mulVec v k • M.col (f.c k) := by
    funext i
    rw [Finset.sum_apply, dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [this]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end Frame

theorem exists_frame [Fintype I] [Fintype J] (M : Matrix I J ℝ) (rank : M.rank = d) :
    Nonempty (Frame M d) := by
  obtain ⟨c, ind, span⟩ := choose_family M.col ((Matrix.finrank_span_range_col M).trans rank)
  let P : Matrix I (Fin d) ℝ := M.submatrix id c
  have rankP : finrank ℝ (Submodule.span ℝ (range P.row)) = d := by
    rw [Matrix.finrank_span_range_row, ← Matrix.finrank_span_range_col]
    exact (finrank_span_eq_card ind).trans (Fintype.card_fin d)
  obtain ⟨r, ind', -⟩ := choose_family P.row rankP
  let A : Matrix (Fin d) (Fin d) ℝ := M.submatrix r c
  have unit : IsUnit A := (Matrix.linearIndependent_row_iff_isUnit (A := A)).1 ind'
  have det : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).1 unit).ne_zero
  refine ⟨⟨r, c, det, fun i j => ?_⟩⟩
  have mem : M.col j ∈ Submodule.span ℝ (range (M.col ∘ c)) := by
    rw [span]; exact Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 mem
  have entry (i : I) : M i j = (fun k => M i (c k)) ⬝ᵥ w := by
    have h := congrFun hw i
    rw [Finset.sum_apply] at h
    exact h.symm.trans (Finset.sum_congr rfl fun k _ => mul_comm _ _)
  have yj : (fun k => M (r k) j) = A.mulVec w := funext fun k => entry (r k)
  change _ = _ ⬝ᵥ A⁻¹.mulVec _
  rw [yj, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 det),
    Matrix.one_mulVec]
  exact entry i

/-- Zero-one tables that contain all zero-one lines in the spans of the lines, once each. -/
structure Full (M : Matrix I J ℝ) : Prop where
  bits : ∀ i j, M i j = 0 ∨ M i j = 1
  rows : Function.Injective M.row
  cols : Function.Injective M.col
  row_mem : ∀ v, Bits v → v ∈ Submodule.span ℝ (range M.row) → ∃ i, M.row i = v
  col_mem : ∀ v, Bits v → v ∈ Submodule.span ℝ (range M.col) → ∃ j, M.col j = v

variable {I' J' : Type} {M : Matrix I J ℝ} {M' : Matrix I' J' ℝ}

/-- One direction of the comparison of the row labels. -/
theorem label_mem (m : Full M) (m' : Full M') (f : Frame M d) (f' : Frame M' d) (eA : f.A = f'.A)
    (lattice : AddSubgroup.closure (range f.x) ≤ AddSubgroup.closure (range f'.x))
    {n n' : ℕ} {c : Fin n → J} {c' : Fin n' → J'}
    (gen : ∀ j, squares (f'.y j) ∈ Submodule.span ℝ (range fun k => squares (f'.y (c' k))))
    (sum : ∑ k, squares (f.y (c k)) = ∑ k, squares (f'.y (c' k))) (i : I) :
    ∃ i', f'.x i' = f.x i := by
  let z := Matrix.vecMul (f.x i) f.A⁻¹
  have hy (j) : Bits (f.y j) := fun k => m.bits _ _
  have hy' (j) : Bits (f'.y j) := fun k => m'.bits _ _
  have int (j : J') : ∃ n : ℤ, z ⬝ᵥ f'.y j = n := by
    have h : f.x i ∈ AddSubgroup.closure (range f'.x) :=
      lattice (AddSubgroup.subset_closure ⟨i, rfl⟩)
    have key : ∀ v ∈ AddSubgroup.closure (range f'.x),
        ∃ n : ℤ, v ⬝ᵥ f'.A⁻¹.mulVec (f'.y j) = n := by
      intro v hv
      induction hv using AddSubgroup.closure_induction with
      | mem v hv =>
        obtain ⟨i', rfl⟩ := hv
        rw [← f'.entry]
        rcases m'.bits i' j with h | h
        · exact ⟨0, by simp [h]⟩
        · exact ⟨1, by simp [h]⟩
      | zero => exact ⟨0, by simp⟩
      | add v w _ _ hv hw =>
        obtain ⟨a, ha⟩ := hv
        obtain ⟨b, hb⟩ := hw
        exact ⟨a + b, by rw [add_dotProduct, ha, hb]; push_cast; rfl⟩
      | neg v _ hv =>
        obtain ⟨a, ha⟩ := hv
        exact ⟨-a, by rw [neg_dotProduct, ha]; push_cast; rfl⟩
    obtain ⟨n, hn⟩ := key _ h
    exact ⟨n, by rw [← hn, ← eA, Matrix.dotProduct_mulVec]⟩
  have pos (j : J') : 0 ≤ test z (squares (f'.y j)) := by
    obtain ⟨n, hn⟩ := int j
    rw [test_squares z (hy' j), hn]
    exact test_nonneg n
  have total : ∑ k, test z (squares (f'.y (c' k))) = 0 := by
    rw [← map_sum, ← sum, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [test_squares z (hy _), test_zero, ← f.entry']
    exact m.bits _ _
  have each := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => pos (c' k)).1 total
  have all (j : J') : z ⬝ᵥ f'.y j = 0 ∨ z ⬝ᵥ f'.y j = 1 := by
    rw [← test_zero, ← test_squares z (hy' j), ← LinearMap.mem_ker]
    refine Submodule.span_le.2 ?_ (gen j)
    rintro _ ⟨k, rfl⟩
    exact each k (Finset.mem_univ k)
  have eq (j : J') : z ⬝ᵥ f'.y j = f.x i ⬝ᵥ f'.A⁻¹.mulVec (f'.y j) := by
    rw [← eA, Matrix.dotProduct_mulVec]
  obtain ⟨i', hi⟩ := m'.row_mem (fun j => f.x i ⬝ᵥ f'.A⁻¹.mulVec (f'.y j))
    (fun j => by beta_reduce; rw [← eq]; exact all j) (f'.row_mem _)
  refine ⟨i', funext fun k => ?_⟩
  exact (congrFun hi (f'.c k)).trans (f'.read_row _ k)

/-- The column labels follow. -/
theorem col_label_mem (m : Full M) (m' : Full M') (f : Frame M d) (f' : Frame M' d)
    (eA : f.A = f'.A) (back : ∀ i', ∃ i, f.x i = f'.x i') (j : J) : ∃ j', f'.y j' = f.y j := by
  obtain ⟨j', hj⟩ := m'.col_mem (fun i => f'.x i ⬝ᵥ f'.A⁻¹.mulVec (f.y j)) (fun i' => by
    obtain ⟨i, hi⟩ := back i'
    simp only [← hi, ← eA]
    rw [← f.entry]; exact m.bits i j) (f'.col_mem _)
  exact ⟨j', funext fun k => (congrFun hj (f'.r k)).trans (f'.read_col _ k)⟩

theorem Frame.x_inj (f : Frame M d) (m : Full M) : Function.Injective f.x := fun i i' h =>
  m.rows (funext fun j => by
    change M i j = M i' j
    rw [f.entry i, f.entry i', h])

theorem Frame.y_inj (f : Frame M d) (m : Full M) : Function.Injective f.y := fun j j' h =>
  m.cols (funext fun i => by
    change M i j = M i j'
    rw [f.entry i j, f.entry i j', h])

/-- Equal labels give a bijection. -/
theorem match_labels {A B V : Type} {u : A → V} {v : B → V} (hu : Function.Injective u)
    (hv : Function.Injective v) (h : ∀ a, ∃ b, v b = u a) (h' : ∀ b, ∃ a, u a = v b) :
    ∃ e : A ≃ B, ∀ a, v (e a) = u a := by
  choose e he using h
  choose g hg using h'
  exact ⟨⟨e, g, fun a => hu ((hg _).trans (he a)), fun b => hv ((he _).trans (hg b))⟩, he⟩

/-- Two tables with the same submatrix, lattice and quadratic form agree up to permutations. -/
theorem same_table (m : Full M) (m' : Full M') (f : Frame M d) (f' : Frame M' d) (eA : f.A = f'.A)
    (lattice : AddSubgroup.closure (range f.x) = AddSubgroup.closure (range f'.x))
    {n n' : ℕ} {c : Fin n → J} {c' : Fin n' → J'}
    (gen : ∀ j, squares (f.y j) ∈ Submodule.span ℝ (range fun k => squares (f.y (c k))))
    (gen' : ∀ j, squares (f'.y j) ∈ Submodule.span ℝ (range fun k => squares (f'.y (c' k))))
    (sum : ∑ k, squares (f.y (c k)) = ∑ k, squares (f'.y (c' k))) :
    ∃ (e : I ≃ I') (g : J ≃ J'), ∀ i j, M i j = M' (e i) (g j) := by
  have rows := label_mem m m' f f' eA lattice.le gen' sum
  have rows' := label_mem m' m f' f eA.symm lattice.ge gen sum.symm
  obtain ⟨e, he⟩ := match_labels (f.x_inj m) (f'.x_inj m') rows rows'
  obtain ⟨g, hg⟩ := match_labels (f.y_inj m) (f'.y_inj m')
    (col_label_mem m m' f f' eA rows') (col_label_mem m' m f' f eA.symm rows)
  exact ⟨e, g, fun i j => by rw [f.entry, f'.entry, he, hg, eA]⟩

end SignProjection.Complete
