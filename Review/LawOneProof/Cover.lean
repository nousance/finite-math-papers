module

public import Review.LawOneProof.Lattice

/-! The unrestricted corank-one problem reduces to estimates on a single
rectangle with every maximal minor nonzero. A failure of balance is
measured on retained columns. A failure of clearing is measured on
retained rows. Each is tested against the independent deleted vector. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper.SquareProof

open Matrix Finset NumberField JSS.Sparse
open scoped Classical

variable {q n W : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι] {w : ι → ℝ}
  {A : ι → ℤ_[q]} {K : Type*} [Field K] {a : ι → K} {b : ι → ZMod q}

def full (a : ι → K) (Y : Matrix (Fin n) (Fin (n+1)) ι) : Prop :=
  ∀ j : Fin (n+1), ((Y.map a).submatrix id j.succAbove).det ≠ 0

theorem del_full {X : Matrix (Fin (n+1)) (Fin (n+1)) ι} (h : ¬Minor n (X.map a))
    (i : Fin (n+1)) : full a (del X i) :=
  fun j e => h ⟨i.succAboveOrderEmb,j.succAboveOrderEmb,e⟩

theorem full_rank {Y : Matrix (Fin n) (Fin (n+1)) ι} (h : full a Y) : n ≤ (Y.map a).rank := by
  have hr := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (h 0)))
  rw [Fintype.card_fin] at hr
  exact hr.ge.trans (Matrix.rank_submatrix_le (Y.map a) _ _)

def perm (i : Fin (n+1)) := (finSuccEquiv n).trans (finSuccEquiv' i).symm

def bring (X : Matrix (Fin (n+1)) (Fin (n+1)) ι) (i : Fin (n+1)) :=
  X.submatrix (perm i) id

theorem bring_mass (w : ι → ℝ) (i : Fin (n+1)) (D : Matrix (Fin (n+1)) (Fin (n+1)) ι → Prop) :
    mass w (fun X => D (bring X i)) = mass w D := by
  apply Fintype.sum_equiv (Matrix.reindex (perm i).symm (Equiv.refl _))
  intro X
  have hw : weight w (bring X i) = weight w X :=
    (perm i).prod_comp (fun l => ∏ j, w (X l j))
  change (if D (bring X i) then weight w X else 0) = if D (bring X i) then weight w (bring X i) else 0
  rw [hw]

theorem mark_at (R : Matrix (Fin n) (Fin (n+1)) ι → Prop)
    {X : Matrix (Fin (n+1)) (Fin (n+1)) ι} (h : residual a 1 W b X)
    (i : Fin (n+1)) (hR : R (del X i)) : marked a W b R (bring X i) := by
  have e : deleteFirst (bring X i) = del X i := by
    ext l j
    simp [deleteFirst,bring,perm,del]
  unfold marked
  rw [e]
  have hm : ¬Minor n (X.map a) := h.2.2.2
  refine ⟨hR,full_rank (del_full hm i),?_,?_⟩
  · exact (Matrix.rank_submatrix_le (X.map a) (perm i) id).trans (by have := h.2.2.1; omega)
  · intro v hv hker
    apply h.1 v hv
    funext l
    obtain ⟨l,rfl⟩ := (perm i).surjective l
    exact congrFun hker l

theorem rank_embed (φ : K →+* ℚ_[q]) (hφ : ∀ i, φ (a i) = A i)
    (m n : ℕ) (M : Matrix (Fin m) (Fin n) ι) :
    (M.map (fun i ↦ (A i : ℚ_[q]))).rank ≤ (M.map a).rank := by
  have h := rank_specialization_le (M.map a) φ (RingHom.id K) Function.injective_id
  simpa [Matrix.map_map,Function.comp_def,hφ] using h

variable [NumberField K]

def bad (a : ι → K) (L : ℝ) (Y : Matrix (Fin n) (Fin (n+1)) ι) : Prop :=
  full a Y ∧ ¬(Balanced a L Y ∧ Clears a L Y)

theorem dense_cover (ha : ∀ i, IsIntegral ℤ (a i)) {C L : ℝ} (hC : 0 ≤ C)
    (hA : ∀ i, ∀ σ : K →+* ℂ, ‖σ (a i)‖ ≤ C)
    {X : Matrix (Fin (n+1)) (Fin (n+1)) ι} (h : residual a 1 W b X) :
    (∃ i, marked a W b (bad a L) (bring X i) ∨ marked a W b (bad a L) (bring Xᵀ i)) ∨
      few a W b (boxSize K C L (n+1)) Xᵀ := by
  have ht := residual_transpose h
  by_cases hb : Balanced a L (del Xᵀ 0)
  · have hd : ((X.map a)ᵀ).det = 0 := by
      by_contra hn
      have hr := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
      rw [rank_transpose,Fintype.card_fin] at hr
      have := h.2.2.1
      omega
    obtain ⟨x,hx,hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    obtain ⟨i,hi,hσ⟩ := hb x hx (by funext j; exact congrFun hker ((0 : Fin (n+1)).succAbove j))
    by_cases hc : Clears a L (del X i)
    · exact Or.inr (few_of_clears ha hC hA h.2.1 hi hker hc hσ)
    · exact Or.inl ⟨i,Or.inl (mark_at _ h i ⟨del_full h.2.2.2 i,fun p => hc p.2⟩)⟩
  · exact Or.inl ⟨0,Or.inr (mark_at _ ht 0 ⟨del_full ht.2.2.2 0,fun p => hb p.1⟩)⟩

theorem dense_cost (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (φ : K →+* ℚ_[q]) (hφ : ∀ i, φ (a i) = A i)
    (ha : ∀ i, IsIntegral ℤ (a i)) {C L B t : ℝ} (hC : 0 ≤ C)
    (hA : ∀ i, ∀ σ : K →+* ℂ, ‖σ (a i)‖ ≤ C)
    (hB : TestBound w A W (n+1) B) (ht : 0 ≤ t)
    (hcost : mass w (bad (n := n) a L) * B ≤ t^2) :
    mass w (residual (n := n+1) a 1 W (fun i => PadicInt.toZMod (A i))) ≤
      ((n+1 : ℕ) : ℝ) * (2*t) + boxSize K C L (n+1) * B := by
  let b := fun i => PadicInt.toZMod (A i)
  let D := marked (n := n) a W b (bad a L)
  let E (i : Fin (n+1)) (X : Matrix (Fin (n+1)) (Fin (n+1)) ι) := D (bring X i) ∨ D (bring Xᵀ i)
  have hd : mass w D ≤ t := by
    have hi : (mass w D)^2 ≤ t^2 := (marked_bound hw (rank_embed φ hφ) _ hB).trans hcost
    nlinarith
  have he (i : Fin (n+1)) : mass w (E i) ≤ 2*t := by
    refine (mass_or_le hw (fun X => D (bring X i)) (fun X => D (bring Xᵀ i))).trans ?_
    rw [mass_transpose (fun X => D (bring X i)),bring_mass,two_mul]
    exact add_le_add hd hd
  have hm := mass_union_le hw (fun X => ∃ i, E i X) E (fun _ h => h) he
  rw [Fintype.card_fin] at hm
  have hs' : 0 ≤ boxSize K C L (n+1) := by unfold boxSize; rw [← sq]; positivity
  refine (mass_mono hw (fun _ h => dense_cover (L := L) ha hC hA h)).trans ((mass_or_le hw _ _).trans ?_)
  exact add_le_add hm ((mass_transpose _).le.trans (few_bound (fun i => (hw i).le) hs φ hφ hs' hB))

end JSS.Proper.SquareProof
