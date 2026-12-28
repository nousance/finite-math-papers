module

public import Review.CubeSectionExtraProof.SignSums

@[expose] public section
/-!
# Sign vectors in the cosets of a subspace

A chart picks coordinates that form a basis of the linear forms on the
subspace. The sign vectors of a coset then become the solutions of tests.
-/
noncomputable section
namespace CubeSections.Signs
open Finset Module
open scoped Classical

variable {n : ℕ}

/-- Sign vectors in the coset `v + W`. -/
def points (W : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {u | u - v ∈ W ∧ ∀ i, Sign (u i)}

lemma finite_points (W : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) : (points W v).Finite := by
  apply (Set.Finite.pi' (fun _ : Fin n => (Set.toFinite ({1,-1} : Set ℝ)))).subset
  exact fun u hu i => hu.2 i

/-- Coordinates that form a basis of the linear forms, with the matrix of the others. -/
structure Chart (W : Submodule ℝ (Fin n → ℝ)) where
  I : Type
  [fin : Fintype I]
  coord : I → Fin n
  A : Fin n → I → ℝ
  card : Fintype.card I = finrank ℝ W
  rep : ∀ w ∈ W, ∀ j, w j = ∑ i, A j i * w (coord i)
  lift : ∀ y : I → ℝ, (fun j => ∑ i, A j i * y i) ∈ W
  unit : ∀ i l, A (coord i) l = if l = i then 1 else 0

attribute [instance] Chart.fin

theorem exists_chart (W : Submodule ℝ (Fin n → ℝ)) : Nonempty (Chart W) := by
  obtain ⟨I,_,coord,e,he,hc⟩ := project W
  have back (y : I → ℝ) (j : Fin n) :
      (e.symm y).val j = ∑ i, (e.symm (Pi.single i 1)).val j * y i := by
    have hy : y = ∑ i, y i • (Pi.single i (1:ℝ) : I → ℝ) := by
      ext l
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [hy,map_sum]
    simp only [map_smul,Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul]
    exact sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨⟨I,coord,fun j i => (e.symm (Pi.single i 1)).val j,hc,?_,?_,?_⟩⟩
  · intro w hw j
    have h := back (e ⟨w,hw⟩) j
    rw [e.symm_apply_apply] at h
    refine h.trans (sum_congr rfl fun i _ => by rw [he])
  · intro y
    have h : (fun j => ∑ i, (e.symm (Pi.single i 1)).val j * y i) = (e.symm y).val :=
      funext fun j => (back y j).symm
    rw [h]
    exact (e.symm y).property
  · intro i l
    rw [← he,e.apply_symm_apply,Pi.single_apply]
    by_cases h : i = l
    · simp [h]
    · simp [h,Ne.symm h]

namespace Chart
variable {W : Submodule ℝ (Fin n → ℝ)} (c : Chart W) {v : Fin n → ℝ}

def off (v : Fin n → ℝ) (j : Fin n) : ℝ := (1 + v j - ∑ i, c.A j i * (1 + v (c.coord i)))/2

/-- The vector of the coset with the given signs at the chosen coordinates. -/
def up (v : Fin n → ℝ) (x : Finset c.I) (j : Fin n) : ℝ :=
  v j + ∑ i, c.A j i * (sgn x i - v (c.coord i))

lemma up_shift (x : Finset c.I) (j : Fin n) :
    (c.up v x j + 1)/2 = c.off v j + ∑ i ∈ x, c.A j i := by
  have h : ∑ i ∈ x, c.A j i = ∑ i, (if i ∈ x then c.A j i else 0) := by
    rw [← sum_filter]; simp
  have k : ∑ i, c.A j i * (sgn x i - v (c.coord i)) =
      2 * (∑ i, (if i ∈ x then c.A j i else 0)) - ∑ i, c.A j i * (1 + v (c.coord i)) := by
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by unfold sgn; split <;> ring
  rw [h,off,up,k]
  ring

lemma up_coset (x : Finset c.I) : c.up v x - v ∈ W := by
  have h : c.up v x - v = fun j => ∑ i, c.A j i * (sgn x i - v (c.coord i)) := by
    ext j; simp [up]
  rw [h]
  exact c.lift fun i => sgn x i - v (c.coord i)

lemma up_coord (x : Finset c.I) (i : c.I) : c.up v x (c.coord i) = sgn x i := by
  unfold up
  simp [c.unit]

lemma up_mem {x : Finset c.I} : c.up v x ∈ points W v ↔ x ∈ solutions univ c.A (c.off v) := by
  rw [mem_solutions]
  simp only [points,Set.mem_ofPred_eq,subset_univ,true_and,accepts]
  rw [and_iff_right (c.up_coset x)]
  exact forall_congr' fun j => by rw [← up_shift,sign_bit]

lemma up_inj : Function.Injective (c.up v) := by
  intro x y h
  ext i
  have e : sgn x i = sgn y i := by rw [← c.up_coord (v := v),h,c.up_coord]
  by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> simp [sgn,hx,hy] at e ⊢ <;> norm_num at e

lemma up_surj {u : Fin n → ℝ} (h : u ∈ points W v) :
    ∃ x, c.up v x = u := by
  refine ⟨univ.filter fun i => u (c.coord i) = 1,?_⟩
  ext j
  have e (i : c.I) : sgn (univ.filter fun i => u (c.coord i) = 1) i = u (c.coord i) := by
    rcases h.2 (c.coord i) with k|k <;> norm_num [sgn,k]
  unfold up
  simp_rw [e]
  have := c.rep _ h.1 j
  simp only [Pi.sub_apply] at this
  linarith

theorem count (P : (Fin n → ℝ) → Prop) :
    {u ∈ points W v | P u}.ncard = #((solutions univ c.A (c.off v)).filter fun x => P (c.up v x)) := by
  symm
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun x _ => c.up v x)
  · intro x hx
    obtain ⟨h,hp⟩ := mem_filter.mp hx
    exact ⟨c.up_mem.mpr h,hp⟩
  · exact fun x y _ _ h => c.up_inj h
  · rintro u ⟨hu,hp⟩
    obtain ⟨x,rfl⟩ := c.up_surj hu
    exact ⟨x,mem_filter.mpr ⟨c.up_mem.mp hu,hp⟩,rfl⟩

theorem size : (points W v).ncard = #(solutions univ c.A (c.off v)) := by
  simpa using c.count (v := v) (fun _ => True)

omit v in
lemma card_univ' : #(univ : Finset c.I) = finrank ℝ W := by rw [card_univ,c.card]

end Chart
end CubeSections.Signs
