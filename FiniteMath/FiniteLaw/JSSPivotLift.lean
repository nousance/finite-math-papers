module

public import FiniteMath.FiniteLaw.JSSPivotSupport
public import FiniteMath.FiniteLaw.JSSPivotSchur

@[expose] public section

/-!
# Lifting short relations from a Schur complement

A residual column relation extends to a relation among all columns
by correcting only the pivot positions. The exposed rows need no
further correction, since the remainder vanishes there.
-/

noncomputable section
namespace JSS

open Matrix

variable {q n m r h : ℕ} [Fact q.Prime]

def pivotExpand (f : Fin h → Fin n) (x : Fin h → ZMod q) : Fin n → ZMod q :=
  ∑ j, Pi.single (f j) (x j)

theorem pivotExpand_apply {f : Fin h → Fin n} (hf : Function.Injective f)
    (x : Fin h → ZMod q) (j : Fin h) :
    pivotExpand f x (f j) = x j := by
  rw [pivotExpand, Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · exact Pi.single_eq_same _ _
  · intro t _ ht
    exact Pi.single_eq_of_ne (fun he => ht (hf he.symm)) _

theorem pivotExpand_zero (f : Fin h → Fin n) (x : Fin h → ZMod q)
    (i : Fin n) (hi : i ∉ (pivotSupport x).image f) :
    pivotExpand f x i = 0 := by
  rw [pivotExpand, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases he : i = f j
  · subst i
    have hz : x j = 0 := by
      by_contra hn
      exact hi (Finset.mem_image_of_mem f (mem_pivotSupport.mpr hn))
    rw [Pi.single_eq_same, hz]
  · exact Pi.single_eq_of_ne he _

theorem pivotExpand_mulVec (A : Matrix (Fin n) (Fin n) (ZMod q))
    (f : Fin h → Fin n) (x : Fin h → ZMod q) :
    A *ᵥ pivotExpand f x = A.submatrix id f *ᵥ x := by
  rw [pivotExpand, Matrix.mulVec_sum]
  funext i
  rw [Finset.sum_apply, Matrix.mulVec_apply]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mulVec_single]
  rfl

theorem pivotExpand_card (f : Fin h → Fin n) (x : Fin h → ZMod q)
    (j : Fin r → Fin n) (y : Fin r → ZMod q) :
    (pivotSupport (pivotExpand f x - pivotExpand j y)).card ≤ (pivotSupport x).card + r := by
  have hsub : pivotSupport (pivotExpand f x - pivotExpand j y) ⊆
      (pivotSupport x).image f ∪ (pivotSupport y).image j := by
    intro i hi
    by_contra hc
    have hf : i ∉ (pivotSupport x).image f := fun ht => hc (Finset.mem_union_left _ ht)
    have hj : i ∉ (pivotSupport y).image j := fun ht => hc (Finset.mem_union_right _ ht)
    apply mem_pivotSupport.mp hi
    rw [Pi.sub_apply, pivotExpand_zero _ _ _ hf, pivotExpand_zero _ _ _ hj, sub_zero]
  have hy : (pivotSupport y).card ≤ r := by
    simpa using Finset.card_le_univ (pivotSupport y)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le (Finset.card_image_le.trans hy)))

theorem pivot_lift_null (A : Matrix (Fin n) (Fin n) (ZMod q))
    (i j : Fin r → Fin n) (f : Fin h → Fin n) (x : Fin h → ZMod q)
    (hx : (pivotRemainder A i j).submatrix id f *ᵥ x = 0) :
    A *ᵥ (pivotExpand f x - pivotExpand j ((A.submatrix i j)⁻¹ *ᵥ (A.submatrix i f *ᵥ x))) = 0 := by
  rw [pivotRemainder_submatrix, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec] at hx
  rw [mulVec_sub, pivotExpand_mulVec, pivotExpand_mulVec]
  exact hx

theorem pivot_complete_rows (M : Matrix (Fin n) (Fin n) (ZMod q)) (R : Finset (Fin n))
    (e : Fin m ≃ ↥(Rᶜ : Finset (Fin n))) (f : Fin h → Fin n)
    (hz : ∀ i ∈ R, ∀ j, M i j = 0) (x : Fin h → ZMod q)
    (hx : M.submatrix (outside e) f *ᵥ x = 0) :
    M.submatrix id f *ᵥ x = 0 := by
  funext i
  by_cases hi : i ∈ R
  · change (∑ j, M i (f j) * x j) = 0
    exact Finset.sum_eq_zero (fun j _ => by rw [hz i hi, zero_mul])
  · obtain ⟨u, hu⟩ := e.surjective ⟨i, Finset.mem_compl.mpr hi⟩
    have h : outside e u = i := congrArg Subtype.val hu
    rw [← h]
    exact congrFun hx u

theorem pivot_no_short (A : Matrix (Fin n) (Fin n) (ZMod q))
    (R C T : Finset (Fin n)) (i j : Fin r → Fin n)
    (e : Fin m ≃ ↥(Rᶜ : Finset (Fin n))) (f : Fin h ≃ ↥(Cᶜ : Finset (Fin n)))
    (W L : ℕ) (hW : W + r ≤ L) (hcatch : Catches A T L)
    (hz : ∀ u ∈ R, ∀ v, pivotRemainder A i j u v = 0)
    (hsub : T ⊆ C) (hj : ∀ t, j t ∈ C) :
    NoShortRight W ((pivotRemainder A i j).submatrix (outside e) (outside f)) := by
  intro x hne hx
  by_contra! hshort
  have hall := pivot_complete_rows _ R e _ hz x hx
  let y := (A.submatrix i j)⁻¹ *ᵥ (A.submatrix i (outside f) *ᵥ x)
  have hker : A *ᵥ (pivotExpand (outside f) x - pivotExpand j y) = 0 :=
    pivot_lift_null A i j (outside f) x hall
  have hlen := (pivotExpand_card (outside f) x j y).trans ((Nat.add_le_add_right hshort r).trans hW)
  have hc := hcatch _ hker hlen
  apply hne
  funext u
  have hf : outside f u ∉ C := Finset.mem_compl.mp (f u).property
  have ht : outside f u ∉ T := fun h => hf (hsub h)
  have hj' : outside f u ∉ (pivotSupport y).image j := by
    intro h
    obtain ⟨t, _, hu⟩ := Finset.mem_image.mp h
    exact hf (hu ▸ hj t)
  have hi : Function.Injective (outside f) :=
    fun _ _ he => f.injective (Subtype.ext he)
  have h := hc _ ht
  rw [Pi.sub_apply, pivotExpand_apply hi, pivotExpand_zero _ _ _ hj', sub_zero] at h
  exact h

end JSS
