module

public import Review.SymmSharpProof.Compression
public import Review.SymmSharpProof.Cover

@[expose] public section

/-! # Writing a set with small deficiency as a heavy affine graph -/

noncomputable section
namespace FiniteMath.SymmWeight.Sharp
open Finset Matrix Module FiniteMath.SymmCount
open scoped Classical

variable {s m : ℕ} {p : ℝ} {I : Finset (Fin s)}

theorem index_injective (I : Finset (Fin s)) : Function.Injective (index I) :=
  Subtype.val_injective.comp I.equivFin.symm.injective

theorem index_mem (I : Finset (Fin s)) (i : Fin I.card) : index I i ∈ I :=
  (I.equivFin.symm i).2

theorem index_surj {j : Fin s} (hj : j ∈ I) : ∃ i, index I i = j :=
  ⟨I.equivFin ⟨j,hj⟩, by simp [index]⟩

theorem coords_inj {D : Space s} (full : lrank D I = lrank D univ) {v : Fin s → ℚ}
    (hv : v ∈ D) (h : project (index I) v = 0) : v = 0 := by
  refine eq_zero_of_full D I full v hv fun j hj => ?_
  obtain ⟨i,rfl⟩ := index_surj hj
  exact congrFun h i

/-- The coordinate representation of the linear space D on the inputs I. -/
def Chart (D : Space s) (I : Finset (Fin s)) (B : Matrix (Fin I.card) (Fin Iᶜ.card) ℚ) : Prop :=
  ∀ v ∈ D, project (index Iᶜ) v = project (index I) v ᵥ* B

theorem exists_chart (D : Space s) :
    ∃ (I : Finset (Fin s)) (B : Matrix (Fin I.card) (Fin Iᶜ.card) ℚ),
      I.card = finrank ℚ D ∧ lrank D I = I.card ∧ Chart D I B := by
  let r := rankFn D
  obtain ⟨I,-,c₁,c₂,-,-⟩ := extend _ r ∅ ∅ (by rw [r.empty]; simp) (by rw [r.empty]; simp)
  rw [card_empty,zero_add,lrank_univ] at c₁
  rw [empty_union] at c₂
  let f := (project (index I)).comp D.subtype
  have inj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact sub_eq_zero.1 (coords_inj c₂ (D.sub_mem x.2 y.2) (by rw [map_sub,sub_eq_zero]; exact h))
  have sur : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show finrank ℚ D = finrank ℚ (Fin I.card → ℚ) by rw [Module.finrank_fin_fun,c₁])).1 inj
  let e := LinearEquiv.ofBijective f ⟨inj,sur⟩
  let L := (project (index Iᶜ)).comp (D.subtype.comp e.symm.toLinearMap)
  refine ⟨I,(LinearMap.toMatrix' L)ᵀ,c₁,by rwa [c₁,← lrank_univ],fun v hv => ?_⟩
  rw [Matrix.vecMul_transpose,LinearMap.toMatrix'_mulVec]
  change _ = project (index Iᶜ) ((e.symm (e ⟨v,hv⟩) : D) : Fin s → ℚ)
  rw [LinearEquiv.symm_apply_apply]

def subword (I : Finset (Fin s)) (z : Cube s) := z ∘ index I

theorem value_subword (I : Finset (Fin s)) (z : Cube s) :
    value (subword I z) = project (index I) (value z) := rfl

theorem subword_inj {X : Finset (Cube s)} (full : lrank (diffs X) I = lrank (diffs X) univ) :
    Set.InjOn (subword I) (X : Set (Cube s)) := by
  intro x hx y hy h
  have eq : value x - value y = 0 := by
    refine coords_inj full (Submodule.subset_span ⟨x,hx,y,hy,rfl⟩) ?_
    rw [map_sub,sub_eq_zero,← value_subword,← value_subword,h]
  have v := sub_eq_zero.mp eq
  funext i
  have t := congrFun v i
  unfold value at t
  cases hx : x i <;> cases hy : y i <;> simp_all

theorem outWeight_part (I : Finset (Fin s)) (z : Cube s) (p : ℝ) :
    outWeight p (subword I z) = ∏ i ∈ I, tilted p (z i) := by
  rw [prod_subtype I (p := (· ∈ I)) (fun _ => Iff.rfl)]
  exact I.equivFin.symm.prod_comp (fun i => tilted p (z i))

theorem score_split (I : Finset (Fin s)) (z : Cube s) (p : ℝ) :
    outWeight p z = (1/q p)^I.card * (prob p (subword I z) * outWeight p (subword Iᶜ z)) := by
  have prod : outWeight p (subword I z) = (1/q p)^I.card * prob p (subword I z) := by
    unfold outWeight wgt prob
    simp only [tilted_eq,prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
    rw [div_pow,one_pow]; ring
  rw [← mul_assoc,← prod,outWeight_part,outWeight_part,prod_mul_prod_compl]
  rfl

def unitCost (p : ℝ) := Real.logb 2 (1/q p)

theorem unitCost_pos (p0 : 0 < p) (p1 : p < 1) : 0 < unitCost p :=
  Real.logb_pos one_lt_two ((one_lt_div (q_pos p0)).2 (q_lt p0 p1))

theorem heavy_chart (p0 : 0 < p) {X : Finset (Cube s)}
    (large : (2:ℝ)^(unitCost p*((dim X:ℝ)-m)) ≤ mass (outWeight p) X)
    {B : Matrix (Fin I.card) (Fin Iᶜ.card) ℚ}
    (sz : I.card = dim X) (basis : lrank (diffs X) I = I.card) (graph : Chart (diffs X) I B) :
    ∃ b T Y, HeavyGraph p m B b T Y := by
  have q0 := q_pos p0
  have hn : X.Nonempty := by
    by_contra! h
    rw [h,mass,sum_empty] at large
    exact (not_lt.2 large) (by positivity)
  obtain ⟨z₀,hz₀⟩ := hn
  let b := value (subword Iᶜ z₀) - value (subword I z₀) ᵥ* B
  let Y := fun x : Cube I.card => fun j => decide ((value x ᵥ* B + b) j = 1)
  have field : ∀ z ∈ X, value (subword Iᶜ z) = value (subword I z) ᵥ* B + b := by
    intro z hz
    have eq := graph (value z-value z₀) (Submodule.subset_span ⟨z,hz,z₀,hz₀,rfl⟩)
    rw [map_sub,map_sub,← value_subword,← value_subword,← value_subword,← value_subword,
      sub_vecMul] at eq
    unfold b; rw [← sub_add_cancel (value (subword Iᶜ z)) (value (subword Iᶜ z₀)),eq]
    abel
  have hit : ∀ z ∈ X, Y (subword I z) = subword Iᶜ z := by
    intro z hz
    funext j
    unfold Y
    rw [← field z hz]
    cases h : subword Iᶜ z j <;> simp [value,h]
  refine ⟨b,X.image (subword I),Y,?_,?_⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.1 hx
    rw [hit z hz,field z hz]
  · have inj := subword_inj (show lrank (diffs X) I = lrank (diffs X) univ by
      rw [lrank_univ,basis,sz])
    apply le_of_mul_le_mul_left _ (show 0 < (1/q p)^I.card by positivity)
    rw [sum_image inj, mul_sum]
    have eq : (2:ℝ)^(unitCost p*((dim X:ℝ)-m)) = (1/q p)^I.card * q p^m := by
      rw [Real.rpow_mul two_pos.le,unitCost,Real.rpow_logb two_pos (by norm_num) (by positivity),
        Real.rpow_sub (by positivity),Real.rpow_natCast,Real.rpow_natCast,sz]
      simp
    rw [eq] at large
    refine large.trans (sum_le_sum fun z hz => le_of_eq ?_)
    rw [hit z hz,score_split I]

end FiniteMath.SymmWeight.Sharp
