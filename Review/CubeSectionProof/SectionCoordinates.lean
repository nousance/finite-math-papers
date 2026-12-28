module

public import Review.CubeSectionProof.FibrePowers
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Set.Card

@[expose] public section
/-!
# Projection of a real affine subspace onto independent ambient coordinates
-/

noncomputable section
namespace CubeSections
open Finset Module
open scoped Classical

variable {n : ℕ}

def sectionPoints (V : Submodule ℝ (Fin n → ℝ)) (o : Fin n → ℝ) :=
  {x : Fin n → ℝ | x - o ∈ V ∧ ∀ i, x i = 0 ∨ x i = 1}

/-- Pick a basis from the restrictions of the ambient coordinate maps. -/
lemma project (V : Submodule ℝ (Fin n → ℝ)) :
    ∃ (I : Type) (_ : Fintype I) (coord : I → Fin n) (e : V ≃ₗ[ℝ] (I → ℝ)),
      (∀ (v : V) (i : I), e v i = v.val (coord i)) ∧
      Fintype.card I = finrank ℝ V := by
  let f : Fin n → (V →ₗ[ℝ] ℝ) := fun i => (LinearMap.proj i).comp V.subtype
  have ht : Submodule.span ℝ (Set.range f) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    by_contra! h
    apply hx
    apply Subtype.ext
    exact funext fun i => h (f i) (Set.mem_range_self i)
  obtain ⟨B,hB,hspan,hlin⟩ := exists_linearIndependent ℝ (Set.range f)
  rw [ht] at hspan
  let _ := (Set.finite_range f |>.subset hB).fintype
  have hcard := finrank_span_eq_card hlin
  rw [Subtype.range_val,hspan] at hcard
  have hd : Fintype.card B = finrank ℝ V := by
    rw [← hcard]
    simp
  let coord : B → Fin n := fun u => Classical.choose (hB u.property)
  have hf (i : B) : f (coord i) = i.val := Classical.choose_spec (hB i.property)
  let g : V →ₗ[ℝ] (B → ℝ) := LinearMap.pi fun i => i.val
  have hi : Function.Injective g := by
    intro x y he
    have hs (l : V →ₗ[ℝ] ℝ) (hl : l ∈ Submodule.span ℝ B) : l x = l y := by
      induction hl using Submodule.span_induction with
      | mem l hl => exact congrFun he (⟨l,hl⟩ : B)
      | zero => rfl
      | add l r _ _ h1 h2 => simp only [LinearMap.add_apply,h1,h2]
      | smul t l _ h => simp only [LinearMap.smul_apply,h]
    apply Subtype.ext
    exact funext fun i => hs (f i) (by rw [hspan]; trivial)
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := g) (by rw [finrank_pi,hd])).mp hi
  refine ⟨B, inferInstance, coord, LinearEquiv.ofBijective g ⟨hi, hs⟩, ?_, hd⟩
  intro x i
  change i.val x = f (coord i) x
  rw [hf]


def vector {I : Type} (x : Finset I) : I → ℝ :=
  fun i => if i ∈ x then 1 else 0

lemma vector_inj {I : Type} : Function.Injective (vector (I := I)) := by
  intro x y h
  ext i
  have hi := congrFun h i
  by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> simp_all [vector]

lemma vector_sum {I : Type} (x : Finset I) :
    vector x = ∑ i ∈ x, vector {i} := by
  ext i
  rw [Finset.sum_apply]
  simp [vector]

/-- Retain an arbitrary predicate on input and output coordinates.
This lets us count a specified hyperplane in the same chart as its parent. -/
lemma chart (V : Submodule ℝ (Fin n → ℝ)) (o : Fin n → ℝ)
    {I : Type} [Fintype I] (coord : I → Fin n) (e : V ≃ₗ[ℝ] (I → ℝ))
    (he : ∀ v i, e v i = v.val (coord i)) :
    ∃ a : Fin n → I → ℝ, ∃ b : Fin n → ℝ,
      ∀ P : (I → ℝ) → (Fin n → ℝ) → Prop,
      {z ∈ sectionPoints V o | P (fun i => z (coord i)) z}.ncard =
        #((solutions univ a b).filter fun x => P (vector x) (shift a b x)) := by
  let T := V.subtype.comp e.symm.toLinearMap
  let off : I → ℝ := fun i => o (coord i)
  let b := o - T off
  let a : Fin n → I → ℝ := fun j i => T (vector {i}) j
  let lift : Finset I → Fin n → ℝ := fun x => b + T (vector x)
  have hl (x : Finset I) (j : Fin n) : lift x j = b j + ∑ i ∈ x, a j i := by
    change b j + T (vector x) j = _
    rw [vector_sum, map_sum, Finset.sum_apply]
  have inj : Function.Injective T :=
    fun _ _ h => e.symm.injective (Subtype.ext h)
  have ht (x) : shift a b x = lift x := funext fun j => (hl x j).symm
  have input (x) : (fun i => lift x (coord i)) = vector x := by
    ext i
    change o (coord i) - (e.symm off).val (coord i) + (e.symm (vector x)).val (coord i) = _
    rw [← he,← he,e.apply_symm_apply,e.apply_symm_apply]
    simp [off]
  refine ⟨a,b,fun P => ?_⟩
  symm
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun x _ => lift x)
  · intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    refine ⟨⟨?_,?_⟩,by rwa [input,← ht]⟩
    · change o - T off + T (vector x) - o ∈ V
      rw [show o - T off + T (vector x) - o = T (vector x) - T off by abel]
      exact V.sub_mem (e.symm (vector x)).property (e.symm off).property
    · intro j
      rw [hl]
      exact (mem_solutions.mp hx).2 j
  · intro x y _ _ h
    exact vector_inj (inj (add_left_cancel h))
  · intro z hz
    obtain ⟨⟨hzv,hbits⟩,hp⟩ := hz
    let v : V := ⟨z-o,hzv⟩
    let x := univ.filter fun i => z (coord i) = 1
    have hx : vector x = off + e v := by
      ext i
      rw [Pi.add_apply,he]
      change vector x i = o (coord i) + (z (coord i) - o (coord i))
      rcases hbits (coord i) with h|h <;> simp [vector,x,h]
    have hz : lift x = z := by
      change o - T off + T (vector x) = z
      rw [hx,map_add]
      have hv : T (e v) = z-o := by
        change (e.symm (e v)).val = z-o
        rw [e.symm_apply_apply]
      rw [hv]
      abel
    refine ⟨x,mem_filter.mpr ⟨?_,?_⟩,hz⟩
    case refine_2 =>
      rw [ht,← input x,hz]
      exact hp
    apply mem_solutions.mpr
    refine ⟨subset_univ _,fun j => ?_⟩
    rw [← hl,hz]
    exact hbits j

lemma coordinates (V : Submodule ℝ (Fin n → ℝ)) (o : Fin n → ℝ)
    {I : Type} [Fintype I] (coord : I → Fin n) (e : V ≃ₗ[ℝ] (I → ℝ))
    (he : ∀ v i, e v i = v.val (coord i)) :
    ∃ a : Fin n → I → ℝ, ∃ b : Fin n → ℝ,
      (sectionPoints V o).ncard = #(solutions univ a b) := by
  obtain ⟨a,b,h⟩ := chart V o coord e he
  exact ⟨a,b,by simpa using h (fun _ _ => True)⟩

end CubeSections
