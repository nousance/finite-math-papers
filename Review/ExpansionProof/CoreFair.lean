module
public import Review.ExpansionProof.Core

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Core

open Module Finset Function
open scoped Classical

variable {m k : ℕ}

/-- Embedding of a Boolean sign word into the common alphabet 0,+1,-1. -/
def asWord (x : Fin m → Bool) : Word m := fun i => if x i then 1 else 2

theorem asWord_injective : Injective (asWord (m := m)) := by
  intro x y h
  funext i
  have hi := congrFun h i
  unfold asWord at hi
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi ⊢

theorem asWord_value (x : Fin m → Bool) :
    (fun i => (vector (asWord x) i : ℝ)) = signs x := by
  funext i
  simp only [vector, asWord, signs, comp_apply]
  cases x i <;> norm_num [sign,FiniteMath.Review.ExpansionGeometry.sign,letter]

theorem asWord_weight (x : Fin m → Bool) :
    colMass 0 (1/2) (1/2) (asWord x) = 1 / (2 : ℝ)^m := by
  have he (i : Fin m) : ![(0:ℝ),1/2,1/2] (asWord x i) = 1/2 := by
    unfold asWord
    cases x i <;> rfl
  simp only [colMass, he, prod_const,card_univ,Fintype.card_fin,div_pow,one_pow]

theorem asWord_of_mass {y : Word m} (h : colMass 0 (1/2) (1/2) y ≠ 0) :
    ∃ x, asWord x = y := by
  refine ⟨fun i => decide (y i = 1), ?_⟩
  funext i
  have hi : y i ≠ 0 := by
    intro he
    apply h
    exact prod_eq_zero (mem_univ i) (by rw [he]; rfl)
  unfold asWord
  change (if decide (y i = 1) then 1 else 2) = y i
  generalize y i = a at *
  fin_cases a <;> simp_all

/-- Integrate any test function under the zero-free fair law. Zero-probability
words remain in the common sample space and contribute zero to the sum. -/
theorem sum_word_fair (f : Word m → ℝ) :
    (∑ y : Word m, f y * colMass 0 (1/2) (1/2) y) =
      (∑ x, f (asWord x)) / (2:ℝ)^m := by
  let S := univ.image (asWord (m := m))
  rw [← sum_subset (s₁ := S) (subset_univ _) (by
    intro y _ hy
    have h : colMass 0 (1/2) (1/2) y = 0 := by
      by_contra h
      obtain ⟨x,rfl⟩ := asWord_of_mass h
      exact hy (mem_image_of_mem _ (mem_univ x))
    rw [h,mul_zero])]
  rw [show S = _ from rfl, sum_image asWord_injective.injOn]
  simp only [asWord_weight,mul_one_div,sum_div]

theorem column_fair (V : Space m) :
    (∑ y : Word m, if (fun i => (vector y i : ℝ)) ∈ V then colMass 0 (1/2) (1/2) y else 0) =
      ((accepted V).card : ℝ) / 2^m := by
  have h := sum_word_fair (m := m)
    (fun y => if (fun i => (vector y i : ℝ)) ∈ V then 1 else 0)
  simpa only [ite_mul,one_mul,zero_mul,asWord_value,sum_boole,accepted] using h

end FiniteMath.Boundary.Core
end
