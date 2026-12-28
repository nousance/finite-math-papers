module

public import Review.SymmSharpProof.Moment
public import Review.SymmWeightProof.PivotSum

@[expose] public section

/-! # Bernoulli words and conditioning on a subword -/

noncomputable section
namespace FiniteMath.SymmWeight.Sharp
open Finset Matrix
open scoped Classical

variable {ι ρ τ : Type} [Fintype ι] [Fintype ρ] [Fintype τ] {p : ℝ}

def coin (p : ℝ) (b : Bool) := if b then p else 1-p

def prob (p : ℝ) (x : ι → Bool) := ∏ i, coin p (x i)

theorem coin_nonneg (p0 : 0 < p) (p1 : p < 1) (b : Bool) : 0 ≤ coin p b := by
  unfold coin; split <;> linarith

theorem prob_nonneg (p0 : 0 < p) (p1 : p < 1) (x : ι → Bool) : 0 ≤ prob p x :=
  prod_nonneg fun _ _ => coin_nonneg p0 p1 _

theorem sum_prob (p : ℝ) : ∑ x : ι → Bool, prob p x = 1 := by
  unfold prob
  rw [sum_prod_bool (fun _ : ι => coin p)]
  simp [coin]

theorem prob_split (p : ℝ) (e : ρ ⊕ τ ≃ ι) (x : ι → Bool) :
    prob p x = prob p (fun i => x (e (Sum.inl i))) * prob p (fun j => x (e (Sum.inr j))) := by
  unfold prob
  rw [← e.prod_comp, Fintype.prod_sum_type]

/-- Conditioning on the second subword. Only nonempty fibres require
a bound. The target for each fibre may depend on the fixed subword. -/
theorem condition (p0 : 0 < p) (p1 : p < 1) (e : ρ ⊕ τ ≃ ι) (X : Finset (ι → Bool))
    {B : ℝ} (b0 : 0 ≤ B)
    (h : ∀ y : τ → Bool, ∀ x ∈ X, (∀ j, x (e (Sum.inr j)) = y j) →
      ∃ S : Finset (ρ → Bool), mass (prob p) S ≤ B ∧
        ∀ z ∈ X, (∀ j, z (e (Sum.inr j)) = y j) → (fun i => z (e (Sum.inl i))) ∈ S) :
    mass (prob p) X ≤ B := by
  let left : (ι → Bool) → (ρ → Bool) := fun x i => x (e (Sum.inl i))
  let right : (ι → Bool) → (τ → Bool) := fun x j => x (e (Sum.inr j))
  let F := fun y => X.filter fun x => right x = y
  have cov : ∀ x ∈ X, ∃ y ∈ univ, x ∈ F y :=
    fun x hx => ⟨right x,mem_univ _,mem_filter.2 ⟨hx,rfl⟩⟩
  refine (sum_cover _ _ _ _ (prob_nonneg p0 p1) cov).trans ?_
  calc _ ≤ ∑ y : τ → Bool, B * prob p y := by
          refine sum_le_sum fun y _ => ?_
          rcases (F y).eq_empty_or_nonempty with a | ⟨x,hx⟩
          · rw [a,sum_empty]; exact mul_nonneg b0 (prob_nonneg p0 p1 _)
          obtain ⟨hx₁,hx₂⟩ := mem_filter.1 hx
          obtain ⟨S,sz,hit⟩ := h y x hx₁ (congrFun hx₂)
          refine le_trans ?_ (mul_le_mul_of_nonneg_right sz (prob_nonneg p0 p1 y))
          unfold mass
          rw [sum_mul]
          refine sum_le_inj _ _ left ?_ ?_ _ _ (fun _ => mul_nonneg (prob_nonneg p0 p1 _)
            (prob_nonneg p0 p1 _)) ?_
          · exact fun z hz => hit z (mem_filter.1 hz).1 (congrFun (mem_filter.1 hz).2)
          · intro z hz z' hz' eq
            funext i
            obtain ⟨i,rfl⟩ := e.surjective i
            cases i with
            | inl a => exact congrFun eq a
            | inr b => exact congrFun ((mem_filter.1 hz).2.trans (mem_filter.1 hz').2.symm) b
          · intro z hz
            have eq : right z = y := (mem_filter.1 hz).2
            rw [← eq]
            exact (prob_split p e z).le
    _ = _ := by rw [← mul_sum, sum_prob, mul_one]

end FiniteMath.SymmWeight.Sharp
