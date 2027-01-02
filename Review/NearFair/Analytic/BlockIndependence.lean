module

public import Review.NearFair.Analytic.Marginal
public import Review.NearFair.Structured
public import Review.Tikhomirov.Reduction.BernMat

@[expose] public section

/-!
# Exact independence across a coordinate partition

These finite identities are used for the two disjoint blocks in the
both-compressible argument. They do not place a whole-matrix norm event
inside either block event.
-/

namespace FiniteMath.NearFair.Analytic

open Tikhomirov Finset
open _root_.NearFair

noncomputable section

theorem ind_and_mul (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  classical
  by_cases hP : P <;> by_cases hQ : Q <;> simp [ind, hP, hQ]

theorem prob_piW_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (μ : ∀ i, α i → ℝ)
    (P : ι → Prop) [DecidablePred P]
    (E : (∀ i : {i // P i}, α i) → Prop)
    (F : (∀ i : {i // ¬P i}, α i) → Prop) :
    prob (piW μ) (fun ω => E (fun i => ω i) ∧ F (fun i => ω i)) =
      prob (piW (fun i : {i // P i} => μ i)) E *
        prob (piW (fun i : {i // ¬P i} => μ i)) F := by
  let e := Equiv.piEquivPiSubtypeProd P α
  have hweight (ω : ∀ i, α i) :
      piW μ ω = piW (fun i : {i // P i} => μ i) (e ω).1 *
        piW (fun i : {i // ¬P i} => μ i) (e ω).2 :=
    (Fintype.prod_subtype_mul_prod_subtype P (fun i => μ i (ω i))).symm
  calc prob (piW μ) (fun ω => E (fun i => ω i) ∧ F (fun i => ω i)) =
      ∑ z : (∀ i : {i // P i}, α i) × (∀ i : {i // ¬P i}, α i),
        (piW (fun i : {i // P i} => μ i) z.1 * ind (E z.1)) *
          (piW (fun i : {i // ¬P i} => μ i) z.2 * ind (F z.2)) := by
        rw [← e.sum_comp]
        apply sum_congr rfl
        intro ω _
        change piW μ ω * ind (E (e ω).1 ∧ F (e ω).2) = _
        rw [hweight, ind_and_mul]
        ring
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [prob, Finset.sum_mul_sum]

/-- Opposite coordinate restrictions have independent probabilities. -/
theorem prob_piW_and_restrictions {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (μ : ∀ i, α i → ℝ)
    (hμ : ∀ i, ∑ a, μ i a = 1) (P : ι → Prop) [DecidablePred P]
    (E : (∀ i : {i // P i}, α i) → Prop)
    (F : (∀ i : {i // ¬P i}, α i) → Prop) :
    prob (piW μ) (fun ω => E (fun i => ω i) ∧ F (fun i => ω i)) =
      prob (piW μ) (fun ω => E (fun i => ω i)) *
        prob (piW μ) (fun ω => F (fun i => ω i)) := by
  rw [prob_piW_split]
  congr 1
  · exact (expect_piW_subtype μ hμ P (fun x => ind (E x))).symm
  · exact (expect_piW_subtype μ hμ (fun i => ¬P i) (fun x => ind (F x))).symm

/-- Exact independence from an explicit coordinate-dependence proof. -/
theorem prob_piW_and_of_coordinate_dependence {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Inhabited (α i)]
    (μ : ∀ i, α i → ℝ) (hμ : ∀ i, ∑ a, μ i a = 1)
    (P : ι → Prop) [DecidablePred P] (E F : (∀ i, α i) → Prop)
    (hE : ∀ a b, (∀ i, P i → a i = b i) → (E a ↔ E b))
    (hF : ∀ a b, (∀ i, ¬P i → a i = b i) → (F a ↔ F b)) :
    prob (piW μ) (fun a => E a ∧ F a) = prob (piW μ) E * prob (piW μ) F := by
  let E' : (∀ i : {i // P i}, α i) → Prop := fun x =>
    E (fun i => if h : P i then x ⟨i, h⟩ else default)
  let F' : (∀ i : {i // ¬P i}, α i) → Prop := fun x =>
    F (fun i => if h : ¬P i then x ⟨i, h⟩ else default)
  have he (a : ∀ i, α i) : E a ↔ E' (fun i => a i) :=
    hE _ _ (fun i hi => by simp only [dite_eq_left hi])
  have hf (a : ∀ i, α i) : F a ↔ F' (fun i => a i) :=
    hF _ _ (fun i hi => by simp only [dite_eq_left hi])
  rw [prob_congr _ (fun a => and_congr (he a) (hf a)),
    prob_piW_and_restrictions μ hμ P E' F']
  rw [← prob_congr _ he, ← prob_congr _ hf]

theorem prob_bernMat_row_embedding {ι κ ι' : Type*}
    [Fintype ι] [Fintype κ] [Fintype ι'] [DecidableEq ι] [DecidableEq κ] [DecidableEq ι']
    (p : ℝ) (e : ι' ↪ ι) (E : (ι' → κ → Bool) → Prop) :
    prob (bernMat p ι κ) (fun M => E (fun i => M (e i))) = prob (bernMat p ι' κ) E := by
  exact expect_piW_embedding (fun _ : ι => bernVec p κ)
    (fun _ => Reduction.sum_bernVec p κ) e (fun M => ind (E M))

theorem prob_bernMat_col_embedding {ι κ κ' : Type*}
    [Fintype ι] [Fintype κ] [Fintype κ'] [DecidableEq ι] [DecidableEq κ] [DecidableEq κ']
    (p : ℝ) (e : κ' ↪ κ) (E : (ι → κ' → Bool) → Prop) :
    prob (bernMat p ι κ) (fun M => E (fun i j => M i (e j))) = prob (bernMat p ι κ') E := by
  calc prob (bernMat p ι κ) (fun M => E (fun i j => M i (e j))) =
      prob (bernMat p κ ι) (fun M => E (fun i j => M (e j) i)) :=
        Reduction.prob_comp_equiv (transposeEquiv ι κ) (bernMat_transpose p)
          (fun M : κ → ι → Bool => E (fun i j => M (e j) i))
    _ = prob (bernMat p κ' ι) (fun M => E (fun i j => M j i)) :=
      prob_bernMat_row_embedding p e (fun M => E (fun i j => M j i))
    _ = prob (bernMat p ι κ') E :=
      Reduction.prob_comp_equiv (transposeEquiv κ' ι) (bernMat_transpose p) E

/-- Every selected rectangular block has exactly the smaller product law. -/
theorem prob_bernMat_block_embedding {ι κ ι' κ' : Type*}
    [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ']
    (p : ℝ) (er : ι' ↪ ι) (ec : κ' ↪ κ) (E : (ι' → κ' → Bool) → Prop) :
    prob (bernMat p ι κ) (fun M => E (fun i j => M (er i) (ec j))) =
      prob (bernMat p ι' κ') E := by
  rw [prob_bernMat_row_embedding p er (fun M => E (fun i j => M i (ec j)))]
  exact prob_bernMat_col_embedding p ec E

end

end FiniteMath.NearFair.Analytic
