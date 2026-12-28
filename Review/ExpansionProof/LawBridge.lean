module

public import Review.ExpansionProof.Law
public import Review.ExpansionProjection.Solution

@[expose] public section

/-!
# Transport to the finite ternary laws of the exposure estimates

The source sample stores columns. The target block stores rows. Both
`optBlock` and its inverse preserve the value and the product weight of
each assignment, including the values of zero-mass assignments.
-/

noncomputable section
namespace FiniteMath.Boundary

open Finset FiniteMath.Review
open scoped Classical

variable {m l : ℕ}

def optLetter : Fin 3 ≃ Option Bool where
  toFun := ![none, some true, some false]
  invFun
    | none => 0
    | some true => 1
    | some false => 2
  left_inv a := by fin_cases a <;> rfl
  right_inv a := by rcases a with _ | ⟨_ | _⟩ <;> rfl

def optWord (m : ℕ) : Word m ≃ (Fin m → Option Bool) :=
  (Equiv.refl _).arrowCongr optLetter

def optBlock (m l : ℕ) : Sample m l ≃ ExpansionProjection.Block m l :=
  (transposeEquiv m l).trans ((Equiv.refl _).arrowCongr (optWord l))

@[simp] theorem optWord_apply (y : Word m) (i : Fin m) :
    optWord m y i = optLetter (y i) := rfl

@[simp] theorem optBlock_apply (x : Sample m l) (i : Fin m) (j : Fin l) :
    optBlock m l x i j = optLetter (x j i) := rfl

@[simp] theorem optBlock_symm_apply (M : ExpansionProjection.Block m l) (j : Fin l) (i : Fin m) :
    (optBlock m l).symm M j i = optLetter.symm (M i j) := rfl

theorem optBlock_row (x : Sample m l) (i : Fin m) :
    optBlock m l x i = optWord l (transpose x i) := rfl

theorem optBlock_transpose (x : Sample m l) :
    optBlock l m (transpose x) = fun j i => optBlock m l x i j := rfl

theorem Input_value (a : Fin 3) :
    ExpansionInput.value (optLetter a) = (letter a : ℝ) := by
  fin_cases a <;> norm_num [letter, optLetter, ExpansionInput.value]

theorem Input_entry (ρ δ : ℝ) (a : Fin 3) :
    ExpansionInput.entry ρ δ (optLetter a) = ![ρ, pos ρ δ, neg ρ δ] a := by
  fin_cases a <;> rfl

theorem Projection_value (a : Fin 3) :
    ExpansionProjection.value (optLetter a) = (letter a : ℝ) := by
  rw [ExpansionProjection.value_eq, ← ExpansionInput.value_eq, Input_value]

theorem Projection_entry (ρ δ : ℝ) (a : Fin 3) :
    ExpansionProjection.entry ρ δ (optLetter a) = ![ρ, pos ρ δ, neg ρ δ] a := by
  rw [ExpansionProjection.entry_eq, Input_entry]

theorem ternaryRealMat_optBlock (x : Sample m l) :
    _root_.RareZero.ternaryRealMat (optBlock m l x) = (mat x).map (Int.castRingHom ℝ) := by
  ext i j
  change _root_.RareZero.ternaryValue (optLetter (x j i)) = (letter (x j i) : ℝ)
  rw [← ExpansionInput.value_eq, Input_value]

theorem mat_optBlock_symm (M : ExpansionProjection.Block m l) :
    (mat ((optBlock m l).symm M)).map (Int.castRingHom ℝ) = _root_.RareZero.ternaryRealMat M := by
  rw [← ternaryRealMat_optBlock, Equiv.apply_symm_apply]

theorem Input_linear (v : Fin m → ℝ) (y : Word m) :
    ExpansionInput.linear v (optWord m y) = ∑ i, (vector y i : ℝ) * v i := by
  simp only [ExpansionInput.linear, optWord_apply, Input_value, vector]

theorem Projection_linear (v : Fin m → ℝ) (y : Word m) :
    ExpansionProjection.linear v (optWord m y) = ∑ i, (vector y i : ℝ) * v i := by
  simp only [ExpansionProjection.linear, optWord_apply, Projection_value, vector]

theorem Input_linear_row (x : Sample m l) (v : Fin l → ℝ) (i : Fin m) :
    ExpansionInput.linear v (optBlock m l x i) =
      ∑ j, (mat x i j : ℝ) * v j := Input_linear v (transpose x i)

theorem Projection_linear_row (x : Sample m l) (v : Fin l → ℝ) (i : Fin m) :
    ExpansionProjection.linear v (optBlock m l x i) =
      ∑ j, (mat x i j : ℝ) * v j := Projection_linear v (transpose x i)

theorem colMass_optWord (ρ δ : ℝ) (y : Word m) :
    colMass ρ (pos ρ δ) (neg ρ δ) y =
      ∏ i, ExpansionInput.entry ρ δ (optWord m y i) := by
  simp only [colMass, optWord_apply, Input_entry]

theorem Input_atom (ρ δ : ℝ) (v : Fin m → ℝ) (z : ℝ) :
    (∑ y : Word m, if (∑ i, (vector y i : ℝ) * v i) = z then
      colMass ρ (pos ρ δ) (neg ρ δ) y else 0) = ExpansionInput.freshAtom ρ δ v z := by
  unfold ExpansionInput.freshAtom
  rw [← (optWord m).sum_comp]
  simp only [Input_linear, ← colMass_optWord, mul_ite, mul_one, mul_zero]

theorem Projection_atom (ρ δ : ℝ) (v : Fin m → ℝ) (z : ℝ) :
    (∑ y : Word m, if (∑ i, (vector y i : ℝ) * v i) = z then
      colMass ρ (pos ρ δ) (neg ρ δ) y else 0) = ExpansionProjection.freshAtom ρ δ v z := by
  rw [ExpansionProjection.atom_eq, Input_atom]

theorem weight_optBlock (ρ δ : ℝ) (x : Sample m l) :
    weight ρ (pos ρ δ) (neg ρ δ) x = ExpansionProjection.mass ρ δ (optBlock m l x) := by
  simp only [weight, colMass, ExpansionProjection.mass, optBlock_apply, Projection_entry]
  exact prod_comm

theorem expect_optBlock (ρ δ : ℝ) (P : ExpansionProjection.Block m l → ℝ) :
    (∑ x, weight ρ (pos ρ δ) (neg ρ δ) x * P (optBlock m l x)) =
      ∑ M, ExpansionProjection.mass ρ δ M * P M := by
  simp only [weight_optBlock]
  exact (optBlock m l).sum_comp (fun M => ExpansionProjection.mass ρ δ M * P M)

theorem prob_optBlock (ρ δ : ℝ) (P : ExpansionProjection.Block m l → Prop) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun x => P (optBlock m l x)) =
      ExpansionProjection.eventMass ρ δ P := by
  rw [prob_eq_sum]
  exact expect_optBlock ρ δ (fun M => if P M then 1 else 0)

theorem prob_optBlock_symm (ρ δ : ℝ) (P : Sample m l → Prop) :
    prob ρ (pos ρ δ) (neg ρ δ) P =
      ExpansionProjection.eventMass ρ δ (fun M => P ((optBlock m l).symm M)) := by
  rw [← prob_optBlock]
  simp only [Equiv.symm_apply_apply]

theorem prob_exceptional (ρ δ α ν η : ℝ) (m l : ℕ) :
    prob ρ (pos ρ δ) (neg ρ δ)
      (fun x => ExpansionInput.exceptional ρ δ α ν η (optBlock m l x)) =
      ExpansionInput.exceptionProbability ρ δ α ν η m l := by
  rw [prob_optBlock]
  simp only [ExpansionProjection.eventMass, ExpansionProjection.mass,
    ExpansionProjection.entry_eq, ExpansionInput.exceptionProbability]

theorem prob_ternaryMat (ρ : ℝ) (P : ExpansionProjection.Block m l → Prop) :
    prob ρ (pos ρ 0) (neg ρ 0) (fun x => P (optBlock m l x)) =
      Tikhomirov.prob (_root_.RareZero.ternaryMat ρ m l) P := by
  have h (a : Option Bool) : ExpansionProjection.entry ρ 0 a = _root_.RareZero.ternary ρ a := by
    rw [ExpansionProjection.entry_eq, ExpansionInput.entry_eq]
    simp [ExpansionInput.factor]
  rw [prob_optBlock]
  simp only [ExpansionProjection.eventMass, ExpansionProjection.mass, h]
  rfl

end FiniteMath.Boundary
end
