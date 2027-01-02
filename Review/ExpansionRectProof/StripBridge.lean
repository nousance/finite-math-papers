module

public import Review.ExpansionRectProof.StripStatement
public import Review.ExpansionRectProof.LocalBridge
public import Review.ExpansionRectProof.Square

@[expose] public section

/-! # The definitions of the two steps in the language of the library -/

noncomputable section
namespace FiniteMath.Verification.ExpansionRectSteps

open Filter Module Finset FiniteMath.Boundary
open scoped Classical Matrix

variable {m n l k s t : ℕ} {ρ δ : ℝ}

theorem matrix_eq (x : Sample m n) : matrix x = realMat x :=
  ExpansionRectLocal.Bridge.matrix_eq x

theorem mean_eq (f : Matrix (Fin m) (Fin n) ℝ → ℝ) :
    mean m n ρ δ f = ∑ x : Sample m n, weight ρ (pos ρ δ) (neg ρ δ) x * f (realMat x) := by
  refine sum_congr rfl fun x _ => ?_
  rw [matrix_eq]
  rfl

theorem probability_eq (E : Matrix (Fin m) (Fin n) ℝ → Prop) :
    probability m n ρ δ E =
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m n => E (realMat x)) := by
  rw [prob_eq_sum]
  exact mean_eq _

theorem long_iff (x : Sample m n) : LongRelation t s (realMat x) ↔ OneSide.longEvent t s x := Iff.rfl

theorem witness_iff (x : Sample m n) : LocalWitness k s (realMat x) ↔ rowLocal k s x :=
  ExpansionRectLocal.Bridge.witness_iff x

theorem zeroMass_eq (u : Fin m → ℝ) :
    zeroMass ρ δ u = Review.ExpansionInput.freshAtom ρ δ u 0 :=
  ExpansionRectLocal.Bridge.zeroMass_eq u

/-- The mass of one test as a sum over words. -/
theorem zeroMass_words (u : Fin m → ℝ) : zeroMass ρ δ u =
    ∑ y : Word m, if (∑ i, u i * (letter (y i) : ℝ)) = 0 then colMass ρ (pos ρ δ) (neg ρ δ) y else 0 := by
  refine sum_congr rfl fun y _ => ?_
  have he : (∑ i, u i * ![(0:ℝ),1,-1] (y i)) = ∑ i, u i * (letter (y i) : ℝ) :=
    sum_congr rfl fun i _ => by rw [ExpansionRectLocal.Bridge.letter_eq]
  exact ite_congr (congrArg (· = 0) he) (fun _ => rfl) (fun _ => rfl)

theorem realMat_sub (r : Fin k → Fin m) (c : Fin l → Fin n) (x : Sample m n) :
    realMat (subSample r c x) = (realMat x).submatrix r c := rfl

theorem probability_mono (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    {E F : Matrix (Fin m) (Fin n) ℝ → Prop} (h : ∀ A, E A → F A) :
    probability m n ρ δ E ≤ probability m n ρ δ F := by
  rw [probability_eq, probability_eq]
  exact prob_mono hρ (pos_nonneg hρ' hδ) (neg_nonneg hρ' hδ) fun _ => h _

end FiniteMath.Verification.ExpansionRectSteps
end
