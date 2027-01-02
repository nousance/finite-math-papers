module

public import Review.ExpansionRectProof.LocalStatement
public import Review.ExpansionRectProof.Omitted
public import Review.ExpansionProof.OneReview
public import Review.ExpansionProof.OneWideLocal
public import Review.ExpansionProof.LocalRank

@[expose] public section

/-! # The statement definitions in the language of the library -/

noncomputable section
namespace FiniteMath.Verification.ExpansionRectLocal

open Filter Module Finset FiniteMath.Boundary
open scoped Classical Matrix

namespace Bridge

abbrev Old := @FiniteMath.Boundary.Verification.Rectangles.FiniteSum.Admissible

variable {m n k s t : ℕ} {ρ δ : ℝ}

theorem letter_eq (i : Fin 3) : ![(0:ℝ),1,-1] i = (letter i : ℝ) := by
  fin_cases i <;> norm_num [letter]

theorem matrix_eq (x : Sample m n) :
    Matrix.of (fun i j => ![(0:ℝ),1,-1] (x j i)) = realMat x := by
  ext i j
  exact letter_eq (x j i)

theorem probability_eq (E : Matrix (Fin m) (Fin n) ℝ → Prop) :
    probability m n ρ δ E =
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m n => E (realMat x)) := by
  refine sum_congr rfl fun x _ => ?_
  exact ite_congr (congrArg E (matrix_eq x)) (fun _ => rfl) (fun _ => rfl)

theorem witness_iff (x : Sample m n) : LocalWitness k s (realMat x) ↔ rowLocal k s x :=
  (rowLocal_iff_finrank x).symm

theorem support_card (u : Fin m → ℝ) : (support u).card = twoSupport u := rfl

theorem long_iff (x : Sample m n) : LongRelation t s (realMat x) ↔ OneSide.longEvent t s x := Iff.rfl

theorem zeroMass_eq (u : Fin m → ℝ) :
    zeroMass ρ δ u = Review.ExpansionInput.freshAtom ρ δ u 0 := by
  rw [← Input_atom]
  refine sum_congr rfl fun y _ => ?_
  have he : (∑ i, u i * ![(0:ℝ),1,-1] (y i)) = ∑ i, (vector y i : ℝ) * u i :=
    sum_congr rfl fun i _ => by rw [letter_eq, mul_comm]; rfl
  exact ite_congr (congrArg (· = 0) he) (fun _ => rfl) (fun _ => rfl)

theorem exceptional_iff (p : ℝ) (x : Sample m n) :
    Exceptional ρ δ p s (realMat x) ↔ OneSide.zeroBad ρ δ p s x := by
  refine exists_congr fun u => ?_
  rw [zeroMass_eq, normal_iff_vecMul_eq_zero]
  rfl

theorem ell_eq {j : ℕ} (hj : 1 ≤ j) : ell j = Expansion.ell j :=
  (Expansion.ell_isGreatest hj).csSup_eq

theorem cap_eq (H : ℕ) : cap H = OneSide.supportCap H := by
  apply le_antisymm
  · refine Finset.sup_le fun d hd => ?_
    obtain ⟨_, hd'⟩ := mem_Icc.mp hd
    rw [ell_eq (by omega)]
    exact le_sup (f := fun d => d * Expansion.ell (H+1-d)) (mem_range.mpr (by omega))
  · refine Finset.sup_le fun d hd => ?_
    have hd' := mem_range.mp hd
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp
    · rw [← ell_eq (by omega)]
      exact le_sup (f := fun d => d * ell (H+1-d)) (mem_Icc.mpr ⟨h, by omega⟩)

end Bridge

end FiniteMath.Verification.ExpansionRectLocal
end
