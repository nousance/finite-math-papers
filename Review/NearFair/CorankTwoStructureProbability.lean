module

public import Review.NearFair.CorankTwoStructureCases

@[expose] public section

namespace NearFair

open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
open scoped Classical

noncomputable section

theorem prob_prescribed_copy_le {n : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (v : Fin n → Bool) (s : Bool) :
    prob (bernVec p (Fin n)) (fun x => ∀ j, x j = xor s (v j)) ≤ h ^ n := by
  apply prob_le_atom_of_subsingleton _ _ (pow_nonneg hh n)
  · intro x
    simpa only [Fintype.card_fin] using bernVec_le_pow hp0 hp1 hp hpc x
  · intro x y hx hy
    funext j
    exact (hx j).trans (hy j).symm

/-- The deleted copy costs its full independent row probability. The
retained event is the actual pairless rectangular rank-defect event. -/
theorem prob_rowPairReduction_le {m n : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h) :
    prob (bernMat p (Fin (m + 1)) (Fin n)) RowPairReduction ≤
      2 * ((m : ℝ) + 1) * m * h ^ n *
        prob (bernMat p (Fin m) (Fin n)) (RowPairlessDefect 1) := by
  let E : (Fin (m + 1) × Fin m × Bool) → (Fin (m + 1) → Fin n → Bool) → Prop :=
    fun l A => RowPairlessDefect 1 (dropRow l.1 A) ∧ SignedCopy A (l.1.succAbove l.2.1) l.1 l.2.2
  have hb (l : Fin (m + 1) × Fin m × Bool) :
      prob (bernMat p (Fin (m + 1)) (Fin n)) (E l) ≤
        h ^ n * prob (bernMat p (Fin m) (Fin n)) (RowPairlessDefect 1) := by
    exact prob_dropRow_and_le hp0 hp1 l.1 (RowPairlessDefect 1)
      (fun W v => ∀ j, v j = xor l.2.2 (W l.2.1 j))
      (fun W _ => prob_prescribed_copy_le hp0 hp1 hh hp hpc (W l.2.1) l.2.2)
  have hcover : ∀ A, RowPairReduction A →
      ∃ l ∈ (univ : Finset (Fin (m + 1) × Fin m × Bool)), E l A := by
    rintro A ⟨k, i, s, hs, hret⟩
    exact ⟨(k, i, s), mem_univ _, hret, hs⟩
  have hu := (prob_mono (isLaw_bernMat hp0 hp1 (Fin (m + 1)) (Fin n)).nonneg hcover).trans
    (prob_exists_le (isLaw_bernMat hp0 hp1 (Fin (m + 1)) (Fin n)).nonneg univ E)
  have hs := sum_le_sum (fun l (_ : l ∈ (univ : Finset (Fin (m + 1) × Fin m × Bool))) => hb l)
  refine hu.trans (hs.trans_eq ?_)
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  ring

/-- All corank-two mass outside the first-scale structured union is bounded
by the genuinely pairless square event plus one explicit rectangular term. -/
theorem prob_corankTwo_unstructured_le {m : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h) :
    prob (bernMat p (Fin (m + 1)) (Fin (m + 1)))
        (fun A => (signMatrixRect A).rank + 2 ≤ m + 1 ∧ ¬copy2StructuredEvent (m + 1) A) ≤
      prob (bernMat p (Fin (m + 1)) (Fin (m + 1))) (PairlessRankDefect 2) +
        4 * ((m : ℝ) + 1) * m * h ^ (m + 1) *
          prob (bernMat p (Fin m) (Fin (m + 1))) (RowPairlessDefect 1) := by
  have hμ := (isLaw_bernMat hp0 hp1 (Fin (m + 1)) (Fin (m + 1))).nonneg
  have hcover := prob_mono hμ (fun A (hA : (signMatrixRect A).rank + 2 ≤ m + 1 ∧
      ¬copy2StructuredEvent (m + 1) A) => corankTwo_unstructured_cover A hA.1 hA.2)
  have houter := prob_or_le hμ (PairlessRankDefect 2)
    (fun A => RowPairReduction A ∨ RowPairReduction (fun i j => A j i))
  have hinner := prob_or_le hμ RowPairReduction (fun A => RowPairReduction (fun i j => A j i))
  have hswap := Tikhomirov.Reduction.prob_bernMat_swap p
    (RowPairReduction (m := m) (n := m + 1))
  have hr := prob_rowPairReduction_le (m := m) (n := m + 1) hp0 hp1 hh hp hpc
  linarith

end

end NearFair
