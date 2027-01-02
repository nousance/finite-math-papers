module

public import Review.NearFair.Analytic.ThetaCover
public import Review.NearFair.ThetaRelations
public import Review.NearFair.CircuitExclusions

@[expose] public section

namespace NearFair.General
open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic
noncomputable section

theorem noThetaRows_row_restriction {m m' n : ℕ} (e : Fin m' ↪ Fin m)
    (W : Fin m → Fin n → Bool) (hW : NoThetaRows W) :
    NoThetaRows (fun i j => W (e i) j) := by
  rintro ⟨l, hl⟩
  apply noThetaRows_forbids_embedded W hW ((thetaEmbedding l).trans e) (thetaSigns l)
  intro j
  exact hl j

theorem noThetaRows_dropRow {m n : ℕ} {W : Fin (m + 1) → Fin n → Bool}
    (hW : NoThetaRows W) (i : Fin (m + 1)) : NoThetaRows (dropRow i W) :=
  noThetaRows_row_restriction ⟨i.succAbove, Fin.succAbove_right_injective⟩ W hW

def PairlessNoThetaRows {m n : ℕ} (W : Fin m → Fin n → Bool) : Prop :=
  NoProportionalRows (signMatrixRect W) ∧ NoThetaRows W

theorem pairlessNoThetaRows_retained {m n : ℕ} :
    RetainedByRedundantRow (PairlessNoThetaRows (m := m + 1) (n := n))
      (PairlessNoThetaRows (m := m) (n := n)) := by
  intro W i hW _ _
  exact ⟨noProportionalRows_dropRow hW.1 i, noThetaRows_dropRow hW.2 i⟩

end
end NearFair.General
