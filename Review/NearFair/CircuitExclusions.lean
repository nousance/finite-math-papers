module

public import Review.NearFair.Analytic.Circuits
public import Review.NearFair.PropertyRecurrence

@[expose] public section

/-!
# Circuit exclusions retained by redundant-row deletion

The column exclusions are properties of the actual right kernel. The row
exclusions pass to a subfamily directly. These facts discharge the deterministic
retention condition of the general incompressible recurrence.
-/

namespace NearFair

open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic

noncomputable section

def NoShortRows (K : Finset ℕ) {m n : ℕ} (W : Fin m → Fin n → Bool) : Prop :=
  NoProportionalRows (signMatrixRect W) ∧ ∀ k ∈ K, ¬HasBalancedCircuit k W

def NoShortBoth (K : Finset ℕ) {m n : ℕ} (W : Fin m → Fin n → Bool) : Prop :=
  NoShortRows K W ∧ NoShortRows K (fun j i => W i j)

theorem balancedColumn_iff_kernel {r m n : ℕ} (e : Fin r ↪ Fin n)
    (σ : Fin r → Bool) (W : Fin m → Fin n → Bool) :
    BalancedCircuitOn e σ (fun j i => W i j) ↔
      signMatrixRect W *ᵥ embeddedRelation e (fun i => copySign (σ i)) = 0 := by
  have he : embeddedRelation e (fun i => copySign (σ i)) ᵥ* (signMatrixRect W).transpose =
      ∑ i, copySign (σ i) • (signMatrixRect W).transpose (e i) :=
    embeddedRelation_vecMul e _ _
  rw [vecMul_transpose] at he
  rw [he]
  constructor
  · intro h
    funext j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      signMatrixRect, Matrix.transpose_apply]
      using h j
  · intro h j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      signMatrixRect, Matrix.transpose_apply]
      using congrFun h j

theorem noBalancedColumn_of_kernel_iff {r m m' n : ℕ}
    (A : Fin m → Fin n → Bool) (B : Fin m' → Fin n → Bool)
    (hker : ∀ x, signMatrixRect B *ᵥ x = 0 ↔ signMatrixRect A *ᵥ x = 0)
    (hA : ¬HasBalancedCircuit r (fun j i => A i j)) :
    ¬HasBalancedCircuit r (fun j i => B i j) := by
  rintro ⟨e, σ, hB⟩
  exact hA ⟨e, σ, (balancedColumn_iff_kernel e σ A).mpr
    ((hker _).mp ((balancedColumn_iff_kernel e σ B).mp hB))⟩

theorem noShortRows_dropRow {m n : ℕ} {K : Finset ℕ}
    {W : Fin (m + 1) → Fin n → Bool} (hW : NoShortRows K W) (i : Fin (m + 1)) :
    NoShortRows K (dropRow i W) := by
  refine ⟨noProportionalRows_dropRow hW.1 i, ?_⟩
  intro k hk
  exact noBalancedCircuit_row_restriction
    ⟨i.succAbove, Fin.succAbove_right_injective⟩ W (hW.2 k hk)

theorem noShortBoth_retained {m n : ℕ} (K : Finset ℕ) :
    RetainedByRedundantRow (NoShortBoth K (m := m + 1) (n := n))
      (NoShortBoth K (m := m) (n := n)) := by
  intro W i hW _ hker
  refine ⟨noShortRows_dropRow hW.1 i, ?_, ?_⟩
  · exact noProportionalCols_of_kernel_iff hW.2.1 hker
  · intro k hk
    exact noBalancedColumn_of_kernel_iff W (dropRow i W) hker (hW.2.2 k hk)

theorem noShortRows_retained {m n : ℕ} (K : Finset ℕ) :
    RetainedByRedundantRow (NoShortRows K (m := m + 1) (n := n))
      (NoShortRows K (m := m) (n := n)) := by
  intro W i hW _ _
  exact noShortRows_dropRow hW i

theorem noShortBoth_transpose {m n : ℕ} (K : Finset ℕ)
    (W : Fin m → Fin n → Bool) :
    NoShortBoth K (fun j i => W i j) ↔ NoShortBoth K W := and_comm

end

end NearFair
