module
public import Review.NearFair.RefinedCompressible.HeadProbability
public import Review.NearFair.RefinedCompressible.Incompressible
public import Review.NearFair.Pairless.Deterministic
public import Review.NearFair.CircuitExclusions
@[expose] public section
namespace NearFair.RefinedCompressible
open Finset Tikhomirov Compressible FiniteMath.NearFair.Analytic
noncomputable section

def HasScaleABLeftKernel {m n : ℕ} (M : ℕ) (K δ : ℝ) (W : Fin m → Fin n → Bool) : Prop :=
  HasScaleABKernel M K δ (fun j i => W i j)

def IndependentHeads {m n : ℕ} (M : ℕ) (W : Fin m → Fin n → Bool) : Prop :=
  ∃ S : Finset (Fin m), S.card < M ∧ IndependentHead S W

def UnequalHeads {m n : ℕ} (M : ℕ) (W : Fin m → Fin n → Bool) : Prop :=
  ∃ S : Finset (Fin m), S.card < M ∧ HasUnequalMagnitudeRelation (headRows S W)

def CircuitFreeRowDependence {m n : ℕ} (Q : Finset ℕ) (W : Fin m → Fin n → Bool) : Prop :=
  (signMatrixRect W).rank < m ∧ NoShortRows Q W

theorem prob_scaleABLeft_transpose (p K δ : ℝ) (M m n : ℕ) :
    prob (bernMat p (Fin m) (Fin n)) (HasScaleABLeftKernel M K δ) =
      prob (bernMat p (Fin n) (Fin m)) (HasScaleABKernel M K δ) :=
  Reduction.prob_bernMat_swap p _

theorem rectangular_kernel_cover {p K δ : ℝ} (hK : 64 ≤ K) {m n M k : ℕ}
    (W : Fin m → Fin n → Bool) (hdep : (signMatrixRect W).rank < m)
    (hhead : ∀ S : Finset (Fin m), S.card < M →
      ¬LinearIndependent ℝ (signMatrixRect (fun i : S => W i)) →
      HasUnequalMagnitudeRelation (headRows S W) ∨ HasBalancedCircuit k W) :
    HasIncompressibleLeftKernel δ (scaleNu K M) W ∨ HasScaleABLeftKernel M K δ W ∨
      ¬CenteredNormEvent p K (fun j i => W i j) ∨ IndependentHeads M W ∨
        UnequalHeads M W ∨ HasBalancedCircuit k W := by
  obtain ⟨y, hy, hker⟩ := Pairless.exists_unit_left_kernel W hdep
  by_cases hcomp : y ∈ Comp m δ (scaleNu K M)
  · rcases scale_trichotomy hK M y (Tikhomirov.Compressible.mem_sphere_iff.mp hy) with hA | hB | hC
    · exact Or.inr (Or.inl ⟨y, hcomp, Or.inl hA, hker⟩)
    · exact Or.inr (Or.inl ⟨y, hcomp, Or.inr hB, hker⟩)
    · apply Or.inr
      apply Or.inr
      by_cases hnorm : CenteredNormEvent p K (fun j i => W i j)
      · apply Or.inr
        obtain ⟨S, hS0, hSM, τ, hτ, hlarge, htail⟩ := hC
        by_cases hLI : LinearIndependent ℝ (signMatrixRect (fun i : S => W i))
        · apply Or.inl
          refine ⟨S, hSM, ⟨?_, hLI⟩, ?_⟩
          · exact kernel_head_lowEntropy hK hτ W hnorm y S hS0 hlarge htail hker
          · exact kernel_head_relation hτ W y S hS0 hlarge hker
        · rcases hhead S hSM hLI with hu | hb
          · exact Or.inr (Or.inl ⟨S, hSM, hu⟩)
          · exact Or.inr (Or.inr hb)
      · exact Or.inl hnorm
  · exact Or.inl ⟨y, ⟨hy, hcomp⟩, (Pairless.signAction_transpose_eq_vecMul W y).symm.trans hker⟩

theorem second_rectangular_cover {p K δ : ℝ} (hK : 64 ≤ K) {m n : ℕ}
    (hn : 0 < n) (W : Fin m → Fin n → Bool) (hW : CircuitFreeRowDependence {4} W) :
    HasIncompressibleLeftKernel δ (scaleNu K 7) W ∨ HasScaleABLeftKernel 7 K δ W ∨
      ¬CenteredNormEvent p K (fun j i => W i j) ∨ IndependentHeads 7 W ∨
        UnequalHeads 7 W ∨ HasBalancedCircuit 6 W := by
  apply rectangular_kernel_cover hK W hW.1
  intro S hS hLI
  exact dependent_head_six hn S (by omega) W hW.2.1 (hW.2.2 4 (by simp)) hLI

theorem third_rectangular_cover {p K δ : ℝ} (hK : 64 ≤ K) {m n : ℕ}
    (hn : 0 < n) (W : Fin m → Fin n → Bool) (hW : CircuitFreeRowDependence {4, 6} W) :
    HasIncompressibleLeftKernel δ (scaleNu K 9) W ∨ HasScaleABLeftKernel 9 K δ W ∨
      ¬CenteredNormEvent p K (fun j i => W i j) ∨ IndependentHeads 9 W ∨
        UnequalHeads 9 W ∨ HasBalancedCircuit 8 W := by
  apply rectangular_kernel_cover hK W hW.1
  intro S hS hLI
  exact dependent_head_eight hn S (by omega) W hW.2.1
    (hW.2.2 4 (by simp)) (hW.2.2 6 (by simp)) hLI

end
end NearFair.RefinedCompressible
