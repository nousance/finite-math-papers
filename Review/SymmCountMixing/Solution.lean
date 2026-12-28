module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Review.SymmCountMixingProof.PrimePower

@[expose] public section

/-! # Mixing in finite abelian groups of prime-power exponent

Paper 11, Lemma 6.1. The number of summands is the same for every group
of exponent dividing `p^k`. The bounded-torsion Freiman-Ruzsa theorem at
the prime `p` is a hypothesis. -/

noncomputable section
namespace FiniteMath.Verification.SymmCountMixing
open Finset Module
open scoped Classical Pointwise

/-- The bounded-torsion Freiman-Ruzsa theorem of Gowers, Green, Manners and Tao at the
prime `p`, with exponent `C`: a set of doubling `M` in a finite vector space over the field
of order `p` lies in at most `(2M)^C` translates of a subspace no larger than the set. -/
def FreimanRuzsa (p C : ℕ) : Prop :=
  ∀ (d : ℕ) (A : Finset (Fin d → ZMod p)) (M : ℝ), A.Nonempty →
    ((A + A).card : ℝ) ≤ M * A.card →
    ∃ (H : Submodule (ZMod p) (Fin d → ZMod p)) (T : Finset (Fin d → ZMod p)),
      (T.card : ℝ) ≤ (2*M)^C ∧ Nat.card H ≤ A.card ∧ ∀ a ∈ A, ∃ t ∈ T, a - t ∈ H

/-- A probability law. -/
structure IsLaw {G : Type} [Fintype G] (μ : G → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  total : ∑ x, μ x = 1

/-- The law of an independent sum. -/
def conv {G : Type} [AddCommGroup G] [Fintype G] (f g : G → ℝ) (z : G) : ℝ :=
  ∑ x, f x * g (z - x)

/-- The probability that two independent draws agree. -/
def collide {G : Type} [Fintype G] (f : G → ℝ) : ℝ := ∑ x, f x ^ 2

/-- The law of a sum of `m` independent copies. -/
def sumLaw {G : Type} [AddCommGroup G] [Fintype G] (μ : G → ℝ) : ℕ → G → ℝ
  | 0 => fun x => if x = 0 then 1 else 0
  | m+1 => conv μ (sumLaw μ m)

/-- The binary collision entropy `H₂`. -/
def entropy {G : Type} [Fintype G] (μ : G → ℝ) : ℝ := -Real.logb 2 (collide μ)

/-- The law modulo `p G` is `K`-spread and has affine span `G / p G`: a coset of a subgroup
`H` containing `p G`, of index `p^c`, has mass at most `2^(-c/K)`. -/
def SpreadMod {G : Type} [AddCommGroup G] [Fintype G] (p : ℕ) (K : ℝ) (μ : G → ℝ) : Prop :=
  ∀ (H : AddSubgroup G), (∀ x, p • x ∈ H) → ∀ x : G,
    ∑ y ∈ univ.filter (fun y => y - x ∈ H), μ y ≤ (2:ℝ)^(-(Real.logb p H.index) / K)

theorem IsLaw.toProof {G : Type} [Fintype G] {μ : G → ℝ} (h : IsLaw μ) :
    FiniteMath.SymmCount.IsLaw μ := ⟨h.nonneg, h.total⟩

theorem sumLaw_eq {G : Type} [AddCommGroup G] [Fintype G] (μ : G → ℝ) (m : ℕ) :
    sumLaw μ m = FiniteMath.SymmCount.sumLaw μ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change conv μ (sumLaw μ m) = _
    rw [ih]; rfl

/-- Prime-power collision mixing. For fixed `p` and `θ` one number `2^n` of summands, at most
`(2K)^c p^(ck)`, works for every group of exponent dividing `p^k`. -/
theorem mixing (p : ℕ) [Fact p.Prime] (C : ℕ) (hFR : FreimanRuzsa p C)
    (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ c : ℕ, ∀ K : ℝ, 1 ≤ K → ∀ k : ℕ, ∃ n : ℕ, (2:ℝ)^n ≤ (2*K)^c * (p:ℝ)^(c*k) ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G] (μ : G → ℝ), (∀ x : G, p^k • x = 0) →
        IsLaw μ → SpreadMod p K μ →
        (1-θ) * Real.logb 2 (Fintype.card G) - k * (2*K)^c ≤ entropy (sumLaw μ (2^n)) := by
  obtain ⟨c, hc⟩ := FiniteMath.SymmCount.mixing p C hFR θ h0 h1
  refine ⟨c, fun K hK k => ?_⟩
  obtain ⟨n, hn, h⟩ := hc K hK k
  refine ⟨n, hn, fun G _ _ μ hk hμ hs => ?_⟩
  rw [sumLaw_eq]
  exact h G μ hk hμ.toProof hs

end FiniteMath.Verification.SymmCountMixing
