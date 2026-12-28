module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Review.SymmFirstProof.Tuples
public import Review.SymmFirstProof.Count

@[expose] public section

/-! # Labelled words and the counting theorem modulo a prime

Paper 11, Lemmas C.4 and C.5 and weaker forms of Theorem C.1 and Corollary C.2. Both bounds
assume the bounded-torsion Freiman-Ruzsa theorem at the prime `q`. The two lemmas take a
constant `C₀` for which the two-sets inequality (Proposition C.3) holds. -/

noncomputable section
namespace FiniteMath.Verification.SymmFirstCount
open Finset Matrix
open scoped Classical Pointwise

/-- The bounded-torsion Freiman-Ruzsa theorem of Gowers, Green, Manners and Tao at the
prime `p`, with exponent `C`: a set of doubling `M` in a finite vector space over the field
of order `p` lies in at most `(2M)^C` translates of a subspace no larger than the set. -/
def FreimanRuzsa (p C : ℕ) : Prop :=
  ∀ (d : ℕ) (A : Finset (Fin d → ZMod p)) (M : ℝ), A.Nonempty →
    ((A + A).card : ℝ) ≤ M * A.card →
    ∃ (H : Submodule (ZMod p) (Fin d → ZMod p)) (T : Finset (Fin d → ZMod p)),
      (T.card : ℝ) ≤ (2*M)^C ∧ Nat.card H ≤ A.card ∧ ∀ a ∈ A, ∃ t ∈ T, a - t ∈ H

/-- A binary word read modulo `q`. -/
def word (q : ℕ) {m : ℕ} (x : Fin m → Bool) : Fin m → ZMod q := fun i => if x i then 1 else 0

/-- `C₀` is a constant `C₀(q, η, γ)` as in the two-sets inequality, Proposition C.3. -/
def TwoSets (q : ℕ) (η γ C₀ : ℝ) : Prop :=
  1 ≤ C₀ ∧ ∀ (m : ℕ) (W : Matrix (Fin m) (Fin m) (ZMod q)), IsUnit W.det →
    ∀ X Y : Finset (Fin m → Bool), X.Nonempty → Y.Nonempty →
      η * (X.card * Y.card) < (((X ×ˢ Y).filter fun t =>
        word q t.2 ⬝ᵥ W.mulVec (word q t.1) = 0 ∨ word q t.2 ⬝ᵥ W.mulVec (word q t.1) = 1).card : ℝ) →
      (X.card : ℝ) * Y.card ≤ C₀ * (2:ℝ)^((1+γ)*m)

/-- The vector `(x,1)` for a word `x` of length `g`. The last coordinate has its own index. -/
def withOne (q : ℕ) {g : ℕ} (x : Fin g → Bool) : Fin g ⊕ Unit → ZMod q :=
  Sum.elim (fun i => if x i then 1 else 0) fun _ => 1

/-- The labelled point `ξ = (a,x)` fits `ζ = (b,x')`. -/
def Fits {q g p₀ : ℕ} [Fact q.Prime] {Lab : Type} (Pi : Matrix (Fin p₀) (Fin p₀) (ZMod q))
    (A : Lab → Matrix (Fin g ⊕ Unit) (Fin p₀) (ZMod q))
    (A' : Lab → Matrix (Fin p₀) (Fin g ⊕ Unit) (ZMod q)) (ξ ζ : Lab × (Fin g → Bool)) : Prop :=
  withOne q ξ.2 ⬝ᵥ (A ξ.1 * Pi⁻¹ * A' ζ.1) *ᵥ withOne q ζ.2 = 0 ∨
    withOne q ξ.2 ⬝ᵥ (A ξ.1 * Pi⁻¹ * A' ζ.1) *ᵥ withOne q ζ.2 = 1

/-- The pivot bordered by the two bases, with a zero corner. -/
def bordered {K : Type} [Field K] {s d : ℕ} (U : Matrix (Fin s) (Fin s) K)
    (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K) : Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) K :=
  Matrix.fromBlocks U Λ₂ Λ₁.transpose 0

/-- The 0/1 matrix over `K` given by a Boolean table. -/
def entries (K : Type) [Field K] {s : ℕ} (U : Fin s → Fin s → Bool) : Matrix (Fin s) (Fin s) K :=
  Matrix.of fun i j => if U i j then 1 else 0

/-- The columns of `Λ` are a basis of the lattice of integer points of `D`. -/
def LatticeBasis {s d : ℕ} (D : Submodule ℚ (Fin s → ℚ)) (Λ : Matrix (Fin s) (Fin d) ℤ) : Prop :=
  (∀ c : Fin d → ℤ, (fun i => ((Λ *ᵥ c) i : ℚ)) ∈ D) ∧
    ∀ z : Fin s → ℤ, (fun i => (z i : ℚ)) ∈ D → ∃! c : Fin d → ℤ, Λ *ᵥ c = z

/-- Lemma C.4, for a set of `R ≥ 1` labels. -/
theorem labelled_two_sets (q : ℕ) [Fact q.Prime] (η γ C₀ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1/2) (hq : 4/η < q) (hC : TwoSets q (η/2) γ C₀)
    (g p₀ : ℕ) (Pi : Matrix (Fin p₀) (Fin p₀) (ZMod q)) (hPi : IsUnit Pi.det)
    (Lab : Type) [Fintype Lab] [Nonempty Lab]
    (A : Lab → Matrix (Fin g ⊕ Unit) (Fin p₀) (ZMod q))
    (A' : Lab → Matrix (Fin p₀) (Fin g ⊕ Unit) (ZMod q))
    (hA : ∀ c, g ≤ (A c).rank) (hA' : ∀ c, g ≤ (A' c).rank)
    (X Y : Finset (Lab × (Fin g → Bool))) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hd : η * (X.card * Y.card) < (((X ×ˢ Y).filter fun t => Fits Pi A A' t.1 t.2).card : ℝ)) :
    (X.card : ℝ) * Y.card ≤
      2/η * (Fintype.card Lab : ℝ)^2 * (C₀ * (2:ℝ)^((1+γ)*(p₀+2))) := by
  exact FiniteMath.SymmFirst.labelled_two_sets hC hγ0.le hη0 Pi hPi A A'
    (fun c => by rw [Fintype.card_fin]; exact hA c) (fun c => by rw [Fintype.card_fin]; exact hA' c) X Y hd

/-- Lemma C.5. The labels are `0, …, R-1` in this order. -/
theorem labelled_tuples (q : ℕ) [Fact q.Prime] (η γ C₀ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1/2) (hq : 4/η < q) (hC : TwoSets q (η/2) γ C₀)
    (g p₀ R : ℕ) (hR : 1 ≤ R) (Pi : Matrix (Fin p₀) (Fin p₀) (ZMod q)) (hPi : IsUnit Pi.det)
    (A : Fin R → Matrix (Fin g ⊕ Unit) (Fin p₀) (ZMod q))
    (A' : Fin R → Matrix (Fin p₀) (Fin g ⊕ Unit) (ZMod q))
    (hA : ∀ c, g ≤ (A c).rank) (hA' : ∀ c, g ≤ (A' c).rank) :
    (((univ : Finset (Fin R → Fin g → Bool)).filter fun x =>
      ∀ j i, j < i → Fits Pi A A' (j, x j) (i, x i)).card : ℝ) ≤
      (2:ℝ)^((R:ℝ) * ((1+γ)*(p₀+2)/2 + 1/2 * Real.logb 2 (2*(R:ℝ)^2*C₀/η) + 1) +
        g * ((g + Real.logb 2 R)/Real.logb 2 (1/η) + 1)) := by
  have := FiniteMath.SymmFirst.tuples hC hγ0.le hη0 hη1 hR Pi hPi A A'
    (fun c => by rw [Fintype.card_fin]; exact hA c) (fun c => by rw [Fintype.card_fin]; exact hA' c)
  simp only [Fintype.card_fin] at this
  refine le_trans (Nat.cast_le.2 (card_le_card fun x hx => ?_)) this
  simp only [mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact hx

/-- Theorem C.1 without the strict saving, with error `ε s²`. -/
theorem counting (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (q : ℕ) [Fact q.Prime]
    (hq : (2:ℝ)^(2+4/ε) < q) (C : ℕ) (hFR : FreimanRuzsa q C) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ d : ℕ, 2*d ≤ s → ∀ (r : ℕ)
      (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) (ZMod q)), Λ₁.rank = d → Λ₂.rank = d →
      (((univ : Finset (Fin s → Fin s → Bool)).filter fun U =>
        (∀ i j, U i j = U j i) ∧ (bordered (entries (ZMod q) U) Λ₁ Λ₂).rank ≤ s + r).card : ℝ) ≤
        (2:ℝ)^((s:ℝ)^2/2 - d*s/4 + r*s/2 + ε*(s:ℝ)^2) := by
  exact FiniteMath.SymmFirst.bordered_mod ε hε0 hε1 q hq C hFR

/-- Corollary C.2 for any threshold `s₀` in the preceding weaker version of Theorem C.1. -/
theorem rational_form (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (q : ℕ) [Fact q.Prime]
    (hq : (2:ℝ)^(2+4/ε) < q) (C : ℕ) (hFR : FreimanRuzsa q C) (s₀ : ℕ)
    (hs₀ : ∀ s : ℕ, s₀ ≤ s → ∀ d : ℕ, 2*d ≤ s → ∀ (r : ℕ)
      (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) (ZMod q)), Λ₁.rank = d → Λ₂.rank = d →
      (((univ : Finset (Fin s → Fin s → Bool)).filter fun U =>
        (∀ i j, U i j = U j i) ∧ (bordered (entries (ZMod q) U) Λ₁ Λ₂).rank ≤ s + r).card : ℝ) ≤
        (2:ℝ)^((s:ℝ)^2/2 - d*s/4 + r*s/2 + ε*(s:ℝ)^2))
    (s : ℕ) (hs : s₀ ≤ s) (d : ℕ) (hd : 2*d ≤ s) (r : ℕ)
    (D₁ D₂ : Submodule ℚ (Fin s → ℚ)) (hD₁ : Module.finrank ℚ D₁ = d)
    (hD₂ : Module.finrank ℚ D₂ = d) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) ℤ)
    (h₁ : LatticeBasis D₁ Λ₁) (h₂ : LatticeBasis D₂ Λ₂) :
    (((univ : Finset (Fin s → Fin s → Bool)).filter fun U =>
      (∀ i j, U i j = U j i) ∧ IsUnit (entries ℚ U).det ∧
        ((Λ₁.map (Int.cast : ℤ → ℚ)).transpose * (entries ℚ U)⁻¹ *
          Λ₂.map (Int.cast : ℤ → ℚ)).rank ≤ r).card : ℝ) ≤
      (2:ℝ)^((s:ℝ)^2/2 - d*s/4 + r*s/2 + ε*(s:ℝ)^2) := by
  exact FiniteMath.SymmFirst.rational_form ε q s d r (hs₀ s hs d hd r) D₁ D₂ Λ₁ Λ₂ h₁ h₂

end FiniteMath.Verification.SymmFirstCount
