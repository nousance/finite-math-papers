module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

/-! # Spread sets, biased pairings and sumsets modulo a prime

Paper 11, Lemma 5.1 (peeling), Lemma 5.4 (a biased pairing has low rank), Lemma 5.5 (sumsets
modulo `p`) and Lemma D.5 (radix lifting). The last three assume the bounded-torsion
Freiman-Ruzsa theorem at the prime `p`. -/

noncomputable section
namespace FiniteMath.Verification.SymmPrimeSpread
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

/-- The direction of the affine span of the image of `I` under `l`. -/
def direction (p : ℕ) {ι V : Type} [AddCommGroup V] [Module (ZMod p) V] (l : ι → V) (I : Finset ι) :
    Submodule (ZMod p) V :=
  Submodule.span (ZMod p) {v | ∃ x ∈ I, ∃ y ∈ I, v = l x - l y}

/-- A set `I` with a map `l` is `K`-spread: the part of `I` mapped into the affine subspace `a + H`
has relative size at most `2^(-c/K)`, where `c` is the codimension of `H ∩ D` in the direction `D`
of the affine span. If `a + H` meets the affine span, this is the codimension of the intersection,
and otherwise that part is empty. For `c = 0` nothing is asked. -/
def SpreadOn (p : ℕ) {ι V : Type} [AddCommGroup V] [Module (ZMod p) V] (K : ℝ) (l : ι → V)
    (I : Finset ι) : Prop :=
  ∀ (H : Submodule (ZMod p) V) (a : V), ((I.filter fun x => l x - a ∈ H).card : ℝ) ≤
    (2:ℝ)^(-((finrank (ZMod p) (direction p l I) : ℝ) -
      finrank (ZMod p) (H ⊓ direction p l I : Submodule (ZMod p) V)) / K) * I.card

/-- A probability law. -/
structure IsLaw {G : Type} [Fintype G] (μ : G → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  total : ∑ x, μ x = 1

/-- The direction of the affine span of a law. -/
def lawDirection (p : ℕ) {V : Type} [AddCommGroup V] [Module (ZMod p) V] (μ : V → ℝ) :
    Submodule (ZMod p) V :=
  Submodule.span (ZMod p) {v | ∃ x y, μ x ≠ 0 ∧ μ y ≠ 0 ∧ v = x - y}

/-- A `K`-spread law, with the same convention as for sets. -/
def SpreadLaw (p : ℕ) {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Fintype V] (K : ℝ)
    (μ : V → ℝ) : Prop :=
  ∀ (H : Submodule (ZMod p) V) (a : V), ∑ x ∈ univ.filter (fun x => x - a ∈ H), μ x ≤
    (2:ℝ)^(-((finrank (ZMod p) (lawDirection p μ) : ℝ) -
      finrank (ZMod p) (H ⊓ lawDirection p μ : Submodule (ZMod p) V)) / K)

/-- The law of an independent sum. -/
def conv {G : Type} [AddCommGroup G] [Fintype G] (f g : G → ℝ) (z : G) : ℝ :=
  ∑ x, f x * g (z - x)

/-- The probability that two independent draws agree; its binary logarithm is `-H₂`. -/
def collide {G : Type} [Fintype G] (f : G → ℝ) : ℝ := ∑ x, f x ^ 2

/-- The law of a sum of `m` independent copies. -/
def sumLaw {G : Type} [AddCommGroup G] [Fintype G] (μ : G → ℝ) : ℕ → G → ℝ
  | 0 => fun x => if x = 0 then 1 else 0
  | m+1 => conv μ (sumLaw μ m)

/-- `m` summands are as in Proposition 5.3 (collision growth) at `θ = 1/4`:
`H₂(mX) ≥ (3/4) d log₂ p - 8m` for every `K`-spread law whose affine span is the whole space. -/
def Growth (p : ℕ) [Fact p.Prime] (K : ℝ) (m : ℕ) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module (ZMod p) W] [Fintype W] (μ : W → ℝ), IsLaw μ →
    (∀ (H : Submodule (ZMod p) W) (x : W), ∑ y ∈ univ.filter (fun y => y - x ∈ H), μ y ≤
      (2:ℝ)^(-(finrank (ZMod p) (W ⧸ H) : ℝ) / K)) →
    collide (sumLaw μ m) ≤ (2:ℝ)^(8*(m:ℝ) - (1-1/4) * (finrank (ZMod p) W * Real.logb 2 p))

/-- `e_p(z) = exp(2πi z / p)`. -/
def e (p : ℕ) (z : ZMod p) : ℂ := Complex.exp (2 * Real.pi * Complex.I * z.val / p)

/-- Reduction modulo `p`. -/
def red (p t : ℕ) (y : Fin t → ℤ) : Fin t → ZMod p := fun i => (y i : ZMod p)

/-- The sums of `m` members of `Y`, repetitions allowed. -/
def sums {V : Type} [AddCommMonoid V] (m : ℕ) (Y : Finset V) : Finset V :=
  (Fintype.piFinset fun _ : Fin m => Y).image fun f => ∑ i, f i

/-- Lemma 5.1 for vector spaces. The primes are the members of the finite set `P`. -/
theorem peeling {ι : Type} (I : Finset ι) (hI : I.Nonempty) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (r : ℕ → ℕ) (l : (p : ℕ) → ι → Fin (r p) → ZMod p) (K : ℝ) (hK : 1 ≤ K) :
    ∃ J ⊆ I, J.Nonempty ∧ (∀ p ∈ P, SpreadOn p K (l p) J) ∧
      Real.logb 2 ((I.card : ℝ)/J.card) ≤
        ∑ p ∈ P, ((finrank (ZMod p) (direction p (l p) I) : ℝ) -
          finrank (ZMod p) (direction p (l p) J)) / K ∧
      ∑ p ∈ P, ((finrank (ZMod p) (direction p (l p) I) : ℝ) -
          finrank (ZMod p) (direction p (l p) J)) / K ≤ ∑ p ∈ P, (r p : ℝ) / K := by
  sorry

/-- Lemma 5.4. One power of two `m ≤ (8K)^c` serves in Proposition 5.3 at `θ = 1/4` and here. -/
theorem biased_pairing (p : ℕ) [Fact p.Prime] (C : ℕ) (hFR : FreimanRuzsa p C) :
    ∃ c : ℕ, ∀ K : ℝ, 1 ≤ K → ∃ j : ℕ, (2:ℝ)^j ≤ (8*K)^c ∧ Growth p K (2^j) ∧
      ∀ (γ : ℝ), 0 < γ → γ ≤ 1 → ∀ (E₁ E₂ : Type) [AddCommGroup E₁] [Module (ZMod p) E₁] [Fintype E₁]
        [AddCommGroup E₂] [Module (ZMod p) E₂] [Fintype E₂] (μ : E₁ → ℝ) (ν : E₂ → ℝ),
        IsLaw μ → IsLaw ν → SpreadLaw p K μ → SpreadLaw p K ν →
        ∀ b : E₁ →ₗ[ZMod p] E₂ →ₗ[ZMod p] ZMod p,
        γ ≤ ‖∑ u, ∑ v, (μ u : ℂ) * ν v * e p (b u v)‖ →
        ∃ ρ : ℕ, ρ = finrank (ZMod p) (LinearMap.range
            (b.domRestrict₁₂ (lawDirection p μ) (lawDirection p ν))) ∧
          (ρ : ℝ) ≤ 4 * (8*(2:ℝ)^j + ((2:ℝ)^j)^2 * Real.logb 2 (1/γ)) / Real.logb 2 p ∧
          Matrix.rank (Matrix.of fun (u : {u // μ u ≠ 0}) (v : {v // ν v ≠ 0}) => b u.1 v.1 :
            Matrix {u // μ u ≠ 0} {v // ν v ≠ 0} (ZMod p)) ≤ ρ + 2 := by
  sorry

/-- Lemma 5.5 for integer labels, with an unspecified threshold `m₀`. -/
theorem residue_sums (p : ℕ) [Fact p.Prime] (C : ℕ) (hFR : FreimanRuzsa p C) (K θ : ℝ) (hK : 1 ≤ K)
    (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ m₀ : ℕ, ∀ (t : ℕ) (Y : Finset (Fin t → ℤ)), Y.Nonempty → SpreadOn p K (red p t) Y →
      ∀ m : ℕ, m₀ ≤ m → (p:ℝ)^((1-θ) * (finrank (ZMod p) (direction p (red p t) Y) : ℝ)) ≤
        ((sums m Y).image (red p t)).card := by
  sorry

/-- Lemma D.5, for subsets of the cube. -/
theorem radix_lifting (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (C : ℕ) (hFR : FreimanRuzsa p C) (K η : ℝ)
    (hK : 1 ≤ K) (h0 : 0 < η) :
    ∃ M : ℕ, ∀ (t : ℕ) (Y : Finset (Fin t → ℤ)), Y.Nonempty → (∀ y ∈ Y, ∀ i, y i = 0 ∨ y i = 1) →
      SpreadOn p K (red p t) Y → ∀ m : ℕ, M ≤ m →
      (m:ℝ)^((finrank (ZMod p) (direction p (red p t) Y) : ℝ) - η*t) ≤ (sums m Y).card := by
  sorry

end FiniteMath.Verification.SymmPrimeSpread
