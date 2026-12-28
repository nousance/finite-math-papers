module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Review.SymmPrimeProof.Close

@[expose] public section

/-! # Short relations at a larger prime

Paper 11, Lemma D.4 (Fejér bound) and Lemma D.6 (close dimensions force short relations).
Nothing is assumed. The threshold `M(p, K, η)` of radix lifting enters the second statement
through its defining property. -/

noncomputable section
namespace FiniteMath.Verification.SymmPrimeShort
open Finset Module
open scoped Classical

/-- The direction of the affine span of the image of `I` under `l`. -/
def direction (p : ℕ) {ι V : Type} [AddCommGroup V] [Module (ZMod p) V] (l : ι → V) (I : Finset ι) :
    Submodule (ZMod p) V :=
  Submodule.span (ZMod p) {v | ∃ x ∈ I, ∃ y ∈ I, v = l x - l y}

/-- A set `I` with a map `l` is `K`-spread: the part of `I` mapped into the affine subspace `a + H`
has relative size at most `2^(-c/K)`, where `c` is the codimension of `H ∩ D` in the direction `D`
of the affine span. -/
def SpreadOn (p : ℕ) {ι V : Type} [AddCommGroup V] [Module (ZMod p) V] (K : ℝ) (l : ι → V)
    (I : Finset ι) : Prop :=
  ∀ (H : Submodule (ZMod p) V) (a : V), ((I.filter fun x => l x - a ∈ H).card : ℝ) ≤
    (2:ℝ)^(-((finrank (ZMod p) (direction p l I) : ℝ) -
      finrank (ZMod p) (H ⊓ direction p l I : Submodule (ZMod p) V)) / K) * I.card

/-- Reduction modulo `p`. -/
def red (p t : ℕ) (y : Fin t → ℤ) : Fin t → ZMod p := fun i => (y i : ZMod p)

/-- The sums of `m` members of `Y`, repetitions allowed. -/
def sums {V : Type} [AddCommMonoid V] (m : ℕ) (Y : Finset V) : Finset V :=
  (Fintype.piFinset fun _ : Fin m => Y).image fun f => ∑ i, f i

/-- The span `C` of `H = D^⊥ ∩ {-B+1, …, B-1}^t`, integer words being reduced modulo `q`. -/
def shortSpan {q t : ℕ} (B : ℕ) (D : Submodule (ZMod q) (Fin t → ZMod q)) :
    Submodule (ZMod q) (Fin t → ZMod q) :=
  Submodule.span (ZMod q) {a | ∃ h : Fin t → ℤ, (∀ i, |h i| < B) ∧ (∀ x ∈ D, red q t h ⬝ᵥ x = 0) ∧
    a = red q t h}

/-- `M` is a threshold `M(p, K, η)` as in Lemma D.5 (radix lifting). -/
def RadixAt (p : ℕ) (K η : ℝ) (M : ℕ) : Prop :=
  ∀ (t : ℕ) (Y : Finset (Fin t → ℤ)), Y.Nonempty → (∀ y ∈ Y, ∀ i, y i = 0 ∨ y i = 1) →
    SpreadOn p K (red p t) Y → ∀ m : ℕ, M ≤ m →
    (m:ℝ)^((finrank (ZMod p) (direction p (red p t) Y) : ℝ) - η*t) ≤ (sums m Y).card

/-- Lemma D.4, with `u = t - d - dim C`. -/
theorem fejer (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) (t d u B m : ℕ) (hB : 1 ≤ B) (hm : 1 ≤ m)
    (hBm : 2*B*m < q) (D : Submodule (ZMod q) (Fin t → ZMod q)) (hD : finrank (ZMod q) D = d)
    (v : Fin t → ZMod q) (hu : u = t - d - finrank (ZMod q) (shortSpan B D)) :
    d + finrank (ZMod q) (shortSpan B D) ≤ t ∧
    ∀ Z : Finset (Fin t → ℤ), (∀ z ∈ Z, (∀ i, 0 ≤ z i ∧ z i ≤ m) ∧ red q t z - v ∈ D) →
      (Z.card : ℝ) ≤ (q:ℝ)^d * 4^t * (B:ℝ)^(-((d:ℝ) + u)) := by
  have h1 : finrank (ZMod q) D + finrank (ZMod q) (shortSpan B D) ≤ t :=
    (Nat.add_le_add_left (Submodule.finrank_mono (FiniteMath.SymmPrime.short_le B D)) _).trans
      (FiniteMath.SymmPrime.perp_dim D)
  rw [hD] at h1
  refine ⟨h1, fun Z hZ => ?_⟩
  have key := FiniteMath.SymmPrime.fejer hB hm hBm D v Z hZ
  rw [hD] at key
  have B0 : (0:ℝ) < B := by exact_mod_cast hB
  have e : (t:ℝ) = d + u + finrank (ZMod q) (shortSpan B D) := by
    have : t = d + u + finrank (ZMod q) (shortSpan B D) := by omega
    exact_mod_cast this
  have e2 : (B:ℝ)^(-((d:ℝ) + u)) = (B:ℝ)^finrank (ZMod q) (shortSpan B D) / (B:ℝ)^t := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast _ t, ← Real.rpow_sub B0]; congr 1; linarith
  rw [e2, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact key

/-- Lemma D.6, with `B = ⌊q^α⌋` and `m = ⌊q/(4B)⌋`. -/
theorem close_dimensions (α η K : ℝ) (α0 : 0 < α) (α1 : α < 1/10) (η0 : 0 < η) (η1 : η < 1/10)
    (hK : 1 ≤ K) (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p < q)
    (M : ℕ) (hM : RadixAt p K η M) (B m : ℕ) (hB : B = ⌊(q:ℝ)^α⌋₊) (hm : m = ⌊(q:ℝ)/(4*B)⌋₊)
    (hB2 : 2 ≤ B) (hm2 : 2 ≤ (q:ℝ)/(4*B)) (hlB : α/2 * Real.logb 2 q ≤ Real.logb 2 B)
    (hlq : 5/η ≤ Real.logb 2 q) (hmM : M ≤ m)
    (t : ℕ) (Y : Finset (Fin t → ℤ)) (hY : Y.Nonempty) (h01 : ∀ y ∈ Y, ∀ i, y i = 0 ∨ y i = 1)
    (hs : SpreadOn p K (red p t) Y)
    (hd : |(finrank (ZMod q) (direction q (red q t) Y) : ℝ) -
      finrank (ZMod p) (direction p (red p t) Y)| ≤ η*t) :
    (t:ℝ) - finrank (ZMod q) (direction q (red q t) Y) -
        finrank (ZMod q) (shortSpan B (direction q (red q t) Y)) ≤ 6*η/α*t := by
  subst hB
  subst hm
  exact (FiniteMath.SymmPrime.close α0 η0 hM hB2 hm2 hlB hlq hmM Y hY h01 hs hd).2

end FiniteMath.Verification.SymmPrimeShort
