module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Review.CorankFastProof.Lemmas

@[expose] public section

/-! # Two lemmas for the faster rate of rank loss

A kernel vector of a square bit matrix over the integers modulo `2^J` is described by `k` free
parameters, the pivots. The first lemma treats a large contribution of the parameters of low order.
It yields a list of binary kernel vectors from a small collection. The second bounds the fraction
of graphs that pass both Fourier tests although a random row annihilates them too often. -/

noncomputable section
namespace FiniteMath.Verification.CorankFastLemmas
open Matrix

/-- The range of the lemmas. Here `Nat.clog 2 u` is `log₂ u` rounded up. -/
structure InRange (N k u : ℕ) : Prop where
  u_large : 16 ≤ u
  N_large : 2^64 * u^2 * Nat.clog 2 u ≤ N
  k_pos : 1 ≤ k
  k_small : (k : ℝ) ≤ N / (2^55 * u)

/-- The precision `J`. -/
def level (N k u : ℕ) : ℕ := ⌊(1 - 1 / (u : ℝ)) * N / k⌋₊

/-- The parameters. -/
abbrev Host (J k : ℕ) := Fin k → ZMod (2^J)

/-- The modulus of the Fourier coefficient of one fair bit. -/
def b {J : ℕ} (w : ZMod (2^J)) : ℝ :=
  ‖(1 + Complex.exp (2 * Real.pi * Complex.I * w.val / (2^J : ℕ))) / 2‖

section Lift
variable {N k J : ℕ}

/-- `V` parametrizes kernel vectors of `W` modulo `2^J`, and the parameters are the entries at the
pivots `e`. -/
def IsLift (W : Matrix (Fin N) (Fin N) ℤ) (e : Fin k ↪ Fin N)
    (V : Host J k →+ (Fin N → ZMod (2^J))) : Prop :=
  (∀ z i, V z (e i) = z i) ∧ ∀ z, W.map (Int.cast : ℤ → ZMod (2^J)) *ᵥ V z = 0

/-- The total contribution of the nonzero parameters killed by `2^16`. -/
def lowSum (V : Host J k →+ (Fin N → ZMod (2^J))) : ℝ :=
  ∑ᶠ z : {z : Host J k // z ≠ 0 ∧ (2^16 : ℕ) • z = 0}, ∏ i, b (V z.val i)

end Lift

/-- A large contribution of the low orders puts an independent list into the binary kernel, from a
collection chosen in advance. -/
theorem cheap {N k u : ℕ} (h : InRange N k u) :
    ∃ C : (d : ℕ) → Finset (Fin d → Fin N → ZMod 2),
      (∀ d, 1 ≤ d → d ≤ k → ((C d).card : ℝ) ≤ 2 ^ ((N : ℝ) * d / u)) ∧
      (∀ d, ∀ w ∈ C d, LinearIndependent (ZMod 2) w) ∧
      ∀ (W : Matrix (Fin N) (Fin N) ℤ) (e : Fin k ↪ Fin N)
        (V : Host (level N k u) k →+ (Fin N → ZMod (2 ^ level N k u))),
        (∀ i j, W i j = 0 ∨ W i j = 1) → IsLift W e V → 1 / (4 * (u : ℝ)) < lowSum V →
        ∃ d, 1 ≤ d ∧ d ≤ k ∧ ∃ w ∈ C d, ∀ j, W.map (Int.cast : ℤ → ZMod 2) *ᵥ w j = 0 := by
  exact CorankFast.Paper.cheap h.1 h.2 h.3 h.4

#print axioms cheap

section Graph
variable {J k l : ℕ} {P : AddSubgroup (Host J k)}

/-- A graph over `P` keeps the `k` pivots and has any `l` homomorphisms at the other positions. -/
abbrev Graph (P : AddSubgroup (Host J k)) (l : ℕ) := Fin l → (P →+ ZMod (2^J))

/-- The low orders are tested by their sum over all positions, the other orders separately on the
first `h` positions after the pivots. -/
def Quiet (u h : ℕ) (v : Graph P l) : Prop :=
  (∑ᶠ z : {z : P // z ≠ 0 ∧ (2^16 : ℕ) • z = 0},
    (∏ i, b (z.val.val i)) * ∏ i, b (v i z.val)) ≤ 1 / (4 * (u : ℝ)) ∧
  ∀ z : P, (2^16 : ℕ) • z ≠ 0 → ∏ i with i.val < h, b (v i z) ≤ 1 / 2 ^ (4096 * u * (k + u))

/-- The probability that a row of fair bits is orthogonal to the whole graph. -/
def annihilation (v : Graph P l) : ℝ :=
  ({x : (Fin k → Bool) × (Fin l → Bool) | ∀ z : P,
    (∑ i, if x.1 i then z.val i else 0) + (∑ i, if x.2 i then v i z else 0) = 0}.ncard : ℝ) /
      2 ^ (k + l)

end Graph

/-- Among the `g^(N-k)` graphs over `P`, where `g = |P|`, at most a fraction `2^(-5(k+u)D)` are
quiet with annihilation probability above `(1 + 1/(2u)) / g`. Here `D = N - log₂ g`. -/
theorem overlap {N k u : ℕ} (h : InRange N k u) (P : AddSubgroup (Host (level N k u) k)) :
    ({v : Graph P (N - k) | Quiet u (N - k - N / (8 * u)) v ∧
        1 + 1 / (2 * (u : ℝ)) < Nat.card P * annihilation v}.ncard : ℝ) /
        (Nat.card P : ℝ) ^ (N - k) ≤
      2 ^ (-(5 * ((k : ℝ) + u) * (N - Real.logb 2 (Nat.card P)))) := by
  exact CorankFast.Paper.overlap h.1 h.2 h.3 h.4 P

#print axioms overlap

end FiniteMath.Verification.CorankFastLemmas
