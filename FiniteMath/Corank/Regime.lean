module

public import FiniteMath.Corank.Grid

@[expose] public section

/-!
# Finite parameters for the small-corank argument

All dependence on limiting choices is isolated here. The threshold for a
single concentration crossing is 1 + δ/2, leaving slack in the exponent.
-/

noncomputable section

structure Regime (n k : ℕ) (δ τ : ℝ) where
  q : ℕ
  d : ℕ
  m : ℕ
  J : ℕ
  L : ℕ
  T : ℕ
  hn : 1 ≤ n
  hk : 1 ≤ k
  hkn : k ≤ n
  hδ : 0 < δ
  hδ' : δ < 1/8
  hτ : 0 < τ
  hτ' : τ < 1/2
  hL : 1 ≤ L
  hJ : L ≤ J
  hT : 0 < T
  hpow : (2:ℝ)^L * Grid.q L ^ T ≤ 1
  hpow' : Grid.q L ^ T ≤ 1/2
  hε : 1 / (2:ℝ)^d ≤ δ/4
  hq : n ≤ q * m
  hcut : 4 * m + J * k ≤ n
  hsmall : (66 * q + 1) * k + d + 1 ≤ m / 2
  hsize : k + 2 * m ≤ n
  hpivot : (k : ℝ) ≤ τ / 2 * n
  hmany : ((L * k : ℕ) : ℝ) + 1 ≤ τ / 8 * m
  hlow : ((2 * (66 * q + 1 + d) * k * T : ℕ) : ℝ) ≤ τ / 8 * m
  hgrid : 10 * n + 4 * (2 * (66 * q + 1 + d) * k) * T ≤ (L - 1) * m

namespace Regime
variable {n k : ℕ} {δ τ : ℝ}

def a (p : Regime n k δ τ) := n - k - 2 * p.m

def r (p : Regime n k δ τ) := 2 * (66 * p.q + 1 + p.d) * k

def fixed (p : Regime n k δ τ) : ℝ :=
    2 * (k + 1 : ℝ) * (p.J + 1 : ℝ)^k * (1 + δ/2)^n / 2^(p.J*k*k)

def bound (p : Regime n k δ τ) : ℝ := 2 * (n:ℝ)^k * p.fixed

end Regime
