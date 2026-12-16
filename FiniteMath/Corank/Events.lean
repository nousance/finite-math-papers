module

public import FiniteMath.Corank.Regime
public import FiniteMath.Corank.GraphLaw
public import FiniteMath.Corank.GridCount

@[expose] public section

/-!
# Events for a prescribed ordering of the pivot and nonpivot coordinates

The low-order Fourier test is needed on a single lift. The heavy case
allows any projected subgroup. In the light case b counts the cyclic
factors of that subgroup which fall short of the full ambient length.
-/
noncomputable section
namespace Regime
open GraphLaw Matrix
open scoped DyadicDual
variable {n k : ℕ} {δ τ : ℝ} (p : Regime n k δ τ)

abbrev Layout := Order n k p.a p.m
abbrev Host := Ambient p.J k
abbrev Lifted := p.Host →+ (Fin n → ZMod (2 ^ p.J))

def middle (E : p.Layout) (V : p.Lifted) (z : p.Host) (i : Fin p.m) :=
    V z (E.symm (.inr (.inr (.inl i))))

def eligible (E : p.Layout) (W : SignRank.Square n) : Prop :=
    ∃ V : p.Lifted, (∀ z i, V z (E.symm (.inl i)) = z i) ∧
      (∀ z, bitsMod (2 ^ p.J) W *ᵥ V z = 0) ∧
      ∀ z : p.Host, z ≠ 0 → (2 ^ p.L : ℕ) • z = 0 →
        ∏ i, Grid.b (p.middle E V z i) ≤ 1 / 2 ^ p.r

def heavy (E : p.Layout) (W : SignRank.Square n) : Prop :=
    ∃ (P : AddSubgroup p.Host) (v : Graph P p.a p.m),
      quiet v (1 / 2 ^ p.r) ∧ 1 + δ/2 < Nat.card P * π (output E P v) ∧
      annihilates (output E P v) W

def light (E : p.Layout) (W : SignRank.Square n) : Prop :=
    ∃ b : ℕ, b ≤ k ∧ ∃ (P : AddSubgroup p.Host), DyadicSubgroups.HasDeficiency b P ∧
    ∃ v : Graph P p.a p.m,
      (∃ z : Fin b → P, Witness.Prescribes (ZMod (2 ^ p.L)) z ∧
        GridCount.compatible Grid.u z p.r v.2.1) ∧
      Nat.card P * π (output E P v) ≤ 1 + δ/2 ∧ annihilates (output E P v) W

def cost : ℝ := (k + 1 : ℝ) * (p.J + 1 : ℝ)^k * (1 + δ/2)^n / 2^(p.J*k*k)
end Regime
