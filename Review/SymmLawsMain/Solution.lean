module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Review.SymmLawsMainProof.Main

@[expose] public section

/-! # Graphs with a fixed number of edges and low rank

Low rank at fixed edge density and prescribed entry counts, Theorem 1.1. Rank is the rank of the
real adjacency matrix, `M = n choose 2`. The bounded-torsion Freiman-Ruzsa theorem at one prime is
a hypothesis, as in Theorem 1.1 of Paper 11. -/

noncomputable section
namespace FiniteMath.Verification.SymmLawsMain
open Finset
open scoped Classical Pointwise

/-- The bounded-torsion Freiman-Ruzsa theorem of Gowers, Green, Manners and Tao at the
prime `p`, with exponent `C`: a set of doubling `M` in a finite vector space over the field
of order `p` lies in at most `(2M)^C` translates of a subspace no larger than the set. -/
def FreimanRuzsa (p C : ℕ) : Prop :=
  ∀ (d : ℕ) (A : Finset (Fin d → ZMod p)) (M : ℝ), A.Nonempty →
    ((A + A).card : ℝ) ≤ M * A.card →
    ∃ (H : Submodule (ZMod p) (Fin d → ZMod p)) (T : Finset (Fin d → ZMod p)),
      (T.card : ℝ) ≤ (2*M)^C ∧ Nat.card H ≤ A.card ∧ ∀ a ∈ A, ∃ t ∈ T, a - t ∈ H

/-- `T_s = log₂ (s+2)`. -/
def bigT (s : ℝ) : ℝ := Real.logb 2 (s+2)

/-- `ω_s = sqrt (log₂ (2 T_s) / T_s)`. -/
def omega (s : ℝ) : ℝ := Real.sqrt (Real.logb 2 (2 * bigT s) / bigT s)

/-- The real adjacency matrix. -/
def adjacency {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if G.Adj i j then 1 else 0

/-- `N(n,m,= t)` when `exactRank` is true and `N(n,m,≤ t)` otherwise: the number of graphs on `n`
labelled vertices with `m` edges and this adjacency rank. -/
def count (n m t : ℕ) (exactRank : Bool) : ℕ :=
  {G : SimpleGraph (Fin n) | G.edgeSet.ncard = m ∧
    if exactRank then (adjacency G).rank = t else (adjacency G).rank ≤ t}.ncard

/-- `F(n,t) = max (t²/2, nt/2 - t²/8)`. -/
def lead (n t : ℝ) : ℝ := max (t^2/2) (n*t/2 - t^2/8)

/-- `f = min(M, F(n,t))` with `M = n choose 2`. -/
def free (n t : ℕ) : ℝ := min ((n.choose 2 : ℕ):ℝ) (lead n t)

/-- Binary entropy in bits, with `0 log₂ 0 = 0`. -/
def H2 (p : ℝ) : ℝ := -(p * Real.logb 2 p) - (1-p) * Real.logb 2 (1-p)

/-- `E = f H₂(min(1/2, m/f, (M-m)/f))`. -/
def bits (n m t : ℕ) : ℝ :=
  free n t * H2 (min (1/2) (min (m / free n t) ((((n.choose 2 : ℕ):ℝ) - m) / free n t)))

/-- The probability that `G(n,m)`, uniform on the labelled graphs with `n` vertices and `m` edges,
has adjacency rank `t`, or at most `t`. -/
def prob (n m t : ℕ) (exactRank : Bool) : ℝ :=
  count n m t exactRank / ({G : SimpleGraph (Fin n) | G.edgeSet.ncard = m}.ncard : ℝ)

/-- A fixed number of edges: uniformly over `η ≤ m/M ≤ 1-η`, `t₀(η) ≤ t ≤ n` and both rank
relations, `log₂ N(n,m,⋄t) = E + O_η(n t ω_t)` and
`-log₂ P(rank G(n,m) ⋄ t) = M H₂(m/M) - E + O_η(n t ω_t)`. In particular `N > 0`. -/
theorem fixed_edges (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf)
    (η : ℝ) (η0 : 0 < η) (η1 : η < 1/2) : ∃ (t₀ : ℕ) (K : ℝ), ∀ (n m t : ℕ) (exactRank : Bool),
      t₀ ≤ t → t ≤ n → η ≤ m / ((n.choose 2 : ℕ):ℝ) → m / ((n.choose 2 : ℕ):ℝ) ≤ 1-η →
      0 < count n m t exactRank ∧
      |Real.logb 2 (count n m t exactRank) - bits n m t| ≤ K*((n:ℝ)*t*omega t) ∧
      |-Real.logb 2 (prob n m t exactRank) -
        ((n.choose 2 : ℕ) * H2 (m / (n.choose 2 : ℕ)) - bits n m t)| ≤ K*((n:ℝ)*t*omega t) := by
  obtain ⟨t₀, K, H⟩ := FiniteMath.SymmLaws.main_count p Cf hFR η0 η1
  refine ⟨max t₀ 2, K, fun n m t e h1 h2 h3 h4 => ?_⟩
  have M0 : (0:ℝ) < (n.choose 2 : ℕ) := by
    exact_mod_cast Nat.choose_pos ((le_max_right t₀ 2).trans (h1.trans h2))
  exact H n m t e ((le_max_left _ _).trans h1) h2 ((le_div_iff₀ M0).1 h3) ((div_le_iff₀ M0).1 h4)

end FiniteMath.Verification.SymmLawsMain
