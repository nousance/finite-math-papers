module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Review.SymmLawsWeightsProof.Upper

@[expose] public section

/-! # Optimal weights for prescribed multiplicities

Low rank at fixed edge density and prescribed entry counts, Lemma 2.1. The bounded-torsion
Freiman-Ruzsa theorem at one prime is a hypothesis of the upper bound, as in Proposition 9.1 of
Paper 11. The statement on the maximum needs no hypothesis. -/

noncomputable section
namespace FiniteMath.Verification.SymmLawsWeights
open Matrix Finset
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

/-- `F(n,t) = max (t²/2, nt/2 - t²/8)`. -/
def lead (n t : ℝ) : ℝ := max (t^2/2) (n*t/2 - t^2/8)

/-- `f = min(M, F(n,t))` with `M = n choose 2`. -/
def free (n t : ℕ) : ℝ := min ((n.choose 2 : ℕ):ℝ) (lead n t)

variable {k : ℕ}

/-- Entropy in bits, with `0 log₂ 0 = 0`. -/
def entropy (x : Fin k → ℝ) : ℝ := -∑ i, x i * Real.logb 2 (x i)

/-- The levels `λ ≥ 0` with `∑ min(m_i, λ) = f`. -/
def levels (m : Fin k → ℕ) (f : ℝ) : Set ℝ := {lam | 0 ≤ lam ∧ ∑ i, min (m i : ℝ) lam = f}

/-- The least such level `λ`. That it is attained is part of the results below. -/
def level (m : Fin k → ℕ) (f : ℝ) : ℝ := sInf (levels m f)

/-- `x_i = min(m_i, λ)`. -/
def alloc (m : Fin k → ℕ) (f : ℝ) (i : Fin k) : ℝ := min (m i : ℝ) (level m f)

/-- `E = f H(x/f)`. -/
def bits (m : Fin k → ℕ) (f : ℝ) : ℝ := f * entropy (fun i => alloc m f i / f)

/-- The complex matrices with `Aᵀ = εA`, strict upper entries in the alphabet `l` with multiplicities
`m`, diagonal entries in `D` and rank at most `t`. For `ε = -1` the diagonal is zero. -/
def matrices (l : Fin k → ℂ) (D : Finset ℂ) (ε : ℂ) (n t : ℕ) (m : Fin k → ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | Aᵀ = ε • A ∧ (∀ i j, i < j → A i j ∈ Set.range l) ∧ (∀ i, A i i ∈ D) ∧
    (∀ s, {e : Fin n × Fin n | e.1 < e.2 ∧ A e.1 e.2 = l s}.ncard = m s) ∧ A.rank ≤ t}

/-- Lemma 2.1, upper bound. Fix an alphabet of `k ≥ 2` letters, a finite pool `D` for the diagonal and
`η > 0`. For `2 ≤ t ≤ n`, both transpose signs, and multiplicities `m_i ≥ ηM` of sum `M`, the least level
`λ` exists and there are at most `2^(E + K n t ω_t)` matrices of rank at most `t`. -/
theorem optimal_weights (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) (l : Fin k → ℂ)
    (hl : Function.Injective l) (hk : 2 ≤ k) (D : Finset ℂ) (η : ℝ) (η0 : 0 < η) :
    ∃ K : ℝ, ∀ (n t : ℕ) (m : Fin k → ℕ) (ε : ℂ), ε = 1 ∨ ε = -1 → 2 ≤ t → t ≤ n →
      ∑ s, m s = n.choose 2 → (∀ s, η * (n.choose 2 : ℕ) ≤ m s) →
      IsLeast (levels m (free n t)) (level m (free n t)) ∧
      ((matrices l D ε n t m).ncard : ℝ) ≤ 2^(bits m (free n t) + K*((n:ℝ)*t*omega t)):= by
  obtain ⟨K, hK⟩ := SymmLaws.optimal_upper hFR l hl hk D η0
  refine ⟨K, fun n t m ε hε ht htn hs hm => ⟨?_, hK n t m ε hε ht htn hs hm⟩⟩
  refine SymmLaws.cut_least (fun i => Nat.cast_nonneg _) ?_ ?_
  · exact le_min (Nat.cast_nonneg _) (le_trans (by positivity) (le_max_left _ _))
  · have : ∑ s, (m s : ℝ) = (n.choose 2 : ℕ) := by exact_mod_cast hs
    rw [this]; exact min_le_left _ _

/-- Lemma 2.1, last sentence: among the real `y` with `∑ y_i = f` and `0 ≤ y_i ≤ m_i`, the maximum of
`f H(y/f)` is `E`. This holds for all positive multiplicities and `0 < f ≤ ∑ m_i`. -/
theorem maximum (m : Fin k → ℕ) (hm : ∀ i, 0 < m i) (f : ℝ) (f0 : 0 < f) (hf : f ≤ ∑ i, (m i : ℝ)) :
    IsLeast (levels m f) (level m f) ∧
    IsGreatest {E : ℝ | ∃ y : Fin k → ℝ, ∑ i, y i = f ∧ (∀ i, 0 ≤ y i ∧ y i ≤ m i) ∧ E = f * entropy (fun i => y i / f)}
      (bits m f):= by
  have m0 : ∀ i, 0 < (m i : ℝ) := fun i => by exact_mod_cast hm i
  have c := SymmLaws.cut_least (fun i => (m0 i).le) f0.le hf
  refine ⟨c, ⟨alloc m f, c.1.2, fun i => ⟨le_min (m0 i).le c.1.1, min_le_left _ _⟩, rfl⟩, ?_⟩
  rintro _ ⟨y, h1, h2, rfl⟩
  exact SymmLaws.alloc_max m0 f0 hf y (fun i => (h2 i).1) (fun i => (h2 i).2) h1

end FiniteMath.Verification.SymmLawsWeights
