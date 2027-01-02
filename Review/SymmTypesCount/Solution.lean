module

public import Review.SymmTypesProof.Final
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-! # Prescribed entry counts

Low rank at fixed edge density and prescribed entry counts, Theorem 4.1. The alphabet is
`l_1, ..., l_k`, `k ≥ 2`, distinct complex numbers. Only strict upper entries count toward the
multiplicities. The bounded-torsion Freiman-Ruzsa theorem at one prime is a hypothesis. It enters
through Lemma 2.1 only, that is, through the upper bound for the count. -/

noncomputable section
namespace FiniteMath.Verification.SymmTypesCount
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

/-- The least such level `λ`. That it is attained is part of the result below. -/
def level (m : Fin k → ℕ) (f : ℝ) : ℝ := sInf (levels m f)

/-- `x_i = min(m_i, λ)`. -/
def alloc (m : Fin k → ℕ) (f : ℝ) (i : Fin k) : ℝ := min (m i : ℝ) (level m f)

/-- `E = f H(x/f)`. -/
def bits (m : Fin k → ℕ) (f : ℝ) : ℝ := f * entropy (fun i => alloc m f i / f)

/-- The three models: symmetric with free diagonal, symmetric with zero diagonal, alternating. -/
inductive Model | free | hollow | alternating

/-- The transpose rule and the diagonal of the model. In the free model the diagonal ranges over the
alphabet. An alternating complex matrix has zero diagonal. -/
def Rule (l : Fin k → ℂ) : Model → {n : ℕ} → Matrix (Fin n) (Fin n) ℂ → Prop
  | .free, _, A => Aᵀ = A ∧ ∀ i, A i i ∈ Set.range l
  | .hollow, _, A => Aᵀ = A ∧ ∀ i, A i i = 0
  | .alternating, _, A => Aᵀ = -A

/-- A primitive linear relation on the alphabet: integers of sum one with `∑ z_i l_i = 0`. -/
def Primitive (l : Fin k → ℂ) : Prop :=
  ∃ z : Fin k → ℤ, ∑ i, z i = 1 ∧ ∑ i, (z i : ℂ) * l i = 0

/-- The hypotheses of the three models: none for the free diagonal, a primitive relation for the zero
diagonal, a zero letter for alternating matrices. -/
def Eligible (l : Fin k → ℂ) : Model → Prop
  | .free => True
  | .hollow => Primitive l
  | .alternating => ∃ i, l i = 0

/-- The matrices of the model whose strict upper entries are letters, the letter `l s` occurring exactly
`m s` times there. -/
def arrays (l : Fin k → ℂ) (T : Model) (n : ℕ) (m : Fin k → ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | Rule l T A ∧ (∀ i j, i < j → A i j ∈ Set.range l) ∧
    ∀ s, {e : Fin n × Fin n | e.1 < e.2 ∧ A e.1 e.2 = l s}.ncard = m s}

/-- `N`: the number of these matrices of rank `t` (`exactRank = true`) or of rank at most `t`. -/
def count (l : Fin k → ℂ) (T : Model) (n t : ℕ) (m : Fin k → ℕ) (exactRank : Bool) : ℕ :=
  {A ∈ arrays l T n m | if exactRank then A.rank = t else A.rank ≤ t}.ncard

/-- The probability of the rank condition for a uniformly random assignment of the prescribed counts,
with independent uniform diagonal in the free case: the uniform law on the finite set `arrays`. -/
def prob (l : Fin k → ℂ) (T : Model) (n t : ℕ) (m : Fin k → ℕ) (exactRank : Bool) : ℝ :=
  count l T n t m exactRank / ((arrays l T n m).ncard : ℝ)

/-- Theorem 4.1. Fix the alphabet, the model and `η > 0`. There are `n₀` and `K` such that for `n ≥ n₀`,
`ηn ≤ t ≤ n`, multiplicities `m_i ≥ ηM` of sum `M` and either rank relation, except exact odd alternating
rank, the least level `λ` exists, `N > 0`,
`E - K n^(19/10) ≤ log₂ N ≤ E + K n² ω_t`, and
`|-log₂ P(rank ⋄ t) - (M H(m/M) - E)| ≤ K n² ω_t`. -/
theorem prescribed_counts (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) (hk : 2 ≤ k) (l : Fin k → ℂ)
    (hl : Function.Injective l) (T : Model) (hT : Eligible l T) (η : ℝ) (η0 : 0 < η) :
    ∃ (n₀ : ℕ) (K : ℝ), ∀ (n t : ℕ) (m : Fin k → ℕ) (exactRank : Bool), n₀ ≤ n → η * n ≤ t → t ≤ n →
      ∑ s, m s = n.choose 2 → (∀ s, η * (n.choose 2 : ℕ) ≤ m s) →
      (T = .alternating → exactRank = true → Even t) →
      IsLeast (levels m (free n t)) (level m (free n t)) ∧
      0 < count l T n t m exactRank ∧
      bits m (free n t) - K*(n:ℝ)^((19:ℝ)/10) ≤ Real.logb 2 (count l T n t m exactRank) ∧
      Real.logb 2 (count l T n t m exactRank) ≤ bits m (free n t) + K*((n:ℝ)^2*omega t) ∧
      |-Real.logb 2 (prob l T n t m exactRank) -
        ((n.choose 2 : ℕ) * entropy (fun i => (m i : ℝ) / (n.choose 2 : ℕ)) - bits m (free n t))| ≤ K*((n:ℝ)^2*omega t) := by
  obtain ⟨T', hT'⟩ : ∃ T' : SymmTypes.Kind, (T = .free ∧ T' = .free) ∨ (T = .hollow ∧ T' = .hollow) ∨ (T = .alternating ∧ T' = .alternating) := by
    cases T
    · exact ⟨.free, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨.hollow, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨.alternating, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  have ar : ∀ (n : ℕ) (m : Fin k → ℕ), arrays l T n m = SymmTypes.arrays l T' n m := by
    intro n m
    ext A
    have im : ∀ x, x ∈ SymmTypes.alph l ↔ x ∈ Set.range l := fun x => by simp [SymmTypes.alph]
    rcases hT' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [arrays, SymmTypes.arrays, Set.mem_ofPred_eq, Rule, SymmTypes.Kind.sign, SymmTypes.Kind.diag, one_smul, im]; tauto
    · simp only [arrays, SymmTypes.arrays, Set.mem_ofPred_eq, Rule, SymmTypes.Kind.sign, SymmTypes.Kind.diag, one_smul]; tauto
    · have dz : Aᵀ = -A → ∀ i, A i i = 0 := fun h i => by
        have := congrFun (congrFun h i) i
        simp only [transpose_apply, Matrix.neg_apply] at this
        exact self_eq_neg.1 this
      simp only [arrays, SymmTypes.arrays, Set.mem_ofPred_eq, Rule, SymmTypes.Kind.sign, SymmTypes.Kind.diag, neg_smul, one_smul]; tauto
  obtain ⟨n₀, K, h⟩ := SymmTypes.prescribed hFR hk l hl T'
    (by rcases hT' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> intro h' <;> first | exact hT | cases h')
    (by rcases hT' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> intro h' <;> first | exact hT | cases h') η0
  refine ⟨n₀, K, fun n t m ex h1 h2 h3 h4 h5 h6 => ?_⟩
  have := h n t m ex h1 h2 h3 h4 h5 (by
    rcases hT' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> intro h' <;> first | exact h6 rfl | cases h')
  rw [← ar] at this
  exact this

end FiniteMath.Verification.SymmTypesCount
