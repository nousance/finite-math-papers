module

public import Review.DiagonalFourthProof.Fourth
public import Review.DiagonalSingularProof.Singular
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # Concentration of the singular values and of the fourth moment

Companion to Paper 8 (Forbidding loops in a dense regular digraph), Lemma 2.3 with the displays (9) and (10). A regular table
is a binary m x n matrix with d = δn ones in every row and e = δm ones in every column, chosen uniformly. The second display
uses the Hanson-Wright inequality, a cited theorem, as an explicit hypothesis. -/

noncomputable section
namespace FiniteMath.Verification.DiagonalFourth
open Finset
open scoped Classical Matrix.Norms.L2Operator

/-- All row sums are d and all column sums are e. -/
def Regular {m n : ℕ} (d e : ℕ) (H : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | H i j = true} = d) ∧ ∀ j, #{i | H i j = true} = e

/-- The density δ. -/
def density (n d : ℕ) : ℝ := (d : ℝ) / n

/-- W = H - δJ. -/
def W {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => (if H i j then 1 else 0) - density n d

/-- The probability of E for a uniform regular table. -/
def pr (m n d e : ℕ) (E : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  (#{H : Fin m → Fin n → Bool | Regular d e H ∧ E H} : ℝ) / #{H : Fin m → Fin n → Bool | Regular d e H}

/-- The conditional expectation of X given E. -/
def mean (m n d e : ℕ) (E : (Fin m → Fin n → Bool) → Prop) (X : (Fin m → Fin n → Bool) → ℝ) : ℝ :=
  (∑ H : Fin m → Fin n → Bool with Regular d e H ∧ E H, X H) / #{H : Fin m → Fin n → Bool | Regular d e H ∧ E H}

/-- The squares of the singular values σ_1, ..., σ_m of W: the eigenvalues of W W^t in decreasing order, with
multiplicity. The index i of Fin m starts at 0. -/
def singularSq {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : ℝ :=
  (Matrix.isHermitian_mul_conjTranspose_self W).eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i)

/-- Y = tr (W W^t)^2. -/
def Y {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : ℝ := ((W d H * (W d H).transpose) ^ 2).trace

/-- Y_0, with s = δ(1 - δ) and s_0 = 1 - 2s. -/
def Y₀ (m n d : ℕ) : ℝ :=
  let s := density n d * (1 - density n d)
  let s₀ := 1 - 2 * s
  ((m : ℝ) ^ 2 * n ^ 2 * s ^ 2 + m ^ 2 * n * s * (m * s - s₀)) / (m - 1)

/-- The sign of a bit. -/
def sign (b : Bool) : ℝ := if b = true then 1 else -1

/-- The Hanson-Wright inequality for independent fair signs ε (Rudelson and Vershynin 2013, Theorem 1.1): with an absolute
constant c > 0, |ε^t B ε - tr B| > t has probability at most 2 exp(-c min(t^2 / |B|_F^2, t / |B|_op)). -/
def HansonWrightStatement : Prop := ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (B : Matrix (Fin N) (Fin N) ℝ) (t : ℝ), 0 ≤ t →
  (#{ε : Fin N → Bool | t < |∑ i, ∑ j, sign (ε i) * B i j * sign (ε j) - ∑ i, B i i|} : ℝ) / 2 ^ N ≤
    2 * Real.exp (-c * min (t ^ 2 / ∑ i, ∑ j, B i j ^ 2) (t / ‖B‖))

/-- (9): with an absolute constant C, for u ≥ 1, except with probability at most C e^(-u), all i in 1, ..., m satisfy
σ_i(W)^2 ≤ C (n + u / i). -/
theorem singular_values : ∃ C : ℝ, 0 < C ∧ ∀ (m n d e : ℕ), m ≤ n → ∀ u : ℝ, 1 ≤ u →
    pr m n d e (fun H => ¬ ∀ i : Fin m, singularSq (W d H) i ≤ C * (n + u / (i + 1))) ≤ C * Real.exp (-u) := by
  refine ⟨768, by norm_num, fun m n d e hmn u hu => ?_⟩
  have h := _root_.DiagonalSingular.singular (d := d) (e := e) hmn (show 0 ≤ u by linarith)
  have E := Real.exp_pos (-u)
  unfold pr
  beta_reduce
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (by positivity) ?_
  refine (le_of_eq (congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (?_ : _ =
    (_root_.DiagonalMoment.tables m n d e).filter
        (fun H => ∃ i : Fin m, 768 * (n + u / (i + 1)) < _root_.DiagonalSingular.sq (Matrix.of (_root_.DiagonalIdentities.w (d / n) H)) i))))).trans
    (h.trans ?_)
  · ext H
    simp only [mem_filter, mem_univ, true_and, not_forall, not_le, _root_.DiagonalMoment.tables]
    rfl
  change (#(_root_.DiagonalMoment.tables m n d e) : ℝ) * _ ≤ _ * (#(_root_.DiagonalMoment.tables m n d e) : ℝ)
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith

/-- (10): with an absolute constant C, every event E of probability e^(-L) > 0 satisfies
E[|Y - Y_0| | E] ≤ C (m n (1 + L)^(1/2) + L (n + L)). -/
theorem fourth_moment (hw : HansonWrightStatement) : ∃ C : ℝ, 0 < C ∧ ∀ (m n d e : ℕ), 2 ≤ m → m ≤ n →
    ∀ (E : (Fin m → Fin n → Bool) → Prop) (L : ℝ), pr m n d e E = Real.exp (-L) →
      mean m n d e E (fun H => |Y d H - Y₀ m n d|) ≤ C * (m * n * Real.sqrt (1 + L) + L * (n + L)) := by
  obtain ⟨C, C0, h⟩ := _root_.DiagonalFourth.fourth hw
  refine ⟨C, C0, fun m n d e hm hmn E L hL => ?_⟩
  set A : Finset (Fin m → Fin n → Bool) := _root_.DiagonalMoment.tables m n d e with hA
  set B : Finset (Fin m → Fin n → Bool) := univ.filter fun H => Regular d e H ∧ E H with hB
  have hL : (#B : ℝ) / #A = Real.exp (-L) := by
    rw [← hL]; unfold pr
    congr 2
  have hBA : B ⊆ A := by
    intro H hH
    have hr : Regular d e H := (mem_filter.1 hH).2.1
    exact mem_filter.2 ⟨mem_univ _, hr⟩
  have b0 : (0 : ℝ) < #B := by
    rcases (Nat.cast_nonneg (α := ℝ) #B).eq_or_lt with c | c
    · rw [← c, zero_div] at hL; exact absurd hL (Real.exp_pos _).ne
    · exact c
  have hne : B.Nonempty := card_pos.1 (by exact_mod_cast b0)
  have LL : Real.log (#A / #B) = L := by
    rw [← inv_div, hL, ← Real.exp_neg, neg_neg, Real.log_exp]
  have t := h m n d e hm hmn B hBA hne
  rw [LL] at t
  have key : ∀ H : Fin m → Fin n → Bool, |Y d H - Y₀ m n d| = |_root_.DiagonalFourth.Ysq ((d : ℝ) / n) H - _root_.DiagonalFourth.Yz m n ((d : ℝ) / n * (1 - d / n))| := by
    intro H
    have : Y d H = _root_.DiagonalFourth.Ysq ((d : ℝ) / n) H := _root_.DiagonalIdentities.trace_eq ((d : ℝ) / n) H
    rw [this]; rfl
  unfold mean
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) ?_ ?_
  · have L0 : 0 ≤ L := by
      rw [← LL]; exact Real.log_nonneg ((one_le_div b0).2 (by exact_mod_cast card_le_card hBA))
    positivity
  · rw [mul_comm]
    simp only [key]
    exact t

end FiniteMath.Verification.DiagonalFourth
