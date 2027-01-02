module

public import Review.UniformCorank.BitsCount
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Statement layer for Theorem U′ and its corollary for bits

Definitions for
`docs/review-deliverables/2026-12-17/uniform-corank-target/proof.md`, §8, and
one implication.

* `assocStirling s j`: the number `S₂(s, j)` of partitions of an `s`-set into
  `j` blocks of size at least two, defined by its recursion.
* `mainCount k n`: `N_k(n) = Σ_{j=1}^{k} S₂(k+j, j) C(n, k+j)`.
* `signCorankProb k n`, `bitCorankProb k n`: the proportion of `n × n` sign
  (bit) matrices with `rank + k ≤ n`, in the Boolean model of `BitsCount.lean`.
* `FairSignCorankExpansion k : Prop`: the conclusion of Theorem U′ at `k`.
  It is a definition. It is **not proved** in this directory and nothing in
  this directory assumes it.
* `FairBitCorankExpansion k : Prop`: the conclusion of the Corollary (fair
  bits) at `k`. Also a definition.
* `fairBitCorankExpansion_of_fairSignCorankExpansion`: the first implies the
  second, with the same constants. This is the Corollary (fair bits) of §8
  conditional on Theorem U′.
* `XieRectangular : Prop`: input (X) of §8 in counting form. A definition
  only; see its docstring for what is not proved.
-/

namespace UniformCorank

open Matrix

/-! ### The associated Stirling numbers and the main term -/

/-- `assocStirling s j` is `S₂(s, j)` of proof.md §8, the number of
partitions of an `s`-set into `j` blocks each of size at least two. It is
defined here by the recursion
`S₂(0,0) = 1`, `S₂(0,j+1) = 0`, `S₂(1,j) = 0`, `S₂(s+2,0) = 0`,
`S₂(s+2, j+1) = (j+1) S₂(s+1, j+1) + (s+1) S₂(s, j)`
(the last element either joins one of the `j+1` blocks of a partition of the
rest, or forms a block of size two with one of the other `s+1` elements).
That this recursion counts the partitions is not proved here. -/
def assocStirling : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | 1, _ => 0
  | _ + 2, 0 => 0
  | s + 2, j + 1 => (j + 1) * assocStirling (s + 1) (j + 1) + (s + 1) * assocStirling s j

@[simp] theorem assocStirling_zero_zero : assocStirling 0 0 = 1 := by
  simp [assocStirling]

@[simp] theorem assocStirling_zero_succ (j : ℕ) : assocStirling 0 (j + 1) = 0 := by
  simp [assocStirling]

@[simp] theorem assocStirling_one (j : ℕ) : assocStirling 1 j = 0 := by
  simp [assocStirling]

@[simp] theorem assocStirling_succ_zero (s : ℕ) : assocStirling (s + 1) 0 = 0 := by
  cases s <;> simp [assocStirling]

theorem assocStirling_add_two_succ (s j : ℕ) :
    assocStirling (s + 2) (j + 1) =
      (j + 1) * assocStirling (s + 1) (j + 1) + (s + 1) * assocStirling s j := by
  simp [assocStirling]

theorem assocStirling_two_one : assocStirling 2 1 = 1 := by decide

theorem assocStirling_three_one : assocStirling 3 1 = 1 := by decide

theorem assocStirling_four_one : assocStirling 4 1 = 1 := by decide

theorem assocStirling_four_two : assocStirling 4 2 = 3 := by decide

theorem assocStirling_five_two : assocStirling 5 2 = 10 := by decide

theorem assocStirling_six_three : assocStirling 6 3 = 15 := by decide

/-- `mainCount k n` is `N_k(n) = Σ_{j=1}^{k} S₂(k+j, j) C(n, k+j)` of
proof.md §8. -/
def mainCount (k n : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 k, assocStirling (k + j) j * n.choose (k + j)

/-- `N₁(n) = C(n,2)`. -/
theorem mainCount_one (n : ℕ) : mainCount 1 n = n.choose 2 := by
  simp [mainCount, assocStirling_two_one]

/-- `N₂(n) = C(n,3) + 3 C(n,4)`. -/
theorem mainCount_two (n : ℕ) : mainCount 2 n = n.choose 3 + 3 * n.choose 4 := by
  have h : Finset.Icc 1 2 = {1, 2} := by decide
  simp [mainCount, h, assocStirling_three_one, assocStirling_four_two]

/-- `N₃(n) = C(n,4) + 10 C(n,5) + 15 C(n,6)`. -/
theorem mainCount_three (n : ℕ) :
    mainCount 3 n = n.choose 4 + 10 * n.choose 5 + 15 * n.choose 6 := by
  have h : Finset.Icc 1 3 = {1, 2, 3} := by decide
  simp [mainCount, h, assocStirling_four_one, assocStirling_five_two, assocStirling_six_three,
    add_assoc]

/-- The main term of Theorem U′ at `k = 2`: `2³ N₂(n) = 24 C(n,4) + 8 C(n,3)`. -/
theorem two_pow_mul_mainCount_two (n : ℕ) :
    2 ^ (2 + 1) * mainCount 2 n = 24 * n.choose 4 + 8 * n.choose 3 := by
  rw [mainCount_two]
  ring

/-- The main term of Theorem U′ at `k = 3`:
`2⁴ N₃(n) = 240 C(n,6) + 160 C(n,5) + 16 C(n,4)`. -/
theorem two_pow_mul_mainCount_three (n : ℕ) :
    2 ^ (3 + 1) * mainCount 3 n = 240 * n.choose 6 + 160 * n.choose 5 + 16 * n.choose 4 := by
  rw [mainCount_three]
  ring

/-! ### Corank probabilities in the counting model -/

/-- The number of `n × n` sign matrices (Boolean matrices read through
`signMatrix`) with `rank + k ≤ n` over `ℚ`, that is, of corank at least `k`. -/
noncomputable def signCorankCount (k n : ℕ) : ℕ :=
  (Finset.univ.filter fun S : Fin n → Fin n → Bool => (signMatrix S).rank + k ≤ n).card

/-- The number of `n × n` bit matrices (Boolean matrices read through
`bitMatrix`) with `rank + k ≤ n` over `ℚ`, that is, of corank at least `k`. -/
noncomputable def bitCorankCount (k n : ℕ) : ℕ :=
  (Finset.univ.filter fun B : Fin n → Fin n → Bool => (bitMatrix B).rank + k ≤ n).card

/-- `P(corank M_n ≥ k)` for a uniform `n × n` sign matrix, as a proportion:
`signCorankCount k n / 2 ^ (n ^ 2)`. -/
noncomputable def signCorankProb (k n : ℕ) : ℚ := (signCorankCount k n : ℚ) / 2 ^ (n ^ 2)

/-- `P(corank B_n ≥ k)` for a uniform `n × n` bit matrix, as a proportion:
`bitCorankCount k n / 2 ^ (n ^ 2)`. -/
noncomputable def bitCorankProb (k n : ℕ) : ℚ := (bitCorankCount k n : ℚ) / 2 ^ (n ^ 2)

/-- The counting identity of `BitsCount.lean` in the notation of this file. -/
theorem signCorankCount_succ (k n : ℕ) :
    signCorankCount k (n + 1) = 2 ^ (2 * n + 1) * bitCorankCount k n :=
  card_signMatrix_corank_ge n k

/-- proof.md §8, Corollary (fair bits), first assertion:
`P(corank B_n ≥ k) = P(corank M_{n+1} ≥ k)` exactly. -/
theorem bitCorankProb_eq_signCorankProb_succ (k n : ℕ) :
    bitCorankProb k n = signCorankProb k (n + 1) :=
  (sign_corank_prob_eq_bit_corank_prob n k).symm

/-! ### The target statements, as propositions -/

/-- **The conclusion of Theorem U′ at `k`, as a proposition.** There are
`c > 0` and `C > 0` with
`|P(corank M_n ≥ k) − 2^{k+1} N_k(n) 2^{-kn}| ≤ C e^{-cn} 2^{-kn}` for all `n`.

This is a definition. It is not proved in this directory and nothing in this
directory assumes it. proof.md §8 claims it for every fixed `k ≥ 2`, assuming
the inputs (X) and (T) stated there, in the form "= main term + O(error)";
the bound is required here for all `n`, which is the same statement with a
larger `C`, because the right-hand side is positive for every `n`. -/
def FairSignCorankExpansion (k : ℕ) : Prop :=
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ,
    |(signCorankProb k n : ℝ) - 2 ^ (k + 1) * (mainCount k n : ℝ) / 2 ^ (k * n)| ≤
      C * Real.exp (-c * n) / 2 ^ (k * n)

/-- **The conclusion of the Corollary (fair bits) at `k`, as a proposition.**
There are `c > 0` and `C > 0` with
`|P(corank B_n ≥ k) − 2 N_k(n+1) 2^{-kn}| ≤ C e^{-cn} 2^{-kn}` for all `n`.

This is a definition. proof.md §8: "for k ≥ 2 it equals
2 N_k(n+1) 2^{-kn} + O(2^{-kn} e^{-cn})". -/
def FairBitCorankExpansion (k : ℕ) : Prop :=
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ,
    |(bitCorankProb k n : ℝ) - 2 * (mainCount k (n + 1) : ℝ) / 2 ^ (k * n)| ≤
      C * Real.exp (-c * n) / 2 ^ (k * n)

/-- **Corollary (fair bits), conditional on Theorem U′.** For every `k`, the
expansion for sign matrices implies the expansion for bit matrices, with the
same constants `c` and `C`.

The proof uses the exact identity
`bitCorankProb k n = signCorankProb k (n + 1)`, the identity
`2^{k+1} N 2^{-k(n+1)} = 2 N 2^{-kn}`, and
`e^{-c(n+1)} 2^{-k(n+1)} ≤ e^{-cn} 2^{-kn}`. -/
theorem fairBitCorankExpansion_of_fairSignCorankExpansion (k : ℕ)
    (h : FairSignCorankExpansion k) : FairBitCorankExpansion k := by
  obtain ⟨c, hc, C, hC, h⟩ := h
  refine ⟨c, hc, C, hC, fun n => ?_⟩
  have h1 := h (n + 1)
  rw [← bitCorankProb_eq_signCorankProb_succ] at h1
  have e1 : (2 : ℝ) ^ (k + 1) * (mainCount k (n + 1) : ℝ) / 2 ^ (k * (n + 1)) =
      2 * (mainCount k (n + 1) : ℝ) / 2 ^ (k * n) := by
    have h2 : (2 : ℝ) ^ (k * (n + 1)) = 2 ^ (k * n) * 2 ^ k := by
      rw [← pow_add, Nat.mul_succ]
    rw [h2, pow_succ]
    field_simp
  have e2 : C * Real.exp (-c * ((n + 1 : ℕ) : ℝ)) / 2 ^ (k * (n + 1)) ≤
      C * Real.exp (-c * (n : ℝ)) / 2 ^ (k * n) := by
    have h3 : Real.exp (-c * ((n + 1 : ℕ) : ℝ)) ≤ Real.exp (-c * (n : ℝ)) := by
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith
    have h4 : (2 : ℝ) ^ (k * n) ≤ 2 ^ (k * (n + 1)) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left k (Nat.le_succ n))
    have h5 : (0 : ℝ) < 2 ^ (k * n) := by positivity
    have h6 : 0 ≤ C * Real.exp (-c * (n : ℝ)) := by positivity
    calc C * Real.exp (-c * ((n + 1 : ℕ) : ℝ)) / 2 ^ (k * (n + 1))
        ≤ C * Real.exp (-c * (n : ℝ)) / 2 ^ (k * (n + 1)) := by gcongr
      _ ≤ C * Real.exp (-c * (n : ℝ)) / 2 ^ (k * n) := by gcongr
  rw [e1] at h1
  exact h1.trans e2

/-! ### Xie's theorem in counting form -/

open Classical in
/-- The number of `r × n` sign matrices whose `r` rows, read as `±1` vectors
in `Fin n → ℚ`, are **not** linearly independent over `ℚ`. -/
noncomputable def dependentRowsCount (r n : ℕ) : ℕ :=
  (Finset.univ.filter fun S : Fin r → Fin n → Bool =>
    ¬ LinearIndependent ℚ (fun i : Fin r => fun j : Fin n => signOf (S i j))).card

/-- The probability that `r` independent uniform vectors of `{−1, 1}^n` are
linearly dependent, as a proportion: `dependentRowsCount r n / 2 ^ (r * n)`. -/
noncomputable def dependentRowsProb (r n : ℕ) : ℝ := (dependentRowsCount r n : ℝ) / 2 ^ (r * n)

/-- **Input (X) of proof.md §8, in counting form, as a proposition.** There
are `c > 0` and `C > 0` such that for all `1 ≤ r < n` the probability that
`r` independent uniform vectors of `{−1, 1}^n` are linearly dependent differs
from `2 C(r,2) 2^{-n}` by at most `C e^{-cn} 2^{-n}`.

This is a definition only: it is not proved here and nothing here assumes
it. It is a counting restatement of `BooleanThreshold.theorem7`, the Lean
statement of Xie, arXiv:2609.29756v2, Theorem 7 (the replay of its upstream
check is recorded under `xie-replay/` next to proof.md). That statement is
phrased with `Measure.pi` of `uniformOn` on the real sign cube and with
linear dependence over `ℝ`. The equivalence of `XieRectangular` with
`BooleanThreshold.theorem7` is **not proved here**: in particular the passage
from the product of uniform measures to the proportion
`dependentRowsCount r n / 2 ^ (r * n)` is not formalized, and
`BooleanThreshold` is not imported.
`not_linearIndependent_signRows_iff_real` below shows that dependence over
`ℚ` and over `ℝ` agree for these vectors, and
`not_linearIndependent_signRows_iff_rank_lt` identifies it with
`rank (signMatrix S) < r`. -/
def XieRectangular : Prop :=
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n r : ℕ, 1 ≤ r → r < n →
    |dependentRowsProb r n - 2 * (r.choose 2 : ℝ) / 2 ^ n| ≤ C * Real.exp (-c * n) / 2 ^ n

/-- The rows of a Boolean matrix, read as sign vectors, are linearly
independent over `ℚ` if and only if `signMatrix S` has rank `r`. -/
theorem linearIndependent_signRows_iff_rank_eq {r n : ℕ} (S : Fin r → Fin n → Bool) :
    LinearIndependent ℚ (fun i : Fin r => fun j : Fin n => signOf (S i j)) ↔
      (signMatrix S).rank = r := by
  change LinearIndependent ℚ (signMatrix S).row ↔ _
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
    Matrix.finrank_span_range_row]
  exact eq_comm

/-- The rows of a Boolean matrix, read as sign vectors, are linearly dependent
over `ℚ` if and only if `rank (signMatrix S) < r`. -/
theorem not_linearIndependent_signRows_iff_rank_lt {r n : ℕ} (S : Fin r → Fin n → Bool) :
    ¬ LinearIndependent ℚ (fun i : Fin r => fun j : Fin n => signOf (S i j)) ↔
      (signMatrix S).rank < r := by
  rw [linearIndependent_signRows_iff_rank_eq]
  have h := (signMatrix S).rank_le_height
  omega

/-- Linear dependence of the sign rows over `ℚ` is the same as linear
dependence over `ℝ` of the same rows with entries cast to `ℝ`. -/
theorem not_linearIndependent_signRows_iff_real {r n : ℕ} (S : Fin r → Fin n → Bool) :
    ¬ LinearIndependent ℚ (fun i : Fin r => fun j : Fin n => signOf (S i j)) ↔
      ¬ LinearIndependent ℝ (fun i : Fin r => fun j : Fin n => ((signOf (S i j) : ℚ) : ℝ)) := by
  rw [not_iff_not]
  exact (linearIndependent_algebraMap_comp_iff (R := ℚ) (S := ℝ)
    (v := fun i : Fin r => fun j : Fin n => signOf (S i j))).symm

/-- `dependentRowsCount` as a count of rank-deficient matrices. -/
theorem dependentRowsCount_eq_card_rank_lt (r n : ℕ) :
    dependentRowsCount r n =
      (Finset.univ.filter fun S : Fin r → Fin n → Bool => (signMatrix S).rank < r).card := by
  classical
  unfold dependentRowsCount
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact not_linearIndependent_signRows_iff_rank_lt S

end UniformCorank
