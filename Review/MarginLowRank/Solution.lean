module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Review.MarginLowRankProof.Answer

@[expose] public section

/-! # Regular binary tables of low rank

Paper 8, Lemma 12.1, the first inequality of Corollary 12.2 and Proposition 12.3,
with the passage from a tail to one deficiency in Section 8. A regular m by n table
of density p has a = pn ones in each row and c = pm in each column. -/

noncomputable section
namespace FiniteMath.Verification.MarginLowRank
open Finset Matrix
open scoped Classical

/-- All row sums are a and all column sums are c. -/
def Regular {m n : ℕ} (a c : ℕ) (Y : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | Y i j = true} = a) ∧ ∀ j, #{i | Y i j = true} = c

/-- The deficiency m - rk Y, with the rank over the reals. -/
def deficiency {m n : ℕ} (Y : Fin m → Fin n → Bool) : ℕ :=
  m - (Matrix.of fun i j => if Y i j then (1 : ℝ) else 0).rank

/-- The probability of an event for a uniform regular table. -/
def pr (m n a c : ℕ) (E : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  (#{Y : Fin m → Fin n → Bool | Regular a c Y ∧ E Y} : ℝ) /
    #{Y : Fin m → Fin n → Bool | Regular a c Y}

/-- The smallest rank of a regular table. -/
def minRank (m n a c : ℕ) : ℕ :=
  sInf {r | ∃ Y : Fin m → Fin n → Bool, Regular a c Y ∧
    (Matrix.of fun i j => if Y i j then (1 : ℝ) else 0).rank = r}

/-- The number B_*(M) = 3C + (C + 1) floor(log_2 M) with C = ceil(2 / η). -/
def bufferSize (η : ℝ) (M : ℕ) : ℕ := 3 * ⌈2 / η⌉₊ + (⌈2 / η⌉₊ + 1) * Nat.log 2 M

/-- Lemma 12.1. The sum of min(t_j, M - t_j) is S_M(t). -/
theorem buffer {η p : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (h1 : η ≤ p) (h2 : p ≤ 1 - η)
    {M n a : ℕ} (hn : 0 < n) (ha : (a : ℝ) = p * n) (t : Fin n → ℕ) (ht : ∀ j, t j ≤ M)
    (hs : ∑ j, t j = M * a)
    (room : (η * M - 2) * n ≤ ((∑ j, min (t j) (M - t j) : ℕ) : ℝ)) :
    ∃ Y : Fin M → Fin n → Bool, (∀ i, #{j | Y i j = true} = a) ∧
      (∀ j, #{i | Y i j = true} = t j) ∧ #(univ.image Y) ≤ bufferSize η M := by
  exact _root_.MarginLowRank.Answer.buffer hη hη1 h1 h2 hn ha t ht hs room

/-- Lemma 12.1, last sentence. -/
theorem buffer_near {η p : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (h1 : η ≤ p) (h2 : p ≤ 1 - η)
    {M n a : ℕ} (hn : 0 < n) (ha : (a : ℝ) = p * n) (t : Fin n → ℕ) (ht : ∀ j, t j ≤ M)
    (hs : ∑ j, t j = M * a) (near : ∀ j, |(t j : ℝ) - p * M| ≤ 1) :
    ∃ Y : Fin M → Fin n → Bool, (∀ i, #{j | Y i j = true} = a) ∧
      (∀ j, #{i | Y i j = true} = t j) ∧ #(univ.image Y) ≤ bufferSize η M := by
  exact _root_.MarginLowRank.Answer.buffer hη hη1 h1 h2 hn ha t ht hs (_root_.MarginLowRank.room_near h1 h2 t ht near)

/-- Corollary 12.2, first inequality, for p = s / b in lowest terms. -/
theorem minRank_period {η p : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (h1 : η ≤ p) (h2 : p ≤ 1 - η)
    {m n a c s b : ℕ} (hb : 0 < b) (cop : s.Coprime b) (hp : p = s / b)
    (ha : (a : ℝ) = p * n) (hc : (c : ℝ) = p * m) :
    minRank m n a c ≤ bufferSize η b := by
  exact _root_.MarginLowRank.Answer.minRank_period hη hη1 h1 h2 hb cop hp ha hc

/-- The least rank grows at most logarithmically with the number of rows. -/
theorem minRank_log {η p : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (h1 : η ≤ p) (h2 : p ≤ 1 - η)
    {m n a c : ℕ} (hn : 0 < n) (ha : (a : ℝ) = p * n) (hc : (c : ℝ) = p * m) :
    minRank m n a c ≤ bufferSize η m := by
  exact _root_.MarginLowRank.Answer.minRank_log hη hη1 h1 h2 hn ha hc

/-- Proposition 12.3. -/
theorem finite_lower {η p : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (h1 : η ≤ p) (h2 : p ≤ 1 - η)
    {m n a c k M : ℕ} (hm : 0 < m) (hmn : m ≤ n) (ha : (a : ℝ) = p * n) (hc : (c : ℝ) = p * m)
    (hk1 : 1 ≤ k) (hk : k ≤ m - minRank m n a c) (hM : k < M) (hB : bufferSize η M ≤ M - k)
    (hex : ¬(m = 4 ∧ n = 4 ∧ p = 1 / 2)) :
    ((n.choose a : ℝ) ^ min m M)⁻¹ ≤ pr m n a c (fun Y => k ≤ deficiency Y) ∧
    ((n.choose a : ℝ) ^ min m M)⁻¹ / ((m + 1) * (m * n) ^ (2 * m)) ≤
      pr m n a c (fun Y => deficiency Y = k) := by
  exact _root_.MarginLowRank.Answer.finite_lower hη hη1 h1 h2 hm hmn ha hc hk hM hB hex

/-- Section 8, from a tail to one deficiency. -/
theorem exact_from_tail {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {m n a c k : ℕ} (hm : 0 < m) (hmn : m ≤ n) (ha : (a : ℝ) = p * n) (hc : (c : ℝ) = p * m)
    (hk : 0 < k) (hex : ¬(m = 4 ∧ n = 4 ∧ p = 1 / 2)) :
    (pr m n a c (fun Y => k ≤ deficiency Y) - pr m n a c (fun Y => 2 * k ≤ deficiency Y)) /
      (k * (m * n) ^ (2 * k)) ≤ pr m n a c (fun Y => deficiency Y = k) := by
  exact _root_.MarginLowRank.Answer.exact_from_tail hp hp1 hm hmn ha hc hk hex

end FiniteMath.Verification.MarginLowRank
