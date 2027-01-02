module

public import Review.DiagonalRankProof.Rank
public import Review.DiagonalIdentitiesProof.Permute
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-! # The tables of least rank

Companion to Paper 8 (Forbidding loops in a dense regular digraph), Section 4.1, the two sentences after Proposition 4.1.
When q = 1/δ is integral, the tables made of disjoint complete bipartite blocks are precisely the rank-q tables.
At half density in a square a uniform column permutation of a rank-two table gives a prescribed diagonal with probability
1 / binom(n, n/2). -/

noncomputable section
namespace FiniteMath.Verification.DiagonalRank
open Finset
open scoped Nat Classical

/-- All row sums are d and all column sums are e. -/
def Regular {m n : ℕ} (d e : ℕ) (H : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | H i j = true} = d) ∧ ∀ j, #{i | H i j = true} = e

/-- The rank over the reals. -/
def rank {m n : ℕ} (H : Fin m → Fin n → Bool) : ℕ := (Matrix.of fun i j => if H i j then (1 : ℝ) else 0).rank

/-- Disjoint complete bipartite blocks of e rows and d columns each, the blocks being numbered. -/
def Blocks {m n : ℕ} (d e : ℕ) (H : Fin m → Fin n → Bool) : Prop :=
  ∃ (q : ℕ) (ρ : Fin m → Fin q) (κ : Fin n → Fin q),
    (∀ b, #{i | ρ i = b} = e) ∧ (∀ b, #{j | κ j = b} = d) ∧ ∀ i j, H i j = true ↔ ρ i = κ j

lemma bireg {m n d e : ℕ} {H : Fin m → Fin n → Bool} (h : Regular d e H) :
    _root_.DiagonalUpper.Bireg d e fun i j => H i j = true := by
  constructor
  · intro i; convert h.1 i
  · intro j; convert h.2 j

lemma col_pos {m n d e : ℕ} {H : Fin m → Fin n → Bool} (h : Regular d e H) (hm : 1 ≤ m) (hd : 1 ≤ d) : 1 ≤ e := by
  have c := (bireg h).count
  simp only [Fintype.card_fin] at c
  refine Nat.one_le_iff_ne_zero.2 fun e0 => ?_
  subst e0
  have : 0 < m * d := Nat.mul_pos hm hd
  omega

lemma blocks_iff {m n d e : ℕ} (H : Fin m → Fin n → Bool) :
    Blocks d e H ↔ _root_.DiagonalUpper.Blocks d e fun i j => H i j = true := by
  unfold Blocks _root_.DiagonalUpper.Blocks; congr!

/-- The block tables are the tables of rank q = n/d. -/
theorem rank_blocks {m n d e q : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hq : q * d = n) (H : Fin m → Fin n → Bool)
    (h : Regular d e H) : rank H = q ↔ Blocks d e H := by
  have he := col_pos h hm hd
  rw [blocks_iff]
  exact ⟨_root_.DiagonalRank.blocks_of_rank (bireg h) hm hd he hq, _root_.DiagonalRank.rank_of_blocks (bireg h) hm hd he hq⟩

/-- Rank two in a square at half density. -/
theorem half_density {k : ℕ} (hk : 1 ≤ k) (H : Fin (2 * k) → Fin (2 * k) → Bool) (h : Regular k k H) (r : rank H = 2) :
    (#{τ : Equiv.Perm (Fin (2 * k)) | ∀ i, H i (τ i) = true} : ℝ) / (2 * k)! = 1 / (2 * k).choose k := by
  have b := (blocks_iff H).1 ((rank_blocks (by omega) hk rfl H h).1 r)
  have q := _root_.DiagonalUpper.eq_of_blocks hk b
  have k0 : (k : ℝ) ≠ 0 := by positivity
  have two : ((Fintype.card (Fin (2 * k)) : ℝ) / k) = ((2 : ℕ) : ℝ) := by
    rw [Fintype.card_fin]; push_cast; field_simp
  rw [two, Real.rpow_natCast, Nat.descFactorial_self] at q
  have f := _root_.DiagonalIdentities.fraction (π := fun i : Fin (2 * k) => i) (fun _ _ x => x) H
  have i : (_root_.DiagonalIdentities.inj H : ℝ) = (k ! : ℝ) ^ 2 := by
    rw [← q]; unfold _root_.DiagonalIdentities.inj _root_.DiagonalUpper.full; congr!
  rw [i, Nat.descFactorial_self] at f
  have c := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  rw [show 2 * k - k = k by omega] at c
  have c' : ((2 * k).choose k : ℝ) * k ! * k ! = (2 * k)! := by exact_mod_cast c
  have f0 : (k ! : ℝ) ≠ 0 := by positivity
  have c0 : ((2 * k).choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (show k ≤ 2 * k by omega)).ne'
  refine f.trans ?_
  rw [← c']
  field_simp

end FiniteMath.Verification.DiagonalRank
