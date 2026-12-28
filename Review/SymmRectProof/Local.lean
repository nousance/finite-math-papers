module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Algebra.BigOperators.Associated
public import Review.SymmFirstProof.Reduce

@[expose] public section

/-! # Rationals with denominator prime to `p` -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmRect
open Finset
open scoped Classical

def Local (p : ℕ) (q : ℚ) : Prop := ¬ p ∣ q.den

def Divisible (p : ℕ) (q : ℚ) : Prop := ∃ r : ℚ, Local p r ∧ q = p * r

variable {p : ℕ} [Fact p.Prime]

theorem local_iff (q : ℚ) : Local p q ↔ ∃ n m : ℤ, ¬ (p:ℤ) ∣ n ∧ n * q = m := by
  constructor
  · intro h
    refine ⟨q.den, q.num, fun h' => h (by exact_mod_cast h'), ?_⟩
    push_cast; rw [mul_comm]; exact Rat.mul_den_eq_num q
  · rintro ⟨n, m, hn, e⟩ h
    apply hn
    have h1 : (n * q.num : ℤ) = m * q.den := by
      have : (n:ℚ) * q.num = m * q.den := by
        rw [← e, ← Rat.mul_den_eq_num q]; ring
      exact_mod_cast this
    have h2 : (p:ℤ) ∣ n * q.num := by rw [h1]; exact Dvd.dvd.mul_left (by exact_mod_cast h) _
    rcases (Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).dvd_or_dvd h2 with h3 | h3
    · exact h3
    · exfalso
      have h4 : p ∣ q.num.natAbs := Int.natCast_dvd.1 h3
      have := Nat.dvd_gcd h4 h
      rw [q.reduced] at this
      exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 this)

theorem prime_mul {a b : ℤ} (ha : ¬ (p:ℤ) ∣ a) (hb : ¬ (p:ℤ) ∣ b) : ¬ (p:ℤ) ∣ a * b := fun h =>
  ((Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).dvd_or_dvd h).elim ha hb

theorem one_ok : ¬ (p:ℤ) ∣ 1 := fun h =>
  (Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).not_dvd_one h

/-- The local ring at `p`. -/
def loc (p : ℕ) [Fact p.Prime] : Subring ℚ where
  carrier := {q | Local p q}
  mul_mem' := by
    intro a b ha hb
    obtain ⟨n, m, h1, h2⟩ := (local_iff a).1 ha
    obtain ⟨n', m', h1', h2'⟩ := (local_iff b).1 hb
    exact (local_iff _).2 ⟨n*n', m*m', prime_mul h1 h1', by push_cast; rw [← h2, ← h2']; ring⟩
  one_mem' := (local_iff _).2 ⟨1, 1, one_ok, by simp⟩
  add_mem' := by
    intro a b ha hb
    obtain ⟨n, m, h1, h2⟩ := (local_iff a).1 ha
    obtain ⟨n', m', h1', h2'⟩ := (local_iff b).1 hb
    exact (local_iff _).2 ⟨n*n', m*n'+n*m', prime_mul h1 h1', by push_cast; rw [← h2, ← h2']; ring⟩
  zero_mem' := (local_iff _).2 ⟨1, 0, one_ok, by simp⟩
  neg_mem' := by
    intro a ha
    obtain ⟨n, m, h1, h2⟩ := (local_iff a).1 ha
    exact (local_iff _).2 ⟨n, -m, h1, by push_cast; rw [← h2]; ring⟩

theorem mem_loc (q : ℚ) : q ∈ loc p ↔ Local p q := Iff.rfl

theorem int_loc (n : ℤ) : Local p (n : ℚ) := (local_iff _).2 ⟨1, n, one_ok, by simp⟩

theorem local_unit {n : ℤ} (hn : ¬ (p:ℤ) ∣ n) {q : ℚ} (h : Local p (n*q)) : Local p q := by
  obtain ⟨a, b, h1, h2⟩ := (local_iff _).1 h
  exact (local_iff _).2 ⟨a*n, b, prime_mul h1 hn, by rw [← h2]; push_cast; ring⟩

theorem Divisible.local {q : ℚ} (h : Divisible p q) : Local p q := by
  obtain ⟨r, hr, rfl⟩ := h
  exact (loc p).mul_mem (by exact_mod_cast int_loc (p := p) (p:ℤ)) hr

theorem divisible_iff {n : ℤ} (hn : ¬ (p:ℤ) ∣ n) {q : ℚ} {m : ℤ} (h : n * q = m) :
    Divisible p q ↔ (p:ℤ) ∣ m := by
  have p0 : (p:ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨a, b, h1, h2⟩ := (local_iff _).1 hr
    have : a * m = p * (n * b) := by
      have : (a:ℚ) * m = p * (n * b) := by rw [← h, ← h2]; ring
      exact_mod_cast this
    exact ((Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).dvd_or_dvd ⟨_, this⟩).resolve_left h1
  · rintro ⟨k, rfl⟩
    refine ⟨q/p, (local_iff _).2 ⟨n, k, hn, ?_⟩, by field_simp⟩
    rw [← mul_div_assoc, h]; push_cast; field_simp

theorem Divisible.sub {a b : ℚ} (ha : Divisible p a) (hb : Divisible p b) : Divisible p (a - b) := by
  obtain ⟨r, hr, rfl⟩ := ha
  obtain ⟨t, ht, rfl⟩ := hb
  exact ⟨r - t, (loc p).sub_mem hr ht, by ring⟩

/-- A finite table over the local ring is an integer table up to a unit. -/
theorem clear {X Y : Type} [Fintype X] [Fintype Y] (C : X → Y → ℚ) (h : ∀ x y, Local p (C x y)) :
    ∃ (N : ℤ) (M : Matrix X Y ℤ), ¬ (p:ℤ) ∣ N ∧ ∀ x y, N * C x y = M x y := by
  let N : ℤ := ∏ q : X × Y, ((C q.1 q.2).den : ℤ)
  refine ⟨N, fun x y => (∏ q ∈ univ.erase (x,y), ((C q.1 q.2).den : ℤ)) * (C x y).num, ?_, ?_⟩
  · intro hN
    obtain ⟨q, -, hq⟩ := (Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).exists_mem_finset_dvd hN
    exact h q.1 q.2 (by exact_mod_cast hq)
  · intro x y
    have : N = (C x y).den * ∏ q ∈ univ.erase (x,y), ((C q.1 q.2).den : ℤ) :=
      (mul_prod_erase univ (fun q : X × Y => ((C q.1 q.2).den : ℤ)) (mem_univ (x,y))).symm
    rw [this]; push_cast
    rw [← Rat.mul_den_eq_num (C x y)]; ring

theorem rank_smul {m n : Type} [Fintype m] [Fintype n] (B : Matrix m n ℚ) (N : ℚ) :
    (N • B).rank ≤ B.rank := by
  have : N • B = (N • (1 : Matrix m m ℚ)) * B := by simp
  rw [this]; exact Matrix.rank_mul_le_right _ _

/-- The reduction of a table over the local ring. -/
theorem reduction {X Y : Type} [Fintype X] [Fintype Y] (C : Matrix X Y ℚ)
    (h : ∀ x y, Local p (C x y)) :
    ∃ M : Matrix X Y (ZMod p), M.rank ≤ C.rank ∧ (∀ x y, C x y = 0 → M x y = 0) ∧
      ∀ x y, M x y = 0 ↔ Divisible p (C x y) := by
  obtain ⟨N, M, hN, hM⟩ := clear C h
  refine ⟨M.map (Int.cast : ℤ → ZMod p), ?_, fun x y e => ?_, fun x y => ?_⟩
  · refine (SymmFirst.rank_reduce (K := ZMod p) M).trans ?_
    have : M.map (Int.cast : ℤ → ℚ) = (N:ℚ) • C := by
      ext x y; exact (hM x y).symm
    rw [this]; exact rank_smul _ _
  · have := hM x y
    rw [e, mul_zero] at this
    have : M x y = 0 := by exact_mod_cast this.symm
    simp [this]
  · rw [Matrix.map_apply, ZMod.intCast_zmod_eq_zero_iff_dvd, divisible_iff hN (hM x y)]

end FiniteMath.SymmRect
