module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Counting prime powers after exposing a minor

List the powers of each prime up to its multiplicity in the absolute determinant.
A zero determinant contributes no candidates. For a square matrix of order at
most m with integer entries of magnitude at most 2^m, the list has at most
2 m² members, without a lower bound on m or on the order of the matrix.
-/

@[expose] public section

namespace FiniteMath.Review.ExpansionIndex.Divisors

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℤ)

/-- The prime powers considered after exposing a fixed minor. -/
def primePowers : Finset ℕ :=
  B.det.natAbs.primeFactors.biUnion fun p =>
    (Finset.Ioc 0 (B.det.natAbs.factorization p)).image fun k => p ^ k

/-- A zero determinant is discarded. -/
theorem primePowers_eq_empty_of_det_eq_zero (hB : B.det = 0) :
    primePowers B = ∅ := by
  simp [primePowers, hB]

/-- Each prime power dividing a nonzero determinant is present. -/
theorem mem_primePowers (d : ℕ) :
    d ∈ primePowers B ↔ IsPrimePow d ∧ d ∣ B.det.natAbs ∧ B.det ≠ 0 := by
  simp only [primePowers, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Ioc,
    Nat.mem_primeFactors, isPrimePow_nat_iff]
  constructor
  · rintro ⟨p, ⟨hp, _, hn⟩, k, ⟨hk, hle⟩, rfl⟩
    exact ⟨⟨p, k, hp, hk, rfl⟩, (hp.pow_dvd_iff_le_factorization hn).mpr hle,
      Int.natAbs_ne_zero.mp hn⟩
  · rintro ⟨⟨p, k, hp, hk, rfl⟩, hd, hB⟩
    have hn := Int.natAbs_ne_zero.mpr hB
    exact ⟨p, ⟨hp, (dvd_pow_self p hk.ne').trans hd, hn⟩,
      k, ⟨hk, (hp.pow_dvd_iff_le_factorization hn).mp hd⟩, rfl⟩

/-- The same membership criterion with divisibility in the integers. -/
theorem mem_primePowers_int (d : ℕ) :
    d ∈ primePowers B ↔ IsPrimePow d ∧ (d : ℤ) ∣ B.det ∧ B.det ≠ 0 := by
  rw [mem_primePowers, Int.natCast_dvd]

/-- A prime power certified by integral determinant divisibility is in the list. -/
theorem pow_mem_primePowers {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hdet : B.det ≠ 0) (hd : (↑(p ^ e) : ℤ) ∣ B.det) :
    p ^ e ∈ primePowers B := by
  exact (mem_primePowers_int B _).mpr
    ⟨(isPrimePow_nat_iff _).mpr ⟨p, e, hp, he, rfl⟩, hd, hdet⟩

/-- Distinct primes contribute disjoint sets and each positive exponent contributes once. -/
theorem card_primePowers_eq_sum_factorization :
    (primePowers B).card = ∑ p ∈ B.det.natAbs.primeFactors, B.det.natAbs.factorization p := by
  unfold primePowers
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro p hp
    have h := Nat.prime_of_mem_primeFactors hp
    rw [Finset.card_image_of_injective _ (pow_right_injective₀ h.pos h.ne_one),
      Nat.card_Ioc, Nat.sub_zero]
  · intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨k, hk, h⟩ := Finset.mem_image.mp hd'
    apply hpq
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hq' := Nat.prime_of_mem_primeFactors hq
    have hj' := (Finset.mem_Ioc.mp hj).1.ne'
    have hk' := (Finset.mem_Ioc.mp hk).1.ne'
    exact (hp'.pow_minFac hj').symm.trans ((congrArg Nat.minFac h.symm).trans (hq'.pow_minFac hk'))

/-- For a nonzero determinant each counted power supplies a factor of at least two. -/
theorem two_pow_card_primePowers_le (hB : B.det ≠ 0) :
    2 ^ (primePowers B).card ≤ B.det.natAbs := by
  rw [card_primePowers_eq_sum_factorization, ← Finset.prod_pow_eq_pow_sum]
  refine le_trans ?_ (Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.mpr hB)).symm.le
  exact Finset.prod_le_prod fun p hp =>
    Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _

/-- The elementary factorial determinant bound, with a natural-valued conclusion. -/
theorem natAbs_det_le_factorial {x : ℕ} (hB : ∀ i j, |B i j| ≤ (x : ℤ)) :
    B.det.natAbs ≤ (Fintype.card ι).factorial * x ^ Fintype.card ι := by
  have hu (u : ℤˣ) (z : ℤ) : |u • z| = |z| := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have h : |B.det| ≤ ((Fintype.card ι).factorial : ℤ) * (x : ℤ) ^ Fintype.card ι := by
    rw [Matrix.det_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Equiv.Perm ι, ∏ _ : ι, (x : ℤ) := by
        apply Finset.sum_le_sum
        intro σ _
        rw [hu, Finset.abs_prod]
        exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hB (σ i) i
      _ = _ := by simp [Fintype.card_perm]
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

/-- A uniform determinant bound including order zero. -/
theorem natAbs_det_le_two_pow {m : ℕ} (hι : Fintype.card ι ≤ m)
    (hB : ∀ i j, |B i j| ≤ (2 : ℤ) ^ m) :
    B.det.natAbs ≤ 2 ^ (2 * m ^ 2) := by
  have h : ∀ i j, |B i j| ≤ ((2 ^ m : ℕ) : ℤ) := by simpa using hB
  have hn : Fintype.card ι ≤ 2 ^ m := hι.trans Nat.lt_two_pow_self.le
  have hf := (Nat.factorial_le_pow (Fintype.card ι)).trans
    (Nat.pow_le_pow_left hn (Fintype.card ι))
  calc
    _ ≤ (Fintype.card ι).factorial * (2 ^ m) ^ Fintype.card ι := natAbs_det_le_factorial B h
    _ ≤ (2 ^ m) ^ Fintype.card ι * (2 ^ m) ^ Fintype.card ι := Nat.mul_le_mul_right _ hf
    _ = 2 ^ (2 * (m * Fintype.card ι)) := by rw [two_mul, pow_add, pow_mul]
    _ ≤ 2 ^ (2 * m ^ 2) := by
      rw [pow_two]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left m hι))

/-- At most 2 m² prime powers can be charged to a fixed exposed minor. -/
theorem card_primePowers_le {m : ℕ} (hι : Fintype.card ι ≤ m)
    (hB : ∀ i j, |B i j| ≤ (2 : ℤ) ^ m) :
    (primePowers B).card ≤ 2 * m ^ 2 := by
  by_cases h : B.det = 0
  · rw [primePowers_eq_empty_of_det_eq_zero B h]
    exact Nat.zero_le _
  exact (pow_le_pow_iff_right₀ (show 1 < (2 : ℕ) from by decide)).mp
    ((two_pow_card_primePowers_le B h).trans (natAbs_det_le_two_pow B hι hB))

/-- A standalone formulation with no additional definitions in its type. -/
theorem exists_primePowers {m : ℕ} (hι : Fintype.card ι ≤ m)
    (hB : ∀ i j, |B i j| ≤ (2 : ℤ) ^ m) :
    ∃ S : Finset ℕ,
      (∀ d, d ∈ S ↔ IsPrimePow d ∧ d ∣ B.det.natAbs ∧ B.det ≠ 0) ∧
      S.card ≤ 2 * m ^ 2 :=
  ⟨primePowers B, mem_primePowers B, card_primePowers_le B hι hB⟩

#print axioms primePowers_eq_empty_of_det_eq_zero
#print axioms mem_primePowers
#print axioms mem_primePowers_int
#print axioms pow_mem_primePowers
#print axioms card_primePowers_eq_sum_factorization
#print axioms two_pow_card_primePowers_le
#print axioms natAbs_det_le_factorial
#print axioms natAbs_det_le_two_pow
#print axioms card_primePowers_le
#print axioms exists_primePowers

end FiniteMath.Review.ExpansionIndex.Divisors
