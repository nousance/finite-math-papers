module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Int.GCD

@[expose] public section

/-! # The price of large classes -/

noncomputable section
namespace SquaresAt
open Finset
open scoped Classical

/-- The logarithm of a common divisor as a sum over prime powers. -/
lemma log_gcd (N M : ℕ) (hN : N ≠ 0) : Real.log (Nat.gcd N M) =
    ∑ P ∈ N.primeFactors, ∑ e ∈ Icc 1 (N.factorization P), if P ^ e ∣ M then Real.log P else 0 := by
  have g0 : Nat.gcd N M ≠ 0 := fun h => hN (Nat.eq_zero_of_gcd_eq_zero_left h)
  have each : ∀ P ∈ N.primeFactors, ∑ e ∈ Icc 1 (N.factorization P), (if P ^ e ∣ M then Real.log P else 0) = (Nat.gcd N M).factorization P * Real.log P := by
    intro P hP
    have pP := Nat.prime_of_mem_primeFactors hP
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 2
    have : (Icc 1 (N.factorization P)).filter (fun e => P ^ e ∣ M) = Icc 1 ((Nat.gcd N M).factorization P) := by
      ext e
      simp only [mem_filter, mem_Icc]
      rw [← pP.pow_dvd_iff_le_factorization hN, ← pP.pow_dvd_iff_le_factorization g0, Nat.dvd_gcd_iff]
      tauto
    rw [this, Nat.card_Icc]; omega
  rw [sum_congr rfl each]
  have sub : (Nat.gcd N M).primeFactors ⊆ N.primeFactors := Nat.primeFactors_mono (Nat.gcd_dvd_left _ _) hN
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self g0]
  rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Real.log_prod]
  · rw [← sum_subset sub]
    · exact sum_congr rfl fun P _ => by rw [Nat.cast_pow, Real.log_pow]
    · intro P _ h
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at h
      rw [h, Nat.cast_zero, zero_mul]
  · intro P hP
    have := (Nat.prime_of_mem_primeFactors hP).pos
    positivity

/-- The bound for the product of the maxima in one size band, for families of prime powers each of which
has a class of at least r positions. -/
def Crowd {n : ℕ} (a : Fin n → ℤ) (r : ℕ) (B : ℝ) : Prop :=
  ∀ (S : Finset ℕ) (E : ℕ → ℕ), (∀ P ∈ S, P.Prime ∧ ∃ c : ℤ, r ≤ #{k | ((P ^ E P : ℕ) : ℤ) ∣ a k - c}) →
    ∑ P ∈ S, E P * Real.log P ≤ B

/-- The size of the class of a_i. -/
def cls {n : ℕ} (a : Fin n → ℤ) (i : Fin n) (q : ℕ) : ℕ := #{k | (q : ℤ) ∣ a k - a i}

lemma band {n : ℕ} {a : Fin n → ℤ} {i : Fin n} {N r : ℕ} {B : ℝ} (h : Crowd a r B) (hB : 0 ≤ B) :
    ∑ P ∈ N.primeFactors, ∑ e ∈ (Icc 1 (N.factorization P)).filter (fun e => r ≤ cls a i (P ^ e) ∧ cls a i (P ^ e) < 2 * r), cls a i (P ^ e) * Real.log P ≤ 2 * r * B := by
  let F : ℕ → Finset ℕ := fun P => (Icc 1 (N.factorization P)).filter (fun e => r ≤ cls a i (P ^ e) ∧ cls a i (P ^ e) < 2 * r)
  let E : ℕ → ℕ := fun P => (F P).sup id
  have cE : ∀ P, #(F P) ≤ E P := by
    intro P
    have : F P ⊆ Icc 1 (E P) := by
      intro e he
      exact mem_Icc.2 ⟨(mem_Icc.1 (mem_filter.1 he).1).1, le_sup (f := id) he⟩
    have := card_le_card this
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
  have h1 := h (N.primeFactors.filter fun P => (F P).Nonempty) E (by
    intro P hP
    obtain ⟨hP1, hP2⟩ := mem_filter.1 hP
    refine ⟨Nat.prime_of_mem_primeFactors hP1, a i, ?_⟩
    obtain ⟨e, he, e'⟩ := exists_mem_eq_sup (F P) hP2 id
    show r ≤ cls a i (P ^ E P)
    have : E P = e := e'
    rw [this]; exact (mem_filter.1 he).2.1)
  calc _ ≤ ∑ P ∈ N.primeFactors, ∑ _e ∈ F P, 2 * r * Real.log P := by
        refine sum_le_sum fun P hP => sum_le_sum fun e he => ?_
        have l0 : 0 ≤ Real.log P := Real.log_natCast_nonneg _
        have : (cls a i (P ^ e) : ℝ) ≤ 2 * r := by exact_mod_cast (mem_filter.1 he).2.2.le
        gcongr
    _ = ∑ P ∈ N.primeFactors, #(F P) * (2 * r * Real.log P) := by simp only [sum_const, nsmul_eq_mul]
    _ = ∑ P ∈ N.primeFactors.filter (fun P => (F P).Nonempty), #(F P) * (2 * r * Real.log P) := by
        rw [sum_filter]
        refine sum_congr rfl fun P _ => ?_
        split_ifs with h
        · rfl
        · rw [not_nonempty_iff_eq_empty.1 h]; simp
    _ ≤ ∑ P ∈ N.primeFactors.filter (fun P => (F P).Nonempty), 2 * r * (E P * Real.log P) := by
        refine sum_le_sum fun P _ => ?_
        have l0 : 0 ≤ Real.log P := Real.log_natCast_nonneg _
        have : (#(F P) : ℝ) ≤ E P := by exact_mod_cast cE P
        calc (#(F P) : ℝ) * (2 * r * Real.log P) ≤ E P * (2 * r * Real.log P) := by gcongr
          _ = _ := by ring
    _ ≤ _ := by rw [← mul_sum]; gcongr

/-- The sum of the logarithms over the third positions. -/
theorem size_sum {n : ℕ} {a : Fin n → ℤ} {i j : Fin n} (ne : a i ≠ a j) {r₀ t₀ : ℕ} (r1 : 1 ≤ r₀) (ht : n < r₀ * 2 ^ t₀) {B : ℕ → ℝ} (B0 : ∀ t, 0 ≤ B t)
    (h : ∀ t < t₀, Crowd a (r₀ * 2 ^ t) (B t)) :
    ∑ k, Real.log (Int.gcd (a i - a j) (a i - a k)) ≤ r₀ * Real.log (a i - a j).natAbs + ∑ t ∈ range t₀, 2 * (r₀ * 2 ^ t : ℕ) * B t := by
  obtain ⟨N, hN⟩ : ∃ N, N = (a i - a j).natAbs := ⟨_, rfl⟩
  have N0 : N ≠ 0 := by rw [hN]; exact Int.natAbs_ne_zero.2 (sub_ne_zero.2 ne)
  have e1 : ∀ k, Real.log (Int.gcd (a i - a j) (a i - a k)) = ∑ P ∈ N.primeFactors, ∑ e ∈ Icc 1 (N.factorization P), if P ^ e ∣ (a i - a k).natAbs then Real.log P else 0 := by
    intro k; rw [← log_gcd N _ N0, hN]; rfl
  have e2 : ∑ k, Real.log (Int.gcd (a i - a j) (a i - a k)) = ∑ P ∈ N.primeFactors, ∑ e ∈ Icc 1 (N.factorization P), cls a i (P ^ e) * Real.log P := by
    simp only [e1]
    rw [sum_comm]
    refine sum_congr rfl fun P _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 2
    unfold cls; congr 1; ext k
    simp only [mem_filter, mem_univ, true_and]
    rw [← Int.natCast_dvd, ← Int.dvd_neg, neg_sub]
  rw [e2, ← hN]
  have logN : Real.log N = ∑ P ∈ N.primeFactors, ∑ e ∈ Icc 1 (N.factorization P), Real.log P := by
    have := log_gcd N N N0
    rw [Nat.gcd_self] at this
    rw [this]
    refine sum_congr rfl fun P hP => sum_congr rfl fun e he => ite_eq_left ?_
    exact ((Nat.prime_of_mem_primeFactors hP).pow_dvd_iff_le_factorization N0).2 (mem_Icc.1 he).2
  have cn : ∀ q, cls a i q ≤ n := fun q => (card_le_univ _).trans (by simp)
  -- every class is small or in a band
  have split : ∀ P e, (cls a i (P ^ e) : ℝ) * Real.log P ≤ r₀ * Real.log P +
      ∑ t ∈ range t₀, if r₀ * 2 ^ t ≤ cls a i (P ^ e) ∧ cls a i (P ^ e) < 2 * (r₀ * 2 ^ t) then cls a i (P ^ e) * Real.log P else 0 := by
    intro P e
    have l0 : 0 ≤ Real.log P := Real.log_natCast_nonneg _
    have pos : ∀ t ∈ range t₀, (0 : ℝ) ≤ if r₀ * 2 ^ t ≤ cls a i (P ^ e) ∧ cls a i (P ^ e) < 2 * (r₀ * 2 ^ t) then cls a i (P ^ e) * Real.log P else 0 := by
      intro t _; split_ifs <;> positivity
    by_cases hs : cls a i (P ^ e) < r₀
    · have : (cls a i (P ^ e) : ℝ) ≤ r₀ := by exact_mod_cast hs.le
      have h1 : (cls a i (P ^ e) : ℝ) * Real.log P ≤ r₀ * Real.log P := by gcongr
      linarith [sum_nonneg pos]
    · push Not at hs
      obtain ⟨t, ht1, ht2⟩ : ∃ t, r₀ * 2 ^ t ≤ cls a i (P ^ e) ∧ cls a i (P ^ e) < 2 * (r₀ * 2 ^ t) := by
        have ex : ∃ s, cls a i (P ^ e) < r₀ * 2 ^ s := ⟨t₀, (cn _).trans_lt ht⟩
        have h1 := Nat.find_spec ex
        have h2 : Nat.find ex ≠ 0 := by intro h0; rw [h0, pow_zero, mul_one] at h1; omega
        obtain ⟨s, hs'⟩ := Nat.exists_eq_succ_of_ne_zero h2
        have h3 := Nat.find_min ex (m := s) (by omega)
        rw [hs', pow_succ] at h1
        exact ⟨s, not_lt.1 h3, by linarith⟩
      have mt : t ∈ range t₀ := by
        rw [mem_range]
        by_contra hc
        have : r₀ * 2 ^ t₀ ≤ r₀ * 2 ^ t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        have := cn (P ^ e); omega
      have := single_le_sum pos mt
      rw [ite_eq_left ⟨ht1, ht2⟩] at this
      have : 0 ≤ (r₀ : ℝ) * Real.log P := by positivity
      linarith
  calc _ ≤ ∑ P ∈ N.primeFactors, ∑ e ∈ Icc 1 (N.factorization P), (r₀ * Real.log P +
        ∑ t ∈ range t₀, if r₀ * 2 ^ t ≤ cls a i (P ^ e) ∧ cls a i (P ^ e) < 2 * (r₀ * 2 ^ t) then cls a i (P ^ e) * Real.log P else 0) :=
        sum_le_sum fun P _ => sum_le_sum fun e _ => split P e
    _ = r₀ * Real.log N + ∑ t ∈ range t₀, ∑ P ∈ N.primeFactors, ∑ e ∈ (Icc 1 (N.factorization P)).filter (fun e => r₀ * 2 ^ t ≤ cls a i (P ^ e) ∧ cls a i (P ^ e) < 2 * (r₀ * 2 ^ t)), cls a i (P ^ e) * Real.log P := by
        simp only [sum_add_distrib, ← mul_sum, ← logN]
        congr 1
        rw [sum_comm (s := range t₀)]
        refine sum_congr rfl fun P _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun t _ => ?_
        rw [sum_filter]
    _ ≤ _ := by
        gcongr with t ht'
        exact band (h t (mem_range.1 ht')) (B0 t)

end SquaresAt
