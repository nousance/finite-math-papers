module

public import Review.ExpansionConditionalMeanProof.Board

@[expose] public section

/-!
# The shares of pairs and of one triple

Among the spaces with the largest fair mass, those with one triple have share
2k(k−1)/(3m) up to a constant over m². Those with fewer than 2k − 1 active labels have a
share of at most a constant over m².
-/

noncomputable section
namespace FiniteMath.WalkMean

open Finset Module
open scoped Classical
open FiniteMath.Boundary.Verification

variable {m n k : ℕ}

def pairSpaces (m k : ℕ) : Finset (Submodule ℝ (Fin m → ℝ)) :=
  (Equality.maximizers m k).filter fun V => (Equality.active V).card = 2*k

def tripleSpaces (m k : ℕ) : Finset (Submodule ℝ (Fin m → ℝ)) :=
  (Equality.maximizers m k).filter fun V => (Equality.active V).card = 2*k-1

theorem small_p : (0:ℝ) < 1/32 ∧ (1/32:ℝ) ≤ 1/32 := by norm_num

theorem attaining_eq (m k : ℕ) : Equality.attaining m k (1/32) = pairSpaces m k :=
  filter_congr fun V hV =>
    (Equality.intrinsic_equality m k V hV _ small_p.1 small_p.2).2.1

theorem remaining_eq (m k : ℕ) : Equality.remaining m k (1/32) =
    (Equality.maximizers m k).filter fun V => (Equality.active V).card < 2*k :=
  filter_congr fun V hV =>
    (Equality.intrinsic_equality m k V hV _ small_p.1 small_p.2).2.2

theorem pair_count (m k : ℕ) :
    (pairSpaces m k).card * k.factorial = m.descFactorial (2*k) := by
  rw [← attaining_eq]
  exact (Equality.attainment_count m k).2.2 _ small_p.1 small_p.2

theorem triple_count (hk : 2 ≤ k) (m : ℕ) :
    3 * (k-2).factorial * (tripleSpaces m k).card = 2 * m.descFactorial (2*k-1) := by
  rw [← (Equality.next_support k _ hk small_p.1 small_p.2).1 m, Equality.nextCount, remaining_eq,
    filter_filter, tripleSpaces]
  congr 2
  refine filter_congr fun V _ => ?_
  constructor
  · intro h; exact ⟨by omega, h⟩
  · exact fun h => h.2

theorem all_count (m k : ℕ) : (Equality.maximizers m k).card =
    (pairSpaces m k).card + ∑ s ∈ range (2*k), m.choose s * Equality.fullCount k s := by
  rw [← (Equality.complement_count m k _ small_p.1 small_p.2).1, remaining_eq,
    ← card_filter_add_card_filter_not (s := Equality.maximizers m k)
      (fun V => (Equality.active V).card = 2*k), pairSpaces]
  congr 2
  refine filter_congr fun V hV => ?_
  have h := Equality.intrinsic_equality m k V hV _ small_p.1 small_p.2
  constructor
  · intro hne
    exact h.2.2.mp (lt_of_le_of_ne h.1 fun he => hne (h.2.1.mp he.symm))
  · intro hlt; omega

theorem full_triple (hk : 2 ≤ k) :
    3 * (k-2).factorial * Equality.fullCount k (2*k-1) = 2 * (2*k-1).factorial := by
  rw [← Nat.descFactorial_self (2*k-1), ← triple_count hk (2*k-1),
    Equality.fullCount, tripleSpaces]
  congr 2
  refine filter_congr fun V _ => ?_
  rw [← card_eq_iff_eq_univ, Fintype.card_fin]

theorem triple_choose (hk : 2 ≤ k) (m : ℕ) :
    (tripleSpaces m k).card = m.choose (2*k-1) * Equality.fullCount k (2*k-1) := by
  have h1 := triple_count hk m
  have h2 := full_triple hk
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  have hpos : 0 < 3 * (k-2).factorial := by positivity
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  rw [h1, ← mul_assoc, ← h2]; ring

/-- The number of spaces with fewer than 2k − 1 active labels. -/
def fewer (m k : ℕ) : ℕ := ∑ s ∈ range (2*k-1), m.choose s * Equality.fullCount k s

theorem split_count (hk : 2 ≤ k) (m : ℕ) : (Equality.maximizers m k).card =
    (pairSpaces m k).card + (tripleSpaces m k).card + fewer m k := by
  rw [all_count, triple_choose hk, fewer]
  have h := sum_range_succ (fun s => m.choose s * Equality.fullCount k s) (2*k-1)
  rw [show 2*k-1+1 = 2*k by omega] at h
  rw [h]; ring

theorem fewer_le (hk : 2 ≤ k) (hm : 0 < m) :
    fewer m k ≤ (∑ s ∈ range (2*k-1), Equality.fullCount k s) * m^(2*k-2) := by
  rw [fewer, sum_mul]
  refine sum_le_sum fun s hs => ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ ((Nat.choose_le_pow m s).trans
    (Nat.pow_le_pow_right hm (by have := mem_range.mp hs; omega)))

def rho (k : ℕ) : ℝ := 2 * k * ((k:ℝ) - 1) / 3

theorem rho_pos (hk : 2 ≤ k) : 0 < rho k := by
  have : (2:ℝ) ≤ k := by exact_mod_cast hk
  unfold rho
  have : 0 < (k:ℝ) - 1 := by linarith
  positivity

theorem triple_pairs (hk : 2 ≤ k) (hm : 2*k ≤ m) :
    ((tripleSpaces m k).card : ℝ) * ((m:ℝ) - (2*k-1)) = rho k * (pairSpaces m k).card := by
  have h1 : (3:ℝ) * (k-2).factorial * (tripleSpaces m k).card = 2 * m.descFactorial (2*k-1) := by
    exact_mod_cast triple_count hk m
  have h2 : ((pairSpaces m k).card : ℝ) * k.factorial = m.descFactorial (2*k) := by
    exact_mod_cast pair_count m k
  have h3 : (m.descFactorial (2*k) : ℝ) = ((m:ℝ) - (2*k-1)) * m.descFactorial (2*k-1) := by
    have h := Nat.descFactorial_succ m (2*k-1)
    rw [show 2*k-1+1 = 2*k by omega] at h
    rw [h]
    push_cast [Nat.cast_sub (show 2*k-1 ≤ m by omega), Nat.cast_sub (show 1 ≤ 2*k by omega)]
    ring
  have h4 : (k.factorial : ℝ) = k * ((k:ℝ) - 1) * (k-2).factorial := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hf : (0:ℝ) < (k-2).factorial := by positivity
  rw [h3, h4] at h2
  unfold rho
  have h5 : (3 * ((k-2).factorial : ℝ)) * ((tripleSpaces m k).card * ((m:ℝ) - (2*k-1))) =
      (3 * ((k-2).factorial : ℝ)) * (2 * k * ((k:ℝ) - 1) / 3 * (pairSpaces m k).card) := by
    linear_combination ((m:ℝ) - (2*k-1)) * h1 - 2 * h2
  exact mul_left_cancel₀ (by positivity) h5

theorem pairs_large (k : ℕ) (hm : 4*k ≤ m) :
    ((m:ℝ)/2)^(2*k) ≤ (pairSpaces m k).card * k.factorial := by
  have h1 : ((pairSpaces m k).card : ℝ) * k.factorial = m.descFactorial (2*k) := by
    exact_mod_cast pair_count m k
  have h2 : (((m + 1 - 2*k)^(2*k) : ℕ) : ℝ) ≤ m.descFactorial (2*k) := by
    exact_mod_cast Nat.pow_sub_le_descFactorial m (2*k)
  rw [h1]
  refine le_trans ?_ h2
  push_cast
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [Nat.cast_sub (by omega)]
  have : (4*k:ℝ) ≤ m := by exact_mod_cast hm
  push_cast
  linarith

/-- The two shares, for m ≥ 4k. -/
theorem shares (hk : 2 ≤ k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m, 4*k ≤ m →
    0 < ((Equality.maximizers m k).card : ℝ) ∧
    0 ≤ 1 - ((pairSpaces m k).card : ℝ) / (Equality.maximizers m k).card -
      (tripleSpaces m k).card / (Equality.maximizers m k).card ∧
    1 - ((pairSpaces m k).card : ℝ) / (Equality.maximizers m k).card -
      (tripleSpaces m k).card / (Equality.maximizers m k).card ≤ C / (m:ℝ)^2 ∧
    |((tripleSpaces m k).card : ℝ) / (Equality.maximizers m k).card - rho k / m| ≤ C / (m:ℝ)^2 := by
  let K : ℝ := (∑ s ∈ range (2*k-1), Equality.fullCount k s : ℕ)
  let L : ℝ := K * (2^(2*k) * k.factorial)
  have hρ := rho_pos hk
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hL : 0 ≤ L := by positivity
  refine ⟨L + 4 * rho k ^ 2 + 2 * rho k * L + 4 * k * rho k, by positivity, fun m hm => ?_⟩
  have hm8 : 8 ≤ m := by omega
  have hmR : (8:ℝ) ≤ m := by exact_mod_cast hm8
  have hkm : (4*k:ℝ) ≤ m := by exact_mod_cast hm
  have hkR : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hsplit : ((Equality.maximizers m k).card : ℝ) =
      (pairSpaces m k).card + (tripleSpaces m k).card + fewer m k := by
    exact_mod_cast split_count hk m
  have hlarge := pairs_large (m := m) k hm
  have hbal := triple_pairs hk (show 2*k ≤ m by omega)
  have hfew : (fewer m k : ℝ) ≤ K * (m:ℝ)^(2*k-2) := by
    have := fewer_le (m := m) hk (by omega)
    simp only [K]
    exact_mod_cast this
  have hf0 : (0:ℝ) ≤ fewer m k := Nat.cast_nonneg _
  have hb0 : (0:ℝ) ≤ (tripleSpaces m k).card := Nat.cast_nonneg _
  have hfac : (0:ℝ) < k.factorial := by positivity
  have ha0 : (0:ℝ) < (pairSpaces m k).card := by
    have h1 : 0 < ((m:ℝ)/2)^(2*k) := by positivity
    exact pos_of_mul_pos_left (h1.trans_le hlarge) hfac.le
  generalize ((pairSpaces m k).card : ℝ) = a at *
  generalize ((tripleSpaces m k).card : ℝ) = b at *
  generalize (fewer m k : ℝ) = r at *
  generalize ((Equality.maximizers m k).card : ℝ) = A at *
  subst hsplit
  have hA : 0 < a + b + r := by linarith
  have hm2 : (0:ℝ) < (m:ℝ)^2 := by positivity
  -- fewer active labels
  have hr : r / a ≤ L / (m:ℝ)^2 := by
    rw [div_le_div_iff₀ ha0 hm2]
    have h1 : (m:ℝ)^(2*k) = (m:ℝ)^(2*k-2) * (m:ℝ)^2 := by
      rw [← pow_add]; congr 1; omega
    rw [div_pow, div_le_iff₀ (by positivity), h1] at hlarge
    calc
      r * (m:ℝ)^2 ≤ K * (m:ℝ)^(2*k-2) * (m:ℝ)^2 := mul_le_mul_of_nonneg_right hfew hm2.le
      _ = K * ((m:ℝ)^(2*k-2) * (m:ℝ)^2) := by ring
      _ ≤ K * (a * k.factorial * 2^(2*k)) := mul_le_mul_of_nonneg_left hlarge hK
      _ = L * a := by simp only [L]; ring
  have hrA : r / (a + b + r) ≤ L / (m:ℝ)^2 :=
    (div_le_div_of_nonneg_left hf0 ha0 (by linarith)).trans hr
  have hrest : 1 - a / (a + b + r) - b / (a + b + r) = r / (a + b + r) := by
    field_simp; ring
  have hy : (m:ℝ)/2 ≤ (m:ℝ) - (2*k-1) := by linarith
  have hy0 : 0 < (m:ℝ) - (2*k-1) := by linarith
  have hba : b / a = rho k / ((m:ℝ) - (2*k-1)) := by
    rw [div_eq_div_iff ha0.ne' hy0.ne']; exact hbal
  have hba2 : b / a ≤ 2 * rho k / m := by
    rw [hba, div_le_div_iff₀ hy0 (by linarith)]
    nlinarith
  have hbA : b / (a + b + r) ≤ 2 * rho k / m :=
    (div_le_div_of_nonneg_left hb0 ha0 (by linarith)).trans hba2
  refine ⟨hA, ?_, ?_, ?_⟩
  · rw [hrest]; positivity
  · rw [hrest]
    refine hrA.trans (div_le_div_of_nonneg_right ?_ hm2.le)
    have : 0 ≤ 4 * rho k ^ 2 + 2 * rho k * L + 4 * k * rho k := by positivity
    linarith
  · have e1 : b / a - b / (a + b + r) = b / a * (b / (a + b + r) + r / (a + b + r)) := by
      field_simp; ring
    have e2 : b / a - rho k / m = rho k * (2*k-1) / (((m:ℝ) - (2*k-1)) * m) := by
      have : (m:ℝ) ≠ 0 := by linarith
      rw [hba]; field_simp; ring
    have b1 : 0 ≤ b / a * (b / (a + b + r) + r / (a + b + r)) := by positivity
    have b2 : b / a * (b / (a + b + r) + r / (a + b + r)) ≤
        (4 * rho k ^ 2 + 2 * rho k * L) / (m:ℝ)^2 := by
      have h1 : r / (a + b + r) ≤ L / m := by
        refine hrA.trans (div_le_div_of_nonneg_left hL (by linarith) ?_)
        nlinarith
      calc
        _ ≤ (2 * rho k / m) * (2 * rho k / m + L / m) :=
          mul_le_mul hba2 (add_le_add hbA h1) (by positivity) (by positivity)
        _ = _ := by field_simp; ring
    have b3 : 0 ≤ rho k * (2*k-1) / (((m:ℝ) - (2*k-1)) * m) := by
      have : 0 ≤ (2:ℝ)*k-1 := by linarith
      have : (0:ℝ) < m := by linarith
      positivity
    have b4 : rho k * (2*k-1) / (((m:ℝ) - (2*k-1)) * m) ≤ (4 * k * rho k) / (m:ℝ)^2 := by
      have hm0 : (0:ℝ) < m := by linarith
      rw [div_le_div_iff₀ (mul_pos hy0 hm0) hm2]
      have h1 : rho k * (2*k-1) * (m:ℝ)^2 ≤ rho k * (2*k) * (m:ℝ)^2 := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hρ.le) hm2.le
      have h2 : rho k * (2*k) * ((m:ℝ)/2 * m) ≤ rho k * (2*k) * (((m:ℝ) - (2*k-1)) * m) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy hm0.le) (by positivity)
      nlinarith
    have hL' : 0 ≤ L / (m:ℝ)^2 := by positivity
    have hsum : (L + 4 * rho k ^ 2 + 2 * rho k * L + 4 * k * rho k) / (m:ℝ)^2 =
        L / (m:ℝ)^2 + (4 * rho k ^ 2 + 2 * rho k * L) / (m:ℝ)^2 + (4 * k * rho k) / (m:ℝ)^2 := by
      ring
    rw [hsum, abs_le]
    constructor <;> linarith

end FiniteMath.WalkMean
