module

public import Review.CorankLogProof.Stop
public import Review.CorankExtraProof.LargeCorank

@[expose] public section

/-! # Incidence cost above the stopping index -/

noncomputable section
namespace CorankLog
open CorankExtra CorankExtra.LargeCorank BinaryBilinear Corner

variable {q Q n t : ℕ}

private lemma room (hQ : 16 ≤ Q) (hq : 2 ^ (Q+2) ≤ q) : (8 * q^32 + 1) * Q ≤ q^35 := by
  have h1 : Q ≤ q := (Nat.lt_two_pow_self (n := Q)).le.trans
    ((Nat.pow_le_pow_right (by decide) (by omega)).trans hq)
  have h2 : 16 ≤ q := hQ.trans h1
  have h3 : 1 ≤ q^32 := Nat.one_le_pow _ _ (by omega)
  calc (8 * q^32 + 1) * Q ≤ (16 * q^32) * q := Nat.mul_le_mul (by omega) h1
    _ ≤ (q * q^32) * q := by gcongr
    _ ≤ (q * q^32) * q * q := Nat.le_mul_of_pos_right _ (by omega)
    _ = q^35 := by ring

/-- Bertrand's prime can be fixed before the real pivot is chosen. -/
theorem prime (hN : 2^(35*(Q+3)) ≤ n) :
    ∃ q : ℕ, q.Prime ∧ 2^(Q+2) ≤ q ∧ q^35 ≤ n := by
  obtain ⟨q, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2^(Q+2)) (by positivity)
  refine ⟨q, hp, hlo.le, le_trans (Nat.pow_le_pow_left hhi 35) (le_trans (le_of_eq ?_) hN)⟩
  rw [← pow_succ', ← pow_mul, mul_comm 35]

/-- The number of bits above the leading term t is at most 2n/Q per step. -/
theorem price [Fact q.Prime] (hQ : 16 ≤ Q) (hq : 2^(Q+2) ≤ q)
    (hn : q^35 ≤ n) (ht : t ≤ n) :
    Price (ZMod q) t (t/Q) ((2:ℝ)^((t:ℝ)+2/Q*n)) := by
  have hQ0 : 0 < Q := by omega
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ0
  obtain ⟨-, -, hα2⟩ := exponent_large hQ0 hq
  have hγ : (0:ℝ) < 1/Q := by positivity
  obtain ⟨hα, -, heq⟩ := exponent_spec (q := q) hγ
  have hq18 : 2^18 ≤ q := (Nat.pow_le_pow_right (by decide) (by omega)).trans hq
  have hqpos : (0:ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  set η := (2:ℝ)^(-(Q:ℝ)) with hηdef
  have hη0 : 0 < η := by positivity
  have hη : 2/(q:ℝ) < η := by
    have hq' : (2:ℝ) ^ (Q+2) ≤ q := by exact_mod_cast hq
    rw [hηdef, Real.rpow_neg (by norm_num), Real.rpow_natCast, div_lt_iff₀ hqpos]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hq' (by positivity))
    rw [pow_add, inv_mul_cancel_left₀ (by positivity)]
    norm_num
  set C := constant q (q^16) η (exponent q (1/Q)) with hC
  have hC0 : 0 < C := constant_pos hη _ _
  have hCle : C ≤ (2:ℝ)^(8*q^32) := constant_le hQ0 hq
  have hscalar := Phases.scalar (q := q) hq18 hα hα2
  intro b hb
  refine ⟨η, C * (2:ℝ)^((1+1/(Q:ℝ))*b), hη0.le, by positivity,
    Large.incidence_of_scalar standard_nontrivial (pow_pos (by omega) 16)
      hscalar hα heq hη b, ?_⟩
  intro s hs
  have hbt : (b:ℝ) ≤ t := by exact_mod_cast hb
  have hbn : (b:ℝ) ≤ n := by exact_mod_cast hb.trans ht
  have h1 : ((8:ℝ) * q^32 + 1) * Q ≤ n := by exact_mod_cast (room hQ hq).trans hn
  have h2 := (le_div_iff₀ hQ').mpr h1
  let D := (2:ℝ)^((t:ℝ)+2/Q*n-1)
  have h3 : (1:ℝ)/(Q:ℝ)*b ≤ (n:ℝ)/Q := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hbn hQ'.le
  have h4 : 2/(Q:ℝ)*n = 2*((n:ℝ)/Q) := by ring
  have h5 : (2:ℝ)^((t:ℝ)+2/Q*n) = D + D := by
    rw [← two_mul]
    unfold D
    rw [Real.rpow_sub_one (by norm_num)]
    ring
  rw [h5]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_right hCle (by positivity)).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  · rw [hηdef, ← Real.rpow_natCast, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h6 : t ≤ Q*(s+1) := (Nat.div_lt_iff_lt_mul hQ0 |>.mp
      (Nat.lt_succ_of_le hs)).le.trans (mul_comm _ _).le
    have h7 : (t:ℝ) ≤ Q*((s:ℝ)+1) := by exact_mod_cast h6
    push_cast
    linarith [show (0:ℝ) ≤ (q:ℝ)^32 by positivity]

end CorankLog
