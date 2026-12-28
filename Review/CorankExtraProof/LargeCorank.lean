module

public import Review.CorankExtraProof.Phases
public import FiniteMath.Corank.Large
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

/-!
# Many missing dimensions, with explicit constants

For `Q ≥ 16` take a prime `q` between `2^(Q+2)` and `2^(Q+3)`. The product bound for compatible
rows and columns then holds with a constant of at most `8 q^32` bits. For `n ≥ q^35` the total
loss in the exponent is at most `3 n² / Q`, for every deficiency.
-/

noncomputable section
namespace CorankExtra.LargeCorank
open Finset BinaryBilinear

variable {q Q : ℕ} [Fact q.Prime]

private lemma prime_pos : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt

/-- The exponent chosen for `γ = 1/Q` is between `Q` and `log₂ q`. -/
lemma exponent_large (hQ : 0 < Q) (hq : 2 ^ (Q+2) ≤ q) :
    (Q : ℝ) ≤ exponent q (1/Q) ∧ (Q + 2 : ℝ) ≤ 2 * exponent q (1/Q) ∧
      2 * (2:ℝ) ^ exponent q (1/Q) ≤ q := by
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  have hQ1 : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hlog : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (Q + 2 : ℝ) ≤ Real.log q / Real.log 2 := by
    rw [le_div_iff₀ hlog]
    have h : ((2:ℝ) ^ (Q+2)) ≤ q := by exact_mod_cast hq
    have := Real.log_le_log (by positivity) h
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  have hγ : (0:ℝ) < 1 + 1/Q := by positivity
  have he : exponent q (1/Q) * (1 + 1/Q) = Real.log q / Real.log 2 := by
    unfold exponent
    rw [div_mul_cancel₀ _ hγ.ne']
  have hαQ : (Q : ℝ) ≤ exponent q (1/Q) := by
    apply le_of_mul_le_mul_right _ hγ
    rw [he]
    refine le_trans (le_of_eq ?_) (h1.trans' (by linarith : (Q:ℝ) + 1 ≤ Q + 2))
    field_simp
  have hα0 : 0 < exponent q (1/Q) := hQ'.trans_le hαQ
  refine ⟨hαQ, ?_, ?_⟩
  · have h2 : (1:ℝ)/Q ≤ 1 := (div_le_one hQ').mpr hQ1
    nlinarith
  · have h := (exponent_spec (q := q) (show (0:ℝ) < 1/Q by positivity)).2.2
    calc
      2 * (2:ℝ) ^ exponent q (1/Q) = (2:ℝ) ^ (1 + exponent q (1/Q)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
      _ ≤ (2:ℝ) ^ ((1 + 1/(Q:ℝ)) * exponent q (1/Q)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h3 : 1 ≤ 1/(Q:ℝ) * exponent q (1/Q) := by
          rw [one_div_mul_eq_div, le_div_iff₀ hQ', one_mul]
          exact hαQ
        linarith
      _ = q := h

/-- The constant of the product bound costs at most `8 q^32` bits. -/
lemma constant_le (hQ : 0 < Q) (hq : 2 ^ (Q+2) ≤ q) :
    constant q (q^16) ((2:ℝ)^(-(Q:ℝ))) (exponent q (1/Q)) ≤ (2:ℝ) ^ (8 * q^32) := by
  obtain ⟨hαQ, hα2, -⟩ := exponent_large hQ hq
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  have hα0 : 0 < exponent q (1/Q) := hQ'.trans_le hαQ
  have hq' : (2:ℝ) ^ (Q+2) ≤ q := by exact_mod_cast hq
  have hbase : (2:ℝ) ^ (-((Q:ℝ)+2)) ≤ ((2:ℝ)^(-(Q:ℝ)) - 2/q) / 2 := by
    have h1 : 2/(q:ℝ) ≤ (2:ℝ)^(-(Q:ℝ)) / 2 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, div_le_iff₀ (by linarith [prime_pos (q := q)])]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hq' (by positivity))
      rw [pow_add]
      field_simp
    have h2 : (2:ℝ) ^ (-((Q:ℝ)+2)) = (2:ℝ)^(-(Q:ℝ)) / 4 := by
      rw [neg_add, ← sub_eq_add_neg, Real.rpow_sub (by norm_num)]
      norm_num
    linarith
  unfold constant
  have hexp : -((4 * (q^16)^2 : ℕ) : ℝ) / exponent q (1/Q) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hα0.le
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hbase hexp).trans ?_
  rw [← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [neg_div, neg_mul_neg, ← mul_div_assoc, div_le_iff₀ hα0]
  push_cast
  have h := mul_le_mul_of_nonneg_right hα2 (by positivity : 0 ≤ 4 * ((q:ℝ)^16)^2)
  refine h.trans (le_of_eq ?_)
  ring

omit [Fact q.Prime] in
private lemma room (hQ : 16 ≤ Q) (hq : 2 ^ (Q+2) ≤ q) : (8 * q^32 + 6) * Q ≤ q^35 := by
  have h1 : Q ≤ q := (Nat.lt_two_pow_self (n := Q)).le.trans
    ((Nat.pow_le_pow_right (by decide) (by omega)).trans hq)
  have h2 : 16 ≤ q := hQ.trans h1
  have h3 : 1 ≤ q^32 := Nat.one_le_pow _ _ (by omega)
  calc (8 * q^32 + 6) * Q ≤ (16 * q^32) * q := Nat.mul_le_mul (by omega) h1
    _ ≤ (q * q^32) * q := by gcongr
    _ ≤ (q * q^32) * q * q := Nat.le_mul_of_pos_right _ (by omega)
    _ = q^35 := by ring

/-- The count of matrices of rank at most `t`, for one admissible prime. -/
theorem count (K : Type*) [Field K] [CharZero K] (hQ : 16 ≤ Q) (hq : 2 ^ (Q+2) ≤ q)
    {m t : ℕ} (hm : q^35 ≤ m) (ht : t ≤ m) :
    (Nat.card {W : Corner.Square m // (Corner.bits K W).rank ≤ t} : ℝ) ≤
      (2:ℝ) ^ ((m:ℝ)*t + 3/Q*(m:ℝ)^2) := by
  have hQ0 : 0 < Q := by omega
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ0
  obtain ⟨hαQ, -, hα2⟩ := exponent_large hQ0 hq
  have hγ : (0:ℝ) < 1/Q := by positivity
  obtain ⟨hα, -, heq⟩ := exponent_spec (q := q) hγ
  have hq18 : 2^18 ≤ q := (Nat.pow_le_pow_right (by decide) (by omega)).trans hq
  have hqpos : (0:ℝ) < q := by linarith [prime_pos (q := q)]
  set η := (2:ℝ)^(-(Q:ℝ)) with hηdef
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hη : 2/(q:ℝ) < η := by
    have hq' : (2:ℝ) ^ (Q+2) ≤ q := by exact_mod_cast hq
    rw [hηdef, Real.rpow_neg (by norm_num), Real.rpow_natCast, div_lt_iff₀ hqpos]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hq' (by positivity))
    rw [pow_add, inv_mul_cancel_left₀ (by positivity)]
    norm_num
  set C := constant q (q^16) η (exponent q (1/Q)) with hC
  have hC0 : 0 < C := constant_pos hη _ _
  have hCle : C ≤ (2:ℝ)^(8*q^32) := constant_le hQ0 hq
  let c := ⌈(m:ℝ)/Q⌉₊
  have hc : (m:ℝ)/Q ≤ c := Nat.le_ceil _
  have hc' : (c:ℝ) < (m:ℝ)/Q + 1 := Nat.ceil_lt_add_one (by positivity)
  have hscalar := Phases.scalar (q := q) hq18 hα hα2
  have hcount := Corner.charZero_rank_le_sum (F := ZMod q) K
    (K := fun s => C * (2:ℝ) ^ ((1 + 1/(Q:ℝ)) * s)) (t := t) hη0.le (fun _ _ => by positivity)
    (fun s _ => Large.incidence_of_scalar standard_nontrivial (pow_pos (by omega) 16)
      hscalar hα heq hη s) m
  refine hcount.trans ((Corner.sum_bound_le (d := 8*q^32 + c) (l := c) ht hη0.le hη1
    (fun _ _ => by positivity) (fun s hs => ?_) ?_).trans ?_)
  · rw [pow_add, pow_add, mul_left_comm]
    refine mul_le_mul hCle ?_ (by positivity) (by positivity)
    rw [← pow_add, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    have h1 : (s:ℝ)/Q ≤ (m:ℝ)/Q := by
      apply div_le_div_of_nonneg_right _ hQ'.le
      exact_mod_cast hs.trans ht
    have h2 : 1/(Q:ℝ) * s = (s:ℝ)/Q := by ring
    linarith
  · rw [hηdef, ← Real.rpow_natCast, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    have h := (div_le_iff₀ hQ').mp hc
    push_cast
    linarith
  · rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h1 : ((8:ℝ) * q^32 + 6) * Q ≤ m := by exact_mod_cast (room hQ hq).trans hm
    have h2 := (le_div_iff₀ hQ').mpr h1
    push_cast
    have h3 : (8 * (q:ℝ)^32 + c + c + 4) ≤ 3 * ((m:ℝ)/Q) := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    have h5 : 3 * ((m:ℝ)/Q) * m = 3/Q*(m:ℝ)^2 := by ring
    linarith

omit [Fact q.Prime] in
/-- The loss is `3 n² / Q` from the dimension `2^(35 (Q+3))` on. -/
theorem tail (K : Type*) [Field K] [CharZero K] (hQ : 16 ≤ Q) {n k : ℕ}
    (hn : 2 ^ (35*(Q+3)) ≤ n) (hk : k ≤ n) :
    Sparse.tail K n k ≤ (2:ℝ) ^ (-(n:ℝ)*k + 3/Q*(n:ℝ)^2) := by
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2^(Q+2)) (by positivity)
  let _ : Fact p.Prime := ⟨hp⟩
  have hpn : p^35 ≤ n := by
    refine le_trans (Nat.pow_le_pow_left hhi 35) (le_trans (le_of_eq ?_) hn)
    rw [← pow_succ', ← pow_mul, mul_comm 35]
  rw [Large.tail_eq K hk]
  have h := Large.probability_upper K (count K hQ hlo.le hpn (Nat.sub_le n k))
  rwa [Nat.cast_sub hk, sub_sub_cancel] at h

end CorankExtra.LargeCorank
