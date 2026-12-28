module

public import Review.CorankLogProof.Square

@[expose] public section

/-!
# Uniform bound for the binary square

Write Q = 2^55 w. The small-corank result handles Qk ≤ n directly. In the other
range k ≥ Q, and the two pivot locations and the sum over ranks together cost at
most 3n ≤ 3nk/Q bits.
-/

noncomputable section
namespace CorankLog
open Corner

variable {n k t j w Q : ℕ}

private lemma costs {n k t j w Q : ℝ} (hw : 16 ≤ w) (hQ : 5*w ≤ Q)
    (hk : Q ≤ k) (ht : t+k ≤ n) (ht0 : 0 ≤ t) (hj : 0 ≤ j) :
    n*2 + ((t+j)*t + 5/w*n*(n-t)) + (t+2/Q*n)*(n-t-j) ≤
      n*n - (1-6/w)*n*k - n := by
  have hw0 : 0 < w := by linarith
  have hQ0 : 0 < Q := by linarith
  have hn : 0 ≤ n := by linarith
  have h1 : 5/w + 5/Q ≤ 6/w := by
    rw [← le_sub_iff_add_le', ← sub_div, div_le_div_iff₀ hQ0 hw0]
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hn (by linarith : 0 ≤ n-t))
  have h3 : 3*n ≤ 3/Q*n*(n-t) := by
    have h4 : 1 ≤ (n-t)/Q := (one_le_div hQ0).mpr (by linarith)
    have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 3*n)
    simp only [div_eq_mul_inv] at this ⊢
    linarith
  have h5 : 0 ≤ 1 - 6/w := sub_nonneg.mpr ((div_le_one hw0).mpr (by linarith))
  have h6 := mul_le_mul_of_nonneg_left (show k ≤ n-t by linarith)
    (show 0 ≤ (1-6/w)*n by positivity)
  have h7 : 0 ≤ 2/Q*n*j := by positivity
  simp only [div_eq_mul_inv] at h2 h3 h6 h7 ⊢
  linarith

private lemma exact_count (hw : 16 ≤ w) (hQ : Q = 2^55*w)
    (hn : 2^(35*(Q+3)) ≤ n) (hk : n < Q*k) (ht : t ≤ n-k) (hkn : k ≤ n) :
    (Nat.card {W : Square n // (bits ℝ W).rank = t} : ℝ) ≤
      (2:ℝ)^((n:ℝ)*n - (1-6/w)*n*k - n) := by
  have hQ0 : 16 ≤ Q := by omega
  have htn : t ≤ n := by omega
  have hkQ : Q ≤ k := by
    have h := (kernel_room hw hQ hn).2
    rw [sq] at h
    exact le_of_not_gt fun he => (h.trans hk.le).not_gt (Nat.mul_lt_mul_of_pos_left he (by omega))
  let j := t/Q
  have hj : j ≤ n-t := by
    have hjk : j < k := (Nat.div_lt_iff_lt_mul (by omega : 0 < Q)).mpr
      ((htn.trans_lt hk).trans_eq (mul_comm Q k))
    omega
  obtain ⟨q, hq, hlo, hhi⟩ := prime hn
  let _ : Fact q.Prime := ⟨hq⟩
  have hcost := price hQ0 hlo hhi htn
  have hseed := seed_count hw hQ hn (Nat.mul_div_le t Q) (by omega)
  have hpos : (n.choose t : ℝ) ≤ (2:ℝ)^n := by exact_mod_cast Nat.choose_le_two_pow n t
  refine (stop (by positivity) hcost hj).trans ?_
  calc
    _ ≤ ((2:ℝ)^n)^2 * (2:ℝ)^(((t+j : ℕ):ℝ)*t + 5/w*n*((n-t : ℕ):ℝ)) *
        ((2:ℝ)^((t:ℝ)+2/Q*n))^(n-t-j) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hpos _) hseed
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [Nat.cast_sub hj, Nat.cast_sub htn]
      push_cast
      exact costs (by exact_mod_cast hw) (by exact_mod_cast (show 5*w ≤ Q by omega))
        (by exact_mod_cast hkQ) (by exact_mod_cast (show t+k ≤ n by omega))
        (by positivity) (by positivity)

/-- The complete tail of a binary square, including rank zero. -/
theorem binary (hw : 16 ≤ w) (hQ : Q = 2^55*w) (hn : 2^(35*(Q+3)) ≤ n)
    (hkn : k ≤ n) :
    Sparse.tail ℝ n k ≤ (2:ℝ)^(-(1-6/(w:ℝ))*n*k) := by
  rcases le_or_gt (Q*k) n with hk | hk
  · have h1 := (kernel_room hw hQ hn).1
    have h2 : 2*k ≤ Q*k := Nat.mul_le_mul_right k (by omega)
    exact (CorankFast.small hw (by omega) (hQ ▸ hk)).trans (CorankFast.five_six 5 (by norm_num))
  have hcount := rank_sum fun t ht => exact_count hw hQ hn hk ht hkn
  have hs : ((n-k+1 : ℕ):ℝ) ≤ (2:ℝ)^n := by
    exact_mod_cast (show n-k+1 ≤ 2^n by have : n < 2^n := Nat.lt_two_pow_self; omega)
  rw [Large.tail_eq ℝ hkn, Large.rankProbability,
    Nat.card_eq_fintype_card (α := Square n), card_square,
    Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ (by positivity)]
  refine hcount.trans ((mul_le_mul_of_nonneg_right hs (by positivity)).trans (le_of_eq ?_))
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num),
    ← Real.rpow_add (by norm_num)]
  congr 1
  push_cast
  ring

end CorankLog
