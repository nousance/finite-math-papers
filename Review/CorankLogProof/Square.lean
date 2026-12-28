module

public import Review.CorankLogProof.Price
public import Review.CorankFastProof.Final

@[expose] public section

/-!
# The smaller square

At large real rank the stopping choice Qj ≤ t is exactly what permits the small-corank
bound at order t+j. Below half rank, j is small compared to the original deficiency,
and the unrestricted count of all smaller squares suffices.
-/

noncomputable section
namespace CorankLog
open Corner

variable {w n t j Q : ℕ}

/-- Convert the small-corank probability estimate into a square count. -/
theorem kernel_count (hw : 16 ≤ w) (ht : 2^64*w^2*Nat.clog 2 w ≤ t)
    (hj : 2^55*w*j ≤ t) :
    (Nat.card {W : Square (t+j) // (bits ℝ W).rank ≤ t} : ℝ) ≤
      (2:ℝ)^(((t+j : ℕ):ℝ)*t + 5/w*((t+j : ℕ):ℝ)*j) := by
  have h := CorankFast.small hw (Nat.add_le_add_right ht j) (hj.trans (Nat.le_add_right t j))
  rw [Large.tail_eq ℝ (by omega), Nat.add_sub_cancel, Large.rankProbability,
    Nat.card_eq_fintype_card (α := Square (t+j)), card_square,
    Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ (by positivity)] at h
  refine h.trans (le_of_eq ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
  congr 1
  push_cast
  ring

lemma kernel_room (hw : 16 ≤ w) (hQ : Q = 2^55*w) (hn : 2^(35*(Q+3)) ≤ n) :
    2 * (2^64*w^2*Nat.clog 2 w) ≤ n ∧ Q^2 ≤ n := by
  have hwQ : w ≤ Q := by omega
  have hw1 : w ≤ 2^Q := hwQ.trans Nat.lt_two_pow_self.le
  have hw2 : Nat.clog 2 w ≤ 2^Q := (CorankFast.clog_facts hw).2.2.trans hw1
  constructor
  · calc
      _ ≤ 2 * (2^64*(2^Q)^2*2^Q) := by gcongr
      _ = 2^(1+(64+Q*2+Q)) := by rw [← pow_mul, ← pow_add, ← pow_add, add_comm 1, pow_succ']
      _ ≤ _ := (Nat.pow_le_pow_right (by decide) (by omega)).trans hn
  · calc
      Q^2 ≤ (2^Q)^2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ ≤ n := by rw [← pow_mul]; exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hn

theorem seed_count (hw : 16 ≤ w) (hQ : Q = 2^55*w) (hn : 2^(35*(Q+3)) ≤ n)
    (hj : Q*j ≤ t) (ha : t+j ≤ n) :
    (Nat.card {W : Square (t+j) // (bits ℝ W).rank ≤ t} : ℝ) ≤
      (2:ℝ)^(((t+j : ℕ):ℝ)*t + 5/w*n*((n-t : ℕ):ℝ)) := by
  have hw0 : (0:ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  rcases le_or_gt n (2*t) with ht | ht
  · have hroom := (kernel_room hw hQ hn).1
    refine (kernel_count hw (by omega : 2^64*w^2*Nat.clog 2 w ≤ t) (hQ ▸ hj)).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    gcongr
    omega
  · have hle : Nat.card {W : Square (t+j) // (bits ℝ W).rank ≤ t} ≤ 2^((t+j)*(t+j)) := by
      rw [← card_square, ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    refine (Nat.cast_le (α := ℝ) |>.mpr hle).trans ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_add]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hwj : w*j ≤ n-t := (Nat.mul_le_mul_right j (show w ≤ Q by omega)).trans
      (hj.trans (by omega))
    have h1 : (j:ℝ) ≤ 5/w*((n-t : ℕ):ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hw0]
      have h2 : (w:ℝ)*j ≤ ((n-t : ℕ):ℝ) := by exact_mod_cast hwj
      linarith [Nat.cast_nonneg (α := ℝ) (n-t)]
    have h3 : ((t:ℝ)+j)*j ≤ (n:ℝ)*(5/w*((n-t : ℕ):ℝ)) :=
      mul_le_mul (by exact_mod_cast ha) h1 (by positivity) (by positivity)
    linarith

end CorankLog
