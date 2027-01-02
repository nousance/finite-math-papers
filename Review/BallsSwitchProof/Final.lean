module

public import Review.BallsSwitchProof.Switch
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # The three centers at radius one -/

noncomputable section
namespace BallsSw
open Finset BallsMove
open scoped Classical

abbrev Table (n : ℕ) := Fin n → Fin n → Bool

def difference {n : ℕ} (Y X : Table n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if Y i j then (1 : ℝ) else 0) - if X i j then (1 : ℝ) else 0

def ball {n : ℕ} (r : ℕ) (X : Table n) : ℕ :=
  #{Y : Table n | (∀ i, #{j | Y i j = true} = #{j | X i j = true}) ∧
    (∀ j, #{i | Y i j = true} = #{i | X i j = true}) ∧ (difference Y X).rank ≤ r}

def blocks (h : ℕ) : Table (2 * h) := fun i j => decide ((i : ℕ) < h ↔ (j : ℕ) < h)

def switched (h : ℕ) (I J : Finset (Fin (2 * h))) : Table (2 * h) :=
  fun i j => if i ∈ I ∧ j ∈ J then !blocks h i j else blocks h i j

def Half (h k : ℕ) (S : Finset (Fin (2 * h))) : Prop :=
  #{i ∈ S | i.val < h} = k ∧ #{i ∈ S | ¬ i.val < h} = k

def c (s : ℕ) : ℤ := (s.choose (s / 2) : ℤ) - 1
def a (n s : ℕ) : ℤ := c s + c (n - s)

lemma ball_eq {n : ℕ} (D : DecidableEq (Fin n)) {X : Table n} {d : ℕ} (hX : Regular X d) :
    ball 1 X = 1 + #(@changes _ _ D X d) := by
  obtain rfl : D = instDecidableEqFin n := Subsingleton.elim _ _
  have e : univ.filter (fun Y : Table n => (∀ i, #{j | Y i j = true} = #{j | X i j = true}) ∧
      (∀ j, #{i | Y i j = true} = #{i | X i j = true}) ∧ (difference Y X).rank ≤ 1) =
      insert X (changes X d) := by
    ext Y
    have hd : difference Y X = realTable Y - realTable X := by
      ext i j; simp [difference, realTable]
    simp only [mem_filter, mem_univ, true_and, mem_insert, changes, hd]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases h : Y = X
      · exact Or.inl h
      · exact Or.inr ⟨⟨fun i => (h1 i).trans (hX.1 i), fun j => (h2 j).trans (hX.2 j)⟩, h, h3⟩
    · rintro (rfl | ⟨h1, _, h3⟩)
      · simp
      · exact ⟨fun i => (h1.1 i).trans (hX.1 i).symm, fun j => (h1.2 j).trans (hX.2 j).symm, h3⟩
  unfold ball
  rw [e, card_insert_of_notMem (by simp [changes]), add_comm]

/-- The block of a line. -/
def top (h : ℕ) (i : Fin (2 * h)) : Bool := decide ((i : ℕ) < h)

lemma switched_eq (h : ℕ) (I J : Finset (Fin (2 * h))) :
    switched h I J = pat (top h) (top h) I J := by
  funext i j
  unfold switched blocks pat top
  by_cases h1 : (i : ℕ) < h <;> by_cases h2 : (j : ℕ) < h <;> by_cases h3 : i ∈ I <;>
    by_cases h4 : j ∈ J <;> simp [h1, h2, h3, h4]

lemma top_true (h : ℕ) (S : Finset (Fin (2 * h))) :
    {i ∈ S | top h i = true} = {i ∈ S | i.val < h} := by
  ext i; simp [top]
lemma top_false (h : ℕ) (S : Finset (Fin (2 * h))) :
    {i ∈ S | top h i = false} = {i ∈ S | ¬ i.val < h} := by
  ext i; simp [top]

lemma half_univ (h : ℕ) : Half h h univ := by
  have e : #{i : Fin (2 * h) | (i : ℕ) < h} = h := by
    rw [Fin.card_filter_val_lt]; omega
  refine ⟨e, ?_⟩
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * h)))) (fun i => (i : ℕ) < h)
  rw [card_univ, Fintype.card_fin] at this
  omega

lemma half_le {h k : ℕ} {S : Finset (Fin (2 * h))} (hS : Half h k S) : k ≤ h := by
  exact hS.1.symm.le.trans ((card_le_card (filter_subset_filter _ (subset_univ _))).trans
    (half_univ h).1.le)

lemma one_a {h k : ℕ} {S : Finset (Fin (2 * h))} (hS : Half h k S) :
    (#(one (top h) S) : ℤ) = a (2 * h) (2 * k) := by
  have hk := half_le hS
  have e := one_card (top h) S h k (by rw [top_true]; exact hS.1) (by rw [top_false]; exact hS.2)
    (by rw [top_true]; exact (half_univ h).1) (by rw [top_false]; exact (half_univ h).2)
  unfold a c
  rw [← Nat.mul_sub, Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos]
  have := congrArg (Nat.cast (R := ℤ)) e
  push_cast at this
  linarith

/-- The exact formula, for a rectangle with 2k rows and 2l columns. -/
theorem count (h k l : ℕ) (I J : Finset (Fin (2 * h))) (hI : Half h k I) (hJ : Half h l J) :
    (ball 1 (switched h I J) : ℤ) = 1 + c (2 * h) * (a (2 * h) (2 * k) + a (2 * h) (2 * l)) -
      a (2 * h) (2 * k) * a (2 * h) (2 * l) := by
  have u := half_univ h
  have a1 : #{i ∈ I | top h i = true} = k := by rw [top_true]; exact hI.1
  have a0 : #{i ∈ I | top h i = false} = k := by rw [top_false]; exact hI.2
  have b1 : #{i | top h i = true} = h := by rw [top_true]; exact u.1
  have b0 : #{i | top h i = false} = h := by rw [top_false]; exact u.2
  have c1 : #{i ∈ J | top h i = true} = l := by rw [top_true]; exact hJ.1
  have c0 : #{i ∈ J | top h i = false} = l := by rw [top_false]; exact hJ.2
  have e := switch_count (top h) (top h) I J k l h a1 a0 b1 b0 c1 c0 b1 b0
  rw [switched_eq, ball_eq (fun _ _ => Classical.propDecidable _) (pat_regular (top h) (top h) I J k l h a1 a0 b1 b0 c1 c0 b1 b0)]
  have hc : (((2 * h).choose h - 1 : ℕ) : ℤ) = c (2 * h) := by
    unfold c
    rw [Nat.mul_div_cancel_left _ two_pos, Nat.cast_sub (Nat.choose_pos (by omega))]; rfl
  have e' := congrArg (Nat.cast (R := ℤ)) e
  rw [Nat.cast_mul, hc, Nat.cast_add, Nat.cast_mul, Nat.cast_add] at e'
  rw [one_a hI, one_a hJ] at e'
  rw [Nat.cast_add, Nat.cast_one]
  linarith

lemma empty_half (h : ℕ) : Half h 0 ∅ := by simp [Half]

lemma switched_empty (h : ℕ) (J : Finset (Fin (2 * h))) : switched h ∅ J = blocks h := by
  funext i j; simp [switched]

lemma blocks_count (h : ℕ) : (ball 1 (blocks h) : ℤ) = 1 + c (2 * h) ^ 2 := by
  rw [← switched_empty h ∅, count h 0 0 ∅ ∅ (empty_half h) (empty_half h)]
  simp [a, c]; ring

lemma c_small : c 0 = 0 ∧ c 2 = 1 ∧ c 4 = 5 ∧ c 6 = 19 ∧ c 8 = 69 := by
  have h2 : Nat.choose 2 1 = 2 := by decide
  have h4 : Nat.choose 4 2 = 6 := by decide
  have h6 : Nat.choose 6 3 = 20 := by decide
  have h8 : Nat.choose 8 4 = 70 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold c
  · norm_num
  · rw [show 2 / 2 = 1 from rfl, h2]; norm_num
  · rw [show 4 / 2 = 2 from rfl, h4]; norm_num
  · rw [show 6 / 2 = 3 from rfl, h6]; norm_num
  · rw [show 8 / 2 = 4 from rfl, h8]; norm_num

theorem eight (k : ℕ) (I J : Finset (Fin (2 * 4))) (hI : Half 4 k I) (hJ : Half 4 1 J) :
    (k = 0 → ball 1 (switched 4 I J) = 4762) ∧ (k = 1 → ball 1 (switched 4 I J) = 2361) ∧
      (k = 2 → ball 1 (switched 4 I J) = 1871) := by
  have e := count 4 k 1 I J hI hJ
  obtain ⟨c0, c2, c4, c6, c8⟩ := c_small
  have a0 : a (2 * 4) (2 * 0) = 69 := by
    unfold a; rw [show 2 * 4 - 2 * 0 = 8 from rfl, show 2 * 0 = 0 from rfl, c0, c8]; norm_num
  have a2 : a (2 * 4) (2 * 1) = 20 := by
    unfold a; rw [show 2 * 4 - 2 * 1 = 6 from rfl, show 2 * 1 = 2 from rfl, c2, c6]; norm_num
  have a4 : a (2 * 4) (2 * 2) = 10 := by
    unfold a; rw [show 2 * 4 - 2 * 2 = 4 from rfl, show 2 * 2 = 4 from rfl, c4]; norm_num
  rw [a2, show c (2 * 4) = 69 from c8] at e
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · rw [a0] at e; exact Nat.cast_injective (R := ℤ) (e.trans (by norm_num : (_ : ℤ) = ((4762 : ℕ) : ℤ)))
  · rw [a2] at e; exact Nat.cast_injective (R := ℤ) (e.trans (by norm_num : (_ : ℤ) = ((2361 : ℕ) : ℤ)))
  · rw [a4] at e; exact Nat.cast_injective (R := ℤ) (e.trans (by norm_num : (_ : ℤ) = ((1871 : ℕ) : ℤ)))

lemma cube_le (h : ℕ) : h ^ 3 ≤ 4 ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rcases h with _ | _ | h
    · norm_num
    · norm_num
    · calc (h + 1 + 1 + 1) ^ 3 ≤ 4 * (h + 1 + 1) ^ 3 := by nlinarith [sq_nonneg h, pow_pos (Nat.succ_pos h) 3]
        _ ≤ 4 * 4 ^ (h + 1 + 1) := by omega
        _ = _ := by ring

lemma central_large {h : ℕ} (hh : 0 < h) : h ^ 2 ≤ 2 * h.centralBinom := by
  have h1 := Nat.four_pow_le_two_mul_self_mul_centralBinom h hh
  have h2 := (cube_le h).trans h1
  have : h * h ^ 2 ≤ h * (2 * h.centralBinom) := by calc
    h * h ^ 2 = h ^ 3 := by ring
    _ ≤ 2 * h * h.centralBinom := h2
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left this hh

theorem ratio (h : ℕ) (I J : Finset (Fin (2 * h))) (hI : Half h 1 I) (hJ : Half h 1 J) :
    |(ball 1 (switched h I J) : ℝ) / ball 1 (blocks h) - (7 / 16 + 3 / (8 * (2 * h : ℕ)))| ≤
      17 / ((2 * h : ℕ) : ℝ) ^ 2 := by
  have hh : 1 ≤ h := half_le hI
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  have e2 := count (m + 1) 1 1 I J hI hJ
  have e0 := blocks_count (m + 1)
  have ha : a (2 * (m + 1)) (2 * 1) = (m.centralBinom : ℤ) := by
    unfold a c
    rw [show 2 * (m + 1) - 2 * 1 = 2 * m by omega, Nat.mul_div_cancel_left _ two_pos,
      Nat.mul_div_cancel_left _ two_pos, ← Nat.centralBinom_eq_two_mul_choose m]
    norm_num
  have hc : c (2 * (m + 1)) = ((m + 1).centralBinom : ℤ) - 1 := by
    unfold c; rw [Nat.mul_div_cancel_left _ two_pos, ← Nat.centralBinom_eq_two_mul_choose]
  rw [ha, hc] at e2
  rw [hc] at e0
  have r2 := congrArg (Int.cast (R := ℝ)) e2
  have r0 := congrArg (Int.cast (R := ℝ)) e0
  rw [Int.cast_natCast] at r2 r0
  have hs : ((m : ℝ) + 1) * (m + 1).centralBinom = 2 * (2 * m + 1) * m.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  have hl : ((m : ℝ) + 1) ^ 2 ≤ 2 * (m + 1).centralBinom := by
    exact_mod_cast central_large (Nat.succ_pos m)
  have hN1 : (1 : ℝ) ≤ (m + 1).centralBinom := by exact_mod_cast Nat.centralBinom_pos (m + 1)
  have hN2 : (2 : ℝ) ≤ (m + 1).centralBinom := by
    have : 2 ≤ (m + 1).centralBinom := Nat.two_le_centralBinom (m + 1) (Nat.succ_pos m)
    exact_mod_cast this
  rw [r2, r0]
  push_cast
  set N : ℝ := ((m + 1).centralBinom : ℝ)
  set M : ℝ := (m.centralBinom : ℝ)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set x : ℝ := (m + 1) / (2 * (2 * m + 1)) with hx
  have hM : M = x * N := by rw [hx]; field_simp; linarith
  have x0 : 0 ≤ x := by positivity
  have x1 : x ≤ 1 / 2 := by rw [hx, div_le_div_iff₀ (by positivity) two_pos]; linarith
  have hB : N ^ 2 / 2 ≤ 1 + (N - 1) ^ 2 := by nlinarith [sq_nonneg (N - 2)]
  have hB0 : 0 < 1 + (N - 1) ^ 2 := by positivity
  have s1 : |(1 + (N - 1) * (M + M) - M * M) / (1 + (N - 1) ^ 2) - (2 * x - x ^ 2)| ≤ 2 / N := by
    rw [div_sub' hB0.ne', abs_div, abs_of_pos hB0, div_le_div_iff₀ hB0 (by linarith)]
    have : |1 + (N - 1) * (M + M) - M * M - (1 + (N - 1) ^ 2) * (2 * x - x ^ 2)| ≤ N := by
      have e : 1 + (N - 1) * (M + M) - M * M - (1 + (N - 1) ^ 2) * (2 * x - x ^ 2) =
          1 - 2 * (2 * x - x ^ 2) + 2 * (x * (1 - x)) * N := by rw [hM]; ring
      have q0 : 0 ≤ x * (1 - x) := mul_nonneg x0 (by linarith)
      have q1 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
      have q2 : 0 ≤ x * (1 - x) * N := mul_nonneg q0 (by linarith)
      have q3 : x * (1 - x) * N ≤ 1 / 4 * N := mul_le_mul_of_nonneg_right q1 (by linarith)
      rw [e, abs_le]
      constructor <;> nlinarith
    nlinarith
  have s2 : |2 * x - x ^ 2 - (7 / 16 + 3 / (8 * (2 * ((m : ℝ) + 1))))| ≤ 1 / (2 * ((m : ℝ) + 1)) ^ 2 := by
    have e : 2 * x - x ^ 2 - (7 / 16 + 3 / (8 * (2 * ((m : ℝ) + 1)))) =
        (3 / 8 * (2 * (m + 1)) * (2 * m + 1) - 1 / 16 * (2 * (m + 1)) ^ 2) / (2 * m + 1) ^ 2 *
          (1 / (2 * ((m : ℝ) + 1)) ^ 2) := by
      rw [hx]; field_simp; ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * ((m : ℝ) + 1)) ^ 2)]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 * m + 1) ^ 2),
      div_le_one (by positivity), abs_le]
    constructor <;> nlinarith
  have s3 : 2 / N ≤ 16 / (2 * ((m : ℝ) + 1)) ^ 2 := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith
  have s4 : 17 / (2 * ((m : ℝ) + 1)) ^ 2 = 16 / (2 * ((m : ℝ) + 1)) ^ 2 + 1 / (2 * ((m : ℝ) + 1)) ^ 2 := by
    ring
  rw [s4]
  refine le_trans ?_ (add_le_add (s1.trans s3) s2)
  refine le_trans (le_of_eq ?_) (abs_add_le _ _)
  congr 1; ring

end BallsSw
