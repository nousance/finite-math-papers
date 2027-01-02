module

public import Review.BallsStripProof.Switch
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

/-! # How often a column pattern sum occurs on lines with prescribed weights -/

noncomputable section
namespace BallsStrip
open Finset
open scoped Classical

/-- The mode of a binomial law whose mean is a whole number. -/
lemma mode {k w : ℕ} (h : w ≤ k) : k ^ k ≤ (k + 1) * (k.choose w * w ^ w * (k - w) ^ (k - w)) := by
  set a : ℕ → ℕ := fun i => k.choose i * w ^ i * (k - w) ^ (k - i) with ha
  have e1 : ∀ i, i < k → a (i + 1) * (i + 1) = k.choose i * w ^ i * (k - w) ^ (k - i - 1) * ((k - i) * w) := by
    intro i hi
    have := Nat.choose_succ_right_eq k i
    simp only [ha]
    calc _ = k.choose (i + 1) * (i + 1) * w ^ (i + 1) * (k - w) ^ (k - (i + 1)) := by ring
      _ = _ := by rw [this, show k - (i + 1) = k - i - 1 by omega]; ring
  have e2 : ∀ i, i < k → a i * (i + 1) = k.choose i * w ^ i * (k - w) ^ (k - i - 1) * ((i + 1) * (k - w)) := by
    intro i hi
    simp only [ha]
    have : (k - w) ^ (k - i) = (k - w) ^ (k - i - 1) * (k - w) := by
      rw [← pow_succ]; congr 1; omega
    rw [this]; ring
  have up : ∀ i, i + 1 ≤ w → a i ≤ a (i + 1) := by
    intro i hi
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos i)
    rw [Nat.succ_eq_add_one, e1 i (by omega), e2 i (by omega)]
    refine Nat.mul_le_mul_left _ ?_
    calc (i + 1) * (k - w) ≤ w * (k - i) := Nat.mul_le_mul hi (by omega)
      _ = _ := mul_comm _ _
  have down : ∀ i, w ≤ i → i < k → a (i + 1) ≤ a i := by
    intro i hi hk
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos i)
    rw [Nat.succ_eq_add_one, e1 i hk, e2 i hk]
    refine Nat.mul_le_mul_left _ ?_
    calc (k - i) * w ≤ (k - w) * (i + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := mul_comm _ _
  have low : ∀ j, j ≤ w → a (w - j) ≤ a w := by
    intro j
    induction j with
    | zero => intro _; exact le_rfl
    | succ j ih =>
      intro hj
      have := up (w - (j + 1)) (by omega)
      rw [show w - (j + 1) + 1 = w - j by omega] at this
      exact this.trans (ih (by omega))
  have high : ∀ j, w + j ≤ k → a (w + j) ≤ a w := by
    intro j
    induction j with
    | zero => intro _; exact le_rfl
    | succ j ih => intro hj; exact (down (w + j) (by omega) (by omega)).trans (ih (by omega))
  have all : ∀ i ∈ range (k + 1), a i ≤ a w := by
    intro i hi
    rw [mem_range] at hi
    rcases le_total i w with h1 | h1
    · have := low (w - i) (by omega); rwa [show w - (w - i) = i by omega] at this
    · have := high (i - w) (by omega); rwa [show w + (i - w) = i by omega] at this
  calc k ^ k = (w + (k - w)) ^ k := by rw [Nat.add_sub_cancel' h]
    _ = ∑ i ∈ range (k + 1), a i := by
      rw [add_pow]; refine sum_congr rfl fun i _ => ?_; simp only [ha, Nat.cast_id]; ring
    _ ≤ ∑ _i ∈ range (k + 1), a w := sum_le_sum all
    _ = _ := by simp [ha]

lemma mode_real {k w : ℕ} (h : w ≤ k) (k0 : 0 < k) :
    1 ≤ (k + 1 : ℝ) * (k.choose w * ((w / k : ℝ) ^ w * (1 - w / k : ℝ) ^ (k - w))) := by
  have k0' : (0 : ℝ) < k := by exact_mod_cast k0
  have h1 : (k : ℝ) ^ k ≤ (k + 1) * (k.choose w * (w : ℝ) ^ w * ((k : ℝ) - w) ^ (k - w)) := by
    have := mode h
    have h2 : ((k ^ k : ℕ) : ℝ) ≤ (((k + 1) * (k.choose w * w ^ w * (k - w) ^ (k - w)) : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast [Nat.cast_sub h] at h2
    exact h2
  have e : (1 : ℝ) - w / k = (k - w) / k := by field_simp
  have e2 : (k : ℝ) ^ k = k ^ w * k ^ (k - w) := by rw [← pow_add, Nat.add_sub_cancel' h]
  rw [e, div_pow, div_pow]
  have : (k + 1 : ℝ) * (k.choose w * ((w : ℝ) ^ w / k ^ w * (((k : ℝ) - w) ^ (k - w) / k ^ (k - w)))) =
      (k + 1) * (k.choose w * (w : ℝ) ^ w * ((k : ℝ) - w) ^ (k - w)) / k ^ k := by
    rw [e2]; field_simp
  rw [this, le_div_iff₀ (by positivity), one_mul]
  exact h1

/-- An exponential moment bound for independent letters. -/
lemma moment {K X : Type} [Fintype K] [Fintype X] (ν φ : X → ℝ) (ν0 : ∀ x, 0 ≤ ν x)
    (ν1 : ∑ x, ν x = 1) (φ0 : ∀ x, 0 ≤ φ x) (φ1 : ∀ x, φ x ≤ 1) {t : ℝ} (ht : |t| ≤ 1) :
    ∑ y : K → X, (∏ j, ν (y j)) * Real.exp (t * ∑ j, (φ (y j) - ∑ x, ν x * φ x)) ≤
      Real.exp (t ^ 2 * Fintype.card K) := by
  set q := ∑ x, ν x * φ x with hq
  have q0 : 0 ≤ q := sum_nonneg fun x _ => mul_nonneg (ν0 x) (φ0 x)
  have q1 : q ≤ 1 := by
    rw [← ν1]; exact sum_le_sum fun x _ => mul_le_of_le_one_right (ν0 x) (φ1 x)
  have one : ∑ x, ν x * Real.exp (t * (φ x - q)) ≤ Real.exp (t ^ 2) := by
    calc _ ≤ ∑ x, ν x * (1 + t * (φ x - q) + t ^ 2) := by
          refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (ν0 x)
          have a1 : |φ x - q| ≤ 1 := by rw [abs_le]; constructor <;> linarith [φ0 x, φ1 x]
          have a2 : |t * (φ x - q)| ≤ 1 := by
            rw [abs_mul]; exact mul_le_one₀ ht (abs_nonneg _) a1
          have a3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le a2)).2
          have a4 : (t * (φ x - q)) ^ 2 ≤ t ^ 2 := by
            rw [mul_pow]; refine mul_le_of_le_one_right (sq_nonneg t) ?_
            rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) a1
          linarith
      _ = 1 + t ^ 2 := by
          have : ∀ x, ν x * (1 + t * (φ x - q) + t ^ 2) = (1 - t * q + t ^ 2) * ν x + t * (ν x * φ x) :=
            fun x => by ring
          simp only [this]
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, ν1, ← hq]; ring
      _ ≤ _ := by linarith [Real.add_one_le_exp (t ^ 2)]
  have e : ∀ y : K → X, (∏ j, ν (y j)) * Real.exp (t * ∑ j, (φ (y j) - q)) =
      ∏ j, (ν (y j) * Real.exp (t * (φ (y j) - q))) := by
    intro y; rw [mul_sum, Real.exp_sum, ← prod_mul_distrib]
  simp only [e]
  rw [← Fintype.prod_sum (fun (_ : K) x => ν x * Real.exp (t * (φ x - q)))]
  rw [prod_const, card_univ, mul_comm (t ^ 2), Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (sum_nonneg fun x _ => mul_nonneg (ν0 x) (Real.exp_pos _).le) one _

lemma tail {K X : Type} [Fintype K] [Fintype X] (ν φ : X → ℝ) (ν0 : ∀ x, 0 ≤ ν x)
    (ν1 : ∑ x, ν x = 1) (φ0 : ∀ x, 0 ≤ φ x) (φ1 : ∀ x, φ x ≤ 1) {l : ℝ} (l0 : 0 ≤ l)
    (k0 : 0 < Fintype.card K) (hl : l ≤ 2 * Fintype.card K) :
    ∑ y : K → X with l < |∑ j, φ (y j) - Fintype.card K * ∑ x, ν x * φ x|, (∏ j, ν (y j)) ≤
      2 * Real.exp (-(l ^ 2 / (4 * Fintype.card K))) := by
  set k : ℝ := ((Fintype.card K : ℕ) : ℝ) with hk
  have k0' : 0 < k := by rw [hk]; exact_mod_cast k0
  set q := ∑ x, ν x * φ x with hq
  set t := l / (2 * k) with ht
  have t0 : 0 ≤ t := by positivity
  have t1 : t ≤ 1 := by rw [ht, div_le_one (by positivity)]; exact hl
  have m1 := moment (K := K) ν φ ν0 ν1 φ0 φ1 (t := t) (by rw [abs_of_nonneg t0]; exact t1)
  have m2 := moment (K := K) ν φ ν0 ν1 φ0 φ1 (t := -t) (by rw [abs_neg, abs_of_nonneg t0]; exact t1)
  rw [← hq, ← hk] at m1 m2
  rw [neg_sq] at m2
  have e : ∀ y : K → X, ∑ j, (φ (y j) - q) = ∑ j, φ (y j) - k * q := by
    intro y; rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  simp only [e] at m1 m2
  have P0 : ∀ y : K → X, 0 ≤ ∏ j, ν (y j) := fun y => prod_nonneg fun j _ => ν0 _
  have main : (∑ y : K → X with l < |∑ j, φ (y j) - k * q|, (∏ j, ν (y j))) * Real.exp (t * l) ≤
      2 * Real.exp (t ^ 2 * k) := by
    calc _ ≤ ∑ y : K → X, ((∏ j, ν (y j)) * Real.exp (t * (∑ j, φ (y j) - k * q)) +
          (∏ j, ν (y j)) * Real.exp (-t * (∑ j, φ (y j) - k * q))) := by
          rw [sum_mul, sum_filter]
          refine sum_le_sum fun y _ => ?_
          rw [← mul_add]
          split_ifs with h
          · refine mul_le_mul_of_nonneg_left ?_ (P0 y)
            rcases lt_abs.1 h with h | h
            · have : Real.exp (t * l) ≤ Real.exp (t * (∑ j, φ (y j) - k * q)) :=
                Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h.le t0)
              linarith [Real.exp_pos (-t * (∑ j, φ (y j) - k * q))]
            · have : Real.exp (t * l) ≤ Real.exp (-t * (∑ j, φ (y j) - k * q)) := by
                refine Real.exp_le_exp.2 ?_
                rw [neg_mul_comm]; exact mul_le_mul_of_nonneg_left h.le t0
              linarith [Real.exp_pos (t * (∑ j, φ (y j) - k * q))]
          · exact mul_nonneg (P0 y) (by positivity)
      _ ≤ _ := by rw [sum_add_distrib]; linarith
  have : Real.exp (-(l ^ 2 / (4 * k))) = Real.exp (t ^ 2 * k) / Real.exp (t * l) := by
    rw [← Real.exp_sub]; congr 1; rw [ht]; field_simp; ring
  rw [this, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
  exact main

/-- Words on the lines L, one for each place in K, with prescribed line weights. -/
def lined {K L : Type} [Fintype K] [Fintype L] (w : L → ℕ) : Finset (K → L → Bool) :=
  univ.filter fun y => ∀ l, ∑ j, (y j l).toNat = w l

lemma ones_eq {K : Type} [Fintype K] (x : K → Bool) : ∑ j, (x j).toNat = #{j | x j = true} := by
  rw [card_filter]; exact sum_congr rfl fun j _ => by cases x j <;> simp

lemma card_lined {K L : Type} [Fintype K] [Fintype L] (w : L → ℕ) :
    #(lined (K := K) w) = ∏ l, (Fintype.card K).choose (w l) := by
  have h : ∀ t, #{x : K → Bool | ∑ j, (x j).toNat = t} = (Fintype.card K).choose t := by
    intro t
    rw [← card_univ, ← card_powersetCard]
    refine card_nbij' (fun x => univ.filter fun i => x i = true) (fun A i => decide (i ∈ A)) ?_ ?_ ?_ ?_
    · intro x hx; simpa [ones_eq, mem_powersetCard] using hx
    · intro A hA; have h := (mem_powersetCard.1 (mem_coe.1 hA)).2; simp [ones_eq, h]
    · intro x _; funext i; simp
    · intro A _; ext i; simp
  rw [← prod_congr rfl fun l _ => h (w l), ← Fintype.card_piFinset]
  refine card_nbij' (fun y l j => y j l) (fun y j l => y l j) ?_ ?_ ?_ ?_
  · intro y hy; simpa [lined, Fintype.mem_piFinset] using hy
  · intro y hy; simpa [lined, Fintype.mem_piFinset] using hy
  · intro _ _; rfl
  · intro _ _; rfl

/-- For lines of fixed weights the number of places with a given property is concentrated. -/
theorem lined_tail {K L : Type} [Fintype K] [Fintype L] (w : L → ℕ) (hw : ∀ l, w l ≤ Fintype.card K)
    (φ : (L → Bool) → ℝ) (φ0 : ∀ x, 0 ≤ φ x) (φ1 : ∀ x, φ x ≤ 1) (k0 : 0 < Fintype.card K) :
    ∃ q : ℝ, ∀ l : ℝ, 0 ≤ l → l ≤ 2 * Fintype.card K →
      (#{y ∈ lined (K := K) w | l < |∑ j, φ (y j) - q|} : ℝ) ≤
        ((Fintype.card K : ℝ) + 1) ^ Fintype.card L *
          (2 * Real.exp (-(l ^ 2 / (4 * Fintype.card K)))) * #(lined (K := K) w) := by
  set k : ℕ := Fintype.card K with hk
  have k0' : (0 : ℝ) < k := by exact_mod_cast k0
  set p : L → ℝ := fun l => w l / k
  have p0 : ∀ l, 0 ≤ p l := fun l => by positivity
  have p1 : ∀ l, 0 ≤ 1 - p l := fun l => by
    have : p l ≤ 1 := by
      simp only [p]; rw [div_le_one k0']; exact_mod_cast hw l
    linarith
  set ν : (L → Bool) → ℝ := fun x => ∏ l, if x l then p l else 1 - p l with hν
  have ν0 : ∀ x, 0 ≤ ν x := fun x => prod_nonneg fun l _ => by split_ifs; exacts [p0 l, p1 l]
  have ν1 : ∑ x, ν x = 1 := by
    simp only [hν]
    rw [← Fintype.prod_sum (fun l (b : Bool) => if b then p l else 1 - p l)]
    refine prod_eq_one fun l _ => ?_
    simp
  set c : ℝ := ∏ l, (p l ^ w l * (1 - p l) ^ (k - w l)) with hc
  have weight : ∀ y ∈ lined (K := K) w, ∏ j, ν (y j) = c := by
    intro y hy
    have hy : ∀ l, ∑ j, (y j l).toNat = w l := by simpa [lined] using hy
    simp only [hν, hc]
    rw [prod_comm]
    refine prod_congr rfl fun l _ => ?_
    rw [prod_ite, prod_const, prod_const]
    have h1 : #{j | y j l = true} = w l := by rw [← hy l, ones_eq (fun j => y j l)]
    have h2 : #{j | ¬ y j l = true} = k - w l := by
      have := card_filter_add_card_filter_not (s := (univ : Finset K)) (fun j => y j l = true)
      rw [card_univ, ← hk] at this; omega
    rw [h1, h2]
  have total : 1 ≤ ((k : ℝ) + 1) ^ Fintype.card L * (#(lined (K := K) w) * c) := by
    rw [card_lined, ← hk, hc]
    push_cast
    rw [← prod_mul_distrib, ← card_univ (α := L), ← prod_const, ← prod_mul_distrib]
    exact prod_induction _ (fun x : ℝ => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl fun l _ => mode_real (hw l) k0
  refine ⟨k * ∑ x, ν x * φ x, fun l l0 l1 => ?_⟩
  have ht := tail (K := K) ν φ ν0 ν1 φ0 φ1 l0 (by rw [← hk]; exact k0) (by rw [← hk]; exact l1)
  rw [← hk] at ht
  set B := {y ∈ lined (K := K) w | l < |∑ j, φ (y j) - k * ∑ x, ν x * φ x|}
  have h1 : (#B : ℝ) * c ≤ 2 * Real.exp (-(l ^ 2 / (4 * k))) := by
    refine le_trans ?_ ht
    rw [← nsmul_eq_mul, ← sum_const, ← sum_congr rfl fun y hy => weight y (mem_filter.1 hy).1]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => prod_nonneg fun j _ => ν0 _
    intro y hy
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2⟩
  calc (#B : ℝ) = #B * 1 := (mul_one _).symm
    _ ≤ #B * (((k : ℝ) + 1) ^ Fintype.card L * (#(lined (K := K) w) * c)) := by gcongr
    _ = ((k : ℝ) + 1) ^ Fintype.card L * (#B * c) * #(lined (K := K) w) := by ring
    _ ≤ _ := by gcongr

end BallsStrip
