module

public import Review.BallsNormalProof.Expand

@[expose] public section

/-! # The normalized score -/

noncomputable section
namespace BallsNormal
open Finset
open scoped Classical

/-- The slope of the best affine approximation. -/
def slope (h : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  bern h p (fun t => (f t - bern h p f) * (t - h * p)) / (h * (p * (1 - p)))

/-- The distance from the affine functions. -/
def tau (h : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  Real.sqrt (bern h p fun t => (f t - bern h p f - slope h p f * (t - h * p)) ^ 2)

/-- The normalized residual g. -/
def res (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (t : ℕ) : ℝ :=
  (f t - bern h p f - slope h p f * (t - h * p)) / tau h p f

variable {h : ℕ} {p : ℝ}

lemma bern_add (F G : ℕ → ℝ) : bern h p (fun t => F t + G t) = bern h p F + bern h p G := by
  unfold bern; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

lemma bern_mul (c : ℝ) (F : ℕ → ℝ) : bern h p (fun t => c * F t) = c * bern h p F := by
  unfold bern; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

lemma bern_one : bern h p (fun _ => 1) = 1 := by
  have := mean_words (S := Fin h) p (fun _ => 1)
  rw [Fintype.card_fin] at this
  rw [← this]; simpa using lam_sum (S := Fin h) p

lemma orthogonal (p0 : 0 < p) (p1 : p < 1) {S : Type} [Fintype S] (A B : Finset S) :
    ∑ x : Finset S, lam p x * (chi p A x * chi p B x) = if A = B then 1 else 0 := by
  have h2 : (Matrix.of fun x A => chi p A x : Matrix (Finset S) (Finset S) ℝ) *
      (Matrix.of fun A y => chi p A y * lam p y) = 1 := by
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    rw [← complete p0 p1 x y]
    exact sum_congr rfl fun A _ => by ring
  have h3 := mul_eq_one_comm.1 h2
  have h4 := congrFun (congrFun h3 A) B
  rw [Matrix.mul_apply, Matrix.one_apply] at h4
  simp only [Matrix.of_apply] at h4
  rw [← h4]; exact sum_congr rfl fun x _ => by ring

lemma bit_gap (p0 : 0 < p) (p1 : p < 1) : (bit p True - bit p False) ^ 2 * (p * (1 - p)) = 1 := by
  have q0 : 0 < 1 - p := by linarith
  have a1 := bit_mean p0 p1
  have a2 := complete (S := Unit) p0 p1 {()} {()}
  have h1 : bit p True ^ 2 = (1 - p) / p := by unfold bit; rw [ite_true]; exact Real.sq_sqrt (by positivity)
  have h2 : bit p False ^ 2 = p / (1 - p) := by unfold bit; rw [ite_false, neg_sq]; exact Real.sq_sqrt (by positivity)
  have h3 : bit p True * p = -((1 - p) * bit p False) := by linarith
  have h4 : bit p True * bit p False = -1 := by
    have : p * (bit p True * bit p False) = p * (-1) := by
      calc _ = (bit p True * p) * bit p False := by ring
        _ = -((1 - p) * bit p False ^ 2) := by rw [h3]; ring
        _ = _ := by rw [h2]; field_simp
    exact mul_left_cancel₀ p0.ne' this
  have : (bit p True - bit p False) ^ 2 = bit p True ^ 2 + bit p False ^ 2 - 2 * (bit p True * bit p False) := by ring
  rw [this, h1, h2, h4]; field_simp; ring

lemma chi_line (p0 : 0 < p) (p1 : p < 1) (x : Finset (Fin h)) :
    ∑ i, chi p {i} x = (bit p True - bit p False) * (#x - h * p) := by
  have z := bit_mean p0 p1
  have : ∀ i, chi p {i} x = bit p False + if i ∈ x then bit p True - bit p False else 0 := by
    intro i; unfold chi; rw [prod_singleton]
    by_cases hi : i ∈ x <;> simp [hi]
  simp only [this]
  rw [sum_add_distrib, ← sum_filter]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e : #{i | i ∈ x} = #x := by congr 1; ext; simp
  rw [e]
  linear_combination (h : ℝ) * z

lemma bern_first (p0 : 0 < p) (p1 : p < 1) : bern h p (fun t => (t : ℝ) - h * p) = 0 := by
  have h1 := mean_words (S := Fin h) p (fun t => (t : ℝ) - h * p)
  rw [Fintype.card_fin] at h1
  have g := bit_gap p0 p1
  have g0 : bit p True - bit p False ≠ 0 := by intro h; rw [h] at g; norm_num at g
  have h2 : (bit p True - bit p False) * bern h p (fun t => (t : ℝ) - h * p) = 0 := by
    rw [← h1, mul_sum]
    calc _ = ∑ x : Finset (Fin h), ∑ i, lam p x * chi p {i} x := by
          refine sum_congr rfl fun x _ => ?_
          rw [← mul_sum, chi_line p0 p1]; ring
      _ = 0 := by
          rw [sum_comm]
          exact sum_eq_zero fun i _ => lam_chi p0 p1 (singleton_nonempty i)
  exact (mul_eq_zero.1 h2).resolve_left g0

lemma bern_second (p0 : 0 < p) (p1 : p < 1) : bern h p (fun t => ((t : ℝ) - h * p) ^ 2) = h * (p * (1 - p)) := by
  have h1 := mean_words (S := Fin h) p (fun t => ((t : ℝ) - h * p) ^ 2)
  rw [Fintype.card_fin] at h1
  have g := bit_gap p0 p1
  have h2 : (bit p True - bit p False) ^ 2 * bern h p (fun t => ((t : ℝ) - h * p) ^ 2) = h := by
    rw [← h1, mul_sum]
    calc _ = ∑ x : Finset (Fin h), ∑ i, ∑ j, lam p x * (chi p {i} x * chi p {j} x) := by
          refine sum_congr rfl fun x _ => ?_
          have := chi_line p0 p1 x
          simp only [← mul_sum, ← sum_mul]
          rw [this]; ring
      _ = ∑ i : Fin h, ∑ j : Fin h, if ({i} : Finset (Fin h)) = {j} then (1 : ℝ) else 0 := by
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun j _ => (orthogonal p0 p1 _ _).trans (by congr)
      _ = h := by simp
  linear_combination (-bern h p (fun t => ((t : ℝ) - h * p) ^ 2)) * g + (p * (1 - p)) * h2

/-- Not affine on 0, ..., h. -/
def Nonaffine (h : ℕ) (f : ℕ → ℝ) : Prop := ¬ ∃ a b : ℝ, ∀ t ≤ h, f t = a + b * t

lemma nonaffine_two {f : ℕ → ℝ} (hf : Nonaffine h f) : 2 ≤ h := by
  by_contra hh
  refine hf ⟨f 0, f 1 - f 0, fun t ht => ?_⟩
  have : t = 0 ∨ t = 1 := by omega
  rcases this with rfl | rfl <;> simp

lemma weight_pos (p0 : 0 < p) (p1 : p < 1) {t : ℕ} (ht : t ≤ h) : 0 < (h.choose t : ℝ) * p ^ t * (1 - p) ^ (h - t) := by
  have : 0 < h.choose t := Nat.choose_pos ht
  have : 0 < 1 - p := by linarith
  positivity

lemma tau_pos (p0 : 0 < p) (p1 : p < 1) {f : ℕ → ℝ} (hf : Nonaffine h f) : 0 < tau h p f := by
  refine Real.sqrt_pos.2 (lt_of_le_of_ne ?_ (Ne.symm ?_))
  · exact sum_nonneg fun t ht => mul_nonneg (weight_pos p0 p1 (by rw [mem_range] at ht; omega)).le (sq_nonneg _)
  · intro h0
    refine hf ⟨bern h p f - slope h p f * (h * p), slope h p f, fun t ht => ?_⟩
    have := (sum_eq_zero_iff_of_nonneg fun t ht =>
      mul_nonneg (weight_pos p0 p1 (by rw [mem_range] at ht; omega)).le (sq_nonneg _)).1 h0 t (mem_range.2 (by omega))
    have := (mul_eq_zero.1 this).resolve_left (weight_pos p0 p1 ht).ne'
    have := pow_eq_zero_iff two_ne_zero |>.1 this
    linarith

lemma res_mean (p0 : 0 < p) (p1 : p < 1) (f : ℕ → ℝ) : bern h p (res h p f) = 0 := by
  have e : res h p f = fun t => (1 / tau h p f) * (f t + ((-bern h p f) * 1 + (-slope h p f) * ((t : ℝ) - h * p))) := by
    funext t; unfold res; ring
  rw [e, bern_mul, bern_add f (fun t => (-bern h p f) * 1 + (-slope h p f) * ((t : ℝ) - h * p)),
    bern_add (fun _ => (-bern h p f) * 1), bern_mul, bern_mul, bern_one, bern_first p0 p1]
  ring

lemma res_bit (p0 : 0 < p) (p1 : p < 1) (h0 : 0 < h) (f : ℕ → ℝ) :
    bern h p (fun t => res h p f t * (t - h * p)) = 0 := by
  have e : (fun t : ℕ => res h p f t * ((t : ℝ) - h * p)) = fun t => (1 / tau h p f) *
      ((f t - bern h p f) * ((t : ℝ) - h * p) + (-slope h p f) * ((t : ℝ) - h * p) ^ 2) := by
    funext t; unfold res; ring
  have q0 : 0 < 1 - p := by linarith
  have h1 : (0 : ℝ) < h := by exact_mod_cast h0
  rw [e, bern_mul, bern_add, bern_mul, bern_second p0 p1]
  unfold slope; field_simp; ring

lemma res_square (p0 : 0 < p) (p1 : p < 1) {f : ℕ → ℝ} (hf : Nonaffine h f) : bern h p (fun t => res h p f t ^ 2) = 1 := by
  have t0 := tau_pos p0 p1 hf
  have e : (fun t : ℕ => res h p f t ^ 2) = fun t => (1 / tau h p f ^ 2) *
      (f t - bern h p f - slope h p f * (t - h * p)) ^ 2 := by
    funext t; unfold res; rw [div_pow]; ring
  have s : tau h p f ^ 2 = bern h p fun t => (f t - bern h p f - slope h p f * (t - h * p)) ^ 2 := by
    refine Real.sq_sqrt (sum_nonneg fun t ht => mul_nonneg (weight_pos p0 p1 (by rw [mem_range] at ht; omega)).le (sq_nonneg _))
  rw [e, bern_mul, ← s]; field_simp

lemma res_bound {η : ℝ} (η0 : 0 < η) (p0 : η ≤ p) (p1 : p ≤ 1 - η) {f : ℕ → ℝ} (hf : Nonaffine h f) {t : ℕ}
    (ht : t ≤ h) : |res h p f t| ≤ (1 / η) ^ h := by
  have pp : 0 < p := by linarith
  have pp1 : p < 1 := by linarith
  have s := res_square pp pp1 hf
  have h1 : (h.choose t : ℝ) * p ^ t * (1 - p) ^ (h - t) * res h p f t ^ 2 ≤ 1 := by
    refine le_trans ?_ s.le
    exact single_le_sum (f := fun t => (h.choose t : ℝ) * p ^ t * (1 - p) ^ (h - t) * res h p f t ^ 2)
      (fun t ht => mul_nonneg (weight_pos pp pp1 (Nat.lt_succ_iff.1 (mem_range.1 ht))).le (sq_nonneg _))
      (mem_range.2 (Nat.lt_succ_of_le ht))
  have h2 : η ^ h ≤ (h.choose t : ℝ) * p ^ t * (1 - p) ^ (h - t) := by
    have c : (1 : ℝ) ≤ h.choose t := by exact_mod_cast Nat.choose_pos ht
    have q : η ≤ 1 - p := by linarith
    calc η ^ h = 1 * η ^ t * η ^ (h - t) := by rw [one_mul, ← pow_add, Nat.add_sub_cancel' ht]
      _ ≤ _ := by gcongr
  have h3 : η ^ h * res h p f t ^ 2 ≤ 1 := (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans h1
  have h4 : 1 ≤ (1 / η) ^ h := one_le_pow₀ (by rw [one_le_div η0]; linarith)
  have h5 : res h p f t ^ 2 ≤ (1 / η) ^ h := by
    rw [one_div, inv_pow, ← one_div, le_div_iff₀ (by positivity)]; linarith
  refine abs_le_of_sq_le_sq ?_ (by linarith)
  exact h5.trans (le_self_pow₀ h4 two_ne_zero)

lemma coef_bound {η : ℝ} (η0 : 0 < η) (p0 : η ≤ p) (p1 : p ≤ 1 - η) {f : ℕ → ℝ} (hf : Nonaffine h f) (j : ℕ) :
    |coef h p (res h p f) j| ≤ (1 / η) ^ h * (1 / η) ^ h := by
  have pp : 0 < p := by linarith
  have pp1 : p < 1 := by linarith
  unfold coef
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ x : Finset (Fin h), lam p x * ((1 / η) ^ h * (1 / η) ^ h) := by
        refine sum_le_sum fun x _ => ?_
        rw [abs_mul, abs_mul, abs_of_pos (lam_pos pp pp1 x), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (lam_pos pp pp1 x).le
        have c := chi_bound η0 p0 p1 (univ.filter fun i : Fin h => i.val < j) x
        rw [Fintype.card_fin] at c
        exact mul_le_mul (res_bound η0 p0 p1 hf (by simpa using card_le_univ x)) c (abs_nonneg _) (by positivity)
    _ = _ := by rw [← sum_mul, lam_sum, one_mul]

end BallsNormal
