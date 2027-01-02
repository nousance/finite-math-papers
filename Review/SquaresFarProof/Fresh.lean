module

public import Review.SquaresFarProof.Slice

@[expose] public section

/-! # One fresh row against many groups -/

noncomputable section
namespace SquaresFar
open Finset SquaresAt
open scoped Classical

variable {n : ℕ}

lemma xi_le {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (b : Bool) : |xi p b| ≤ 1 := by
  unfold xi; split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma xi_sq (p : ℝ) (b : Bool) : xi p b ^ 2 = p * (1 - p) + (1 - 2 * p) * xi p b := by
  unfold xi; split_ifs <;> ring

/-- The centered inner product of two rows. -/
def inn (p : ℝ) (x y : Fin n → Bool) : ℝ := ∑ j, xi p (x j) * xi p (y j)

lemma sum_xi (p : ℝ) (x : Fin n → Bool) : ∑ j, xi p (x j) = ones x - p * n := by
  unfold xi ones
  rw [sum_sub_distrib, card_filter]; push_cast; simp; ring

lemma inn_self {p : ℝ} {y : Fin n → Bool} (h : (ones y : ℝ) = p * n) : inn p y y = p * (1 - p) * n := by
  unfold inn
  have : ∀ j, xi p (y j) * xi p (y j) = p * (1 - p) + (1 - 2 * p) * xi p (y j) := fun j => by rw [← sq, xi_sq]
  simp only [this]
  rw [sum_add_distrib, ← mul_sum univ (fun j => xi p (y j)), sum_xi, h]; simp; ring

/-- The number of disagreements. -/
def ham (x y : Fin n → Bool) : ℕ := #{j | x j ≠ y j}

lemma ham_eq (p : ℝ) (x y : Fin n → Bool) : (ham x y : ℝ) = 2 * (p * (1 - p)) * n + (1 - 2 * p) * (∑ j, xi p (x j) + ∑ j, xi p (y j)) - 2 * inn p x y := by
  unfold ham inn
  rw [card_filter]; push_cast
  have : ∀ j, (if x j ≠ y j then (1 : ℝ) else 0) = 2 * (p * (1 - p)) + (1 - 2 * p) * (xi p (x j) + xi p (y j)) - 2 * (xi p (x j) * xi p (y j)) := by
    intro j; unfold xi; cases x j <;> cases y j <;> simp <;> ring
  simp only [this]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum univ (fun j => xi p (x j) + xi p (y j)), ← mul_sum univ (fun j => xi p (x j) * xi p (y j)), sum_add_distrib]; simp; ring

/-- Chebyshev's inequality for the tilted bits. -/
lemma tilt_cheb {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (W v : Fin n → ℝ) (hW : ∀ j, |W j| ≤ 1) (hv : ∀ j, |v j| ≤ 1) {T : ℝ} (T0 : 0 < T) (P : (Fin n → Bool) → Prop) {dP : DecidablePred P}
    (hP : ∀ x, P x → T ≤ |∑ j, xi p (x j) * v j + p * (1 - p) * ∑ j, W j * v j|) :
    ∑ x : Fin n → Bool, (if P x then wt p x * Lr p W x else 0) ≤ n / T ^ 2 := by
  have h := cheb (n := n) (fun j b => (if b then p else 1 - p) * (1 - W j * xi p b)) (fun j b => xi p b * v j) (fun j => -(p * (1 - p) * (W j * v j)))
    (fun j => by simp [xi]; ring) (fun j b => by
      refine mul_nonneg (by split_ifs <;> linarith) ?_
      have := (abs_le.1 (show |W j * xi p b| ≤ 1 by rw [abs_mul]; exact mul_le_one₀ (hW j) (abs_nonneg _) (xi_le p0 p1 b))).2
      linarith)
    (fun j => by simp [xi]; ring) (fun j => by
      have : xi p true * v j - xi p false * v j = v j := by simp [xi]; ring
      rw [this]; exact hv j) T0 P (dP := dP) (fun x hx => by
        refine (hP x hx).trans (le_of_eq ?_)
        rw [sum_neg_distrib, ← mul_sum, sub_neg_eq_add])
  refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) h
  split_ifs
  · rw [wt_eq, Lr, ← prod_mul_distrib]
  · rfl

lemma Lr_exp {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) {W : Fin n → ℝ} (hW : ∀ j, |W j| ≤ 1 / 2) (x : Fin n → Bool) :
    Lr p W x ≤ Real.exp (-(∑ j, W j * xi p (x j)) - (∑ j, W j ^ 2 * xi p (x j) ^ 2) / 2 + 2 * ∑ j, |W j| ^ 3) := by
  unfold Lr
  rw [sum_div, ← sum_neg_distrib, ← sum_sub_distrib, mul_sum, ← sum_add_distrib, Real.exp_sum]
  refine prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
  all_goals
    obtain ⟨t, ht⟩ : ∃ t, t = W j * xi p (x j) := ⟨_, rfl⟩
    have t1 : |t| ≤ |W j| := by rw [ht, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (xi_le p0 p1 _)
    have t2 : |t| ≤ 1 / 2 := t1.trans (hW j)
    have t3 := (abs_le.1 t2).2
    rw [← ht]
  · linarith
  · have h := Real.abs_log_sub_add_sum_range_le (x := t) (by linarith) 2
    rw [sum_range_succ, sum_range_succ, sum_range_zero] at h
    have h2 : |t| ^ (2 + 1) / (1 - |t|) ≤ 2 * |W j| ^ 3 := by
      rw [div_le_iff₀ (by linarith)]
      have a : |t| ^ 3 ≤ |W j| ^ 3 := pow_le_pow_left₀ (abs_nonneg _) t1 3
      have b : (0 : ℝ) ≤ |W j| ^ 3 := by positivity
      have c : |t| ^ (2 + 1) = |t| ^ 3 := rfl
      rw [c]
      have : |W j| ^ 3 * 1 ≤ |W j| ^ 3 * (2 * (1 - |t|)) := mul_le_mul_of_nonneg_left (by linarith) b
      linarith
    have h3 := (abs_le.1 (h.trans h2)).2
    norm_num at h3
    have e : W j ^ 2 * xi p (x j) ^ 2 = t ^ 2 := by rw [ht]; ring
    rw [e, ← Real.log_le_iff_le_exp (by linarith)]
    linarith

section group
variable {b : ℕ} (p : ℝ) (y : Fin b → Fin n → Bool)

/-- The sum of the centered rows of a group. -/
def V (j : Fin n) : ℝ := ∑ i, xi p (y i j)

lemma V_le {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (y : Fin b → Fin n → Bool) (j : Fin n) : |V p y j| ≤ b := by
  unfold V
  calc _ ≤ ∑ i, |xi p (y i j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin b, (1 : ℝ) := sum_le_sum fun i _ => xi_le p0 p1 _
    _ = b := by simp

lemma V_inn (x : Fin n → Bool) : ∑ j, xi p (x j) * V p y j = ∑ i, inn p x (y i) := by
  unfold V inn; simp only [mul_sum]; exact sum_comm

lemma V_V (y' : Fin b → Fin n → Bool) : ∑ j, V p y j * V p y' j = ∑ i, ∑ i', inn p (y i) (y' i') := by
  calc _ = ∑ j, ∑ i, xi p (y i j) * V p y' j := sum_congr rfl fun j _ => by conv_lhs => rw [V, sum_mul]
    _ = ∑ i, ∑ j, xi p (y i j) * V p y' j := sum_comm
    _ = _ := sum_congr rfl fun i _ => V_inn p y' (y i)

/-- The row x is where the tilt puts it. -/
def Hit (c w ν : ℝ) (x : Fin n → Bool) : Prop :=
  (∀ i, |inn p x (y i) + c| ≤ w) ∧ |∑ j, xi p (x j)| ≤ w ∧ |∑ j, V p y j ^ 2 * xi p (x j)| ≤ ν

end group

/-- The likelihood of a hit. -/
lemma hit_Lr {b : ℕ} {p lam c w ν ρ : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (l0 : 0 ≤ lam) (hl : lam * b ≤ 1 / 2) {y : Fin b → Fin n → Bool} (wy : ∀ i, (ones (y i) : ℝ) = p * n)
    (r0 : 0 ≤ ρ) (corr : ∀ i i', i ≠ i' → |inn p (y i) (y i')| ≤ ρ) {x : Fin n → Bool} (h : Hit p y c w ν x) :
    Lr p (fun j => lam * V p y j) x ≤ Real.exp (lam * b * (c + w) - lam ^ 2 / 2 * (p * (1 - p) * (b * (p * (1 - p) * n) - b * b * ρ) - ν) + 2 * (n * (lam * b) ^ 3)) := by
  have s0 : 0 ≤ p * (1 - p) := mul_nonneg p0 (by linarith)
  have Vb := V_le p0 p1 y
  have aW : ∀ j, |lam * V p y j| ≤ lam * b := fun j => by rw [abs_mul, abs_of_nonneg l0]; exact mul_le_mul_of_nonneg_left (Vb j) l0
  refine (Lr_exp p0 p1 (fun j => (aW j).trans hl) x).trans (Real.exp_le_exp.2 ?_)
  obtain ⟨h1, -, h3⟩ := h
  have a1 : -(∑ j, lam * V p y j * xi p (x j)) ≤ lam * b * (c + w) := by
    have e : ∑ j, lam * V p y j * xi p (x j) = lam * ∑ i, inn p x (y i) := by
      rw [← V_inn, mul_sum]; exact sum_congr rfl fun j _ => by ring
    have : ∑ _i : Fin b, (-(c + w)) ≤ ∑ i, inn p x (y i) := sum_le_sum fun i _ => by linarith [(abs_le.1 (h1 i)).1]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [e]; nlinarith
  have a2 : p * (1 - p) * (b * (p * (1 - p) * n) - b * b * ρ) - ν ≤ ∑ j, V p y j ^ 2 * xi p (x j) ^ 2 := by
    have e : ∑ j, V p y j ^ 2 * xi p (x j) ^ 2 = p * (1 - p) * ∑ j, V p y j * V p y j + (1 - 2 * p) * ∑ j, V p y j ^ 2 * xi p (x j) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by rw [xi_sq]; ring
    have v : b * (p * (1 - p) * n) - b * b * ρ ≤ ∑ j, V p y j * V p y j := by
      rw [V_V]
      have : ∀ i, p * (1 - p) * n - b * ρ ≤ ∑ i', inn p (y i) (y i') := by
        intro i
        rw [← add_sum_erase _ _ (mem_univ i), inn_self (wy i)]
        have : -(b * ρ) ≤ ∑ i' ∈ univ.erase i, inn p (y i) (y i') := by
          calc -(b * ρ) ≤ ∑ _i' ∈ (univ : Finset (Fin b)).erase i, -ρ := by
                rw [sum_const, nsmul_eq_mul]
                have : (#((univ : Finset (Fin b)).erase i) : ℝ) ≤ b := by exact_mod_cast (card_le_univ _).trans (by simp)
                nlinarith
            _ ≤ _ := sum_le_sum fun i' hi => (abs_le.1 (corr i i' (ne_of_mem_erase hi).symm)).1
        linarith
      calc _ = ∑ _i : Fin b, (p * (1 - p) * n - b * ρ) := by simp; ring
        _ ≤ _ := sum_le_sum fun i _ => this i
    have t : -ν ≤ (1 - 2 * p) * ∑ j, V p y j ^ 2 * xi p (x j) := by
      have : |(1 - 2 * p) * ∑ j, V p y j ^ 2 * xi p (x j)| ≤ ν := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith)).trans h3
      exact (abs_le.1 this).1
    rw [e]
    have := mul_le_mul_of_nonneg_left v s0
    linarith
  have a3 : ∑ j, |lam * V p y j| ^ 3 ≤ n * (lam * b) ^ 3 := by
    calc _ ≤ ∑ _j : Fin n, (lam * b) ^ 3 := sum_le_sum fun j _ => pow_le_pow_left₀ (abs_nonneg _) (aW j) 3
      _ = _ := by simp
  have e2 : ∑ j, (lam * V p y j) ^ 2 * xi p (x j) ^ 2 = lam ^ 2 * ∑ j, V p y j ^ 2 * xi p (x j) ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [e2]
  have := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ lam ^ 2 / 2)
  linarith

/-- A miss is rare under the tilt. -/
lemma miss {b : ℕ} {p lam c w ν ρ : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (l0 : 0 ≤ lam) (hl : lam * b ≤ 1) {y : Fin b → Fin n → Bool} (wy : ∀ i, (ones (y i) : ℝ) = p * n)
    (r0 : 0 ≤ ρ) (corr : ∀ i i', i ≠ i' → |inn p (y i) (y i')| ≤ ρ) (w0 : 0 < w) (ν0 : 0 < ν) (b0 : 0 < b)
    (hc : c = lam * (p * (1 - p)) * (p * (1 - p) * n)) (h1 : lam * (p * (1 - p)) * (b * ρ) ≤ w / 2) (h2 : lam * b ^ 3 * n ≤ ν / 2) :
    ∑ x : Fin n → Bool, (if ¬ Hit p y c w ν x then wt p x * Lr p (fun j => lam * V p y j) x else 0) ≤ (b + 1) * (n / (w / 2) ^ 2) + n / (ν / (2 * b ^ 2)) ^ 2 := by
  have s0 : 0 ≤ p * (1 - p) := mul_nonneg p0 (by linarith)
  have br : (1 : ℝ) ≤ b := by exact_mod_cast b0
  have bp : (0 : ℝ) < b := by linarith
  have Vb := V_le p0 p1 y
  let W : Fin n → ℝ := fun j => lam * V p y j
  have aW : ∀ j, |W j| ≤ 1 := fun j => by
    show |lam * V p y j| ≤ 1
    rw [abs_mul, abs_of_nonneg l0]; exact (mul_le_mul_of_nonneg_left (Vb j) l0).trans hl
  have t0 : ∀ x : Fin n → Bool, 0 ≤ wt p x * Lr p W x := fun x => mul_nonneg (wt_nonneg p0 p1 x) (Lr_nonneg p0 p1 aW x)
  -- the inner products
  have c1 : ∀ i, ∑ x : Fin n → Bool, (if ¬ |inn p x (y i) + c| ≤ w then wt p x * Lr p W x else 0) ≤ n / (w / 2) ^ 2 := by
    intro i
    refine tilt_cheb p0 p1 W (fun j => xi p (y i j)) aW (fun j => xi_le p0 p1 _) (half_pos w0) _ fun x hx => ?_
    have m : |p * (1 - p) * ∑ j, W j * xi p (y i j) - c| ≤ w / 2 := by
      have e : ∑ j, W j * xi p (y i j) = lam * ∑ i', inn p (y i) (y i') := by
        rw [← V_inn, mul_sum]; exact sum_congr rfl fun j _ => by simp only [W]; ring
      rw [e, ← add_sum_erase _ _ (mem_univ i), inn_self (wy i), hc]
      have : |∑ i' ∈ univ.erase i, inn p (y i) (y i')| ≤ b * ρ := by
        calc _ ≤ ∑ i' ∈ univ.erase i, |inn p (y i) (y i')| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i' ∈ (univ : Finset (Fin b)).erase i, ρ := sum_le_sum fun i' hi => corr i i' (ne_of_mem_erase hi).symm
          _ ≤ _ := by
              rw [sum_const, nsmul_eq_mul]
              have : (#((univ : Finset (Fin b)).erase i) : ℝ) ≤ b := by exact_mod_cast (card_le_univ _).trans (by simp)
              gcongr
      calc _ = |lam * (p * (1 - p)) * ∑ i' ∈ univ.erase i, inn p (y i) (y i')| := by congr 1; ring
        _ = lam * (p * (1 - p)) * |∑ i' ∈ univ.erase i, inn p (y i) (y i')| := by rw [abs_mul, abs_of_nonneg (mul_nonneg l0 s0)]
        _ ≤ lam * (p * (1 - p)) * (b * ρ) := by have := mul_nonneg l0 s0; gcongr
        _ ≤ _ := h1
    rw [not_le] at hx
    have tri := abs_sub_abs_le_abs_sub (inn p x (y i) + c) (-(p * (1 - p) * ∑ j, W j * xi p (y i j) - c))
    rw [abs_neg, sub_neg_eq_add] at tri
    have e : inn p x (y i) + c + (p * (1 - p) * ∑ j, W j * xi p (y i j) - c) = ∑ j, xi p (x j) * xi p (y i j) + p * (1 - p) * ∑ j, W j * xi p (y i j) := by unfold inn; ring
    rw [e] at tri
    linarith
  have c2 : ∑ x : Fin n → Bool, (if ¬ |∑ j, xi p (x j)| ≤ w then wt p x * Lr p W x else 0) ≤ n / (w / 2) ^ 2 := by
    refine tilt_cheb p0 p1 W (fun _ => 1) aW (fun j => by simp) (half_pos w0) _ fun x hx => ?_
    have m : ∑ j, W j * 1 = 0 := by
      simp only [W, mul_one]
      rw [← mul_sum]
      have : ∑ j, V p y j = 0 := by
        unfold V; rw [sum_comm]; exact sum_eq_zero fun i _ => by rw [sum_xi, wy, sub_self]
      rw [this, mul_zero]
    rw [m, mul_zero, add_zero]
    simp only [mul_one]
    rw [not_le] at hx; linarith
  have c3 : ∑ x : Fin n → Bool, (if ¬ |∑ j, V p y j ^ 2 * xi p (x j)| ≤ ν then wt p x * Lr p W x else 0) ≤ n / (ν / (2 * b ^ 2)) ^ 2 := by
    refine tilt_cheb p0 p1 W (fun j => V p y j ^ 2 / b ^ 2) aW (fun j => ?_) (show (0 : ℝ) < ν / (2 * b ^ 2) by positivity) _ fun x hx => ?_
    · rw [abs_of_nonneg (by positivity), div_le_one (by positivity), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Vb j) 2
    have m : |p * (1 - p) * ∑ j, W j * V p y j ^ 2| ≤ ν / 2 := by
      refine le_trans ?_ h2
      rw [abs_mul, abs_of_nonneg s0]
      have : |∑ j, W j * V p y j ^ 2| ≤ lam * b ^ 3 * n := by
        calc _ ≤ ∑ j, |W j * V p y j ^ 2| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin n, lam * b ^ 3 := sum_le_sum fun j _ => by
              simp only [W]
              rw [abs_mul, abs_mul, abs_of_nonneg l0, abs_pow]
              calc _ = lam * |V p y j| ^ 3 := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (Vb j) 3) l0
          _ = _ := by simp; ring
      have s1 : p * (1 - p) ≤ 1 := by nlinarith
      exact (mul_le_of_le_one_left (abs_nonneg _) s1).trans this
    have e : ∑ j, xi p (x j) * (V p y j ^ 2 / b ^ 2) + p * (1 - p) * ∑ j, W j * (V p y j ^ 2 / b ^ 2) = (∑ j, V p y j ^ 2 * xi p (x j) + p * (1 - p) * ∑ j, W j * V p y j ^ 2) / b ^ 2 := by
      have e1 : ∑ j, xi p (x j) * (V p y j ^ 2 / b ^ 2) = (∑ j, V p y j ^ 2 * xi p (x j)) / b ^ 2 := by rw [sum_div]; exact sum_congr rfl fun j _ => by ring
      have e2 : ∑ j, W j * (V p y j ^ 2 / b ^ 2) = (∑ j, W j * V p y j ^ 2) / b ^ 2 := by rw [sum_div]; exact sum_congr rfl fun j _ => by ring
      rw [e1, e2]; ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < b ^ 2), le_div_iff₀ (by positivity)]
    rw [not_le] at hx
    have tri := abs_sub_abs_le_abs_sub (∑ j, V p y j ^ 2 * xi p (x j)) (-(p * (1 - p) * ∑ j, W j * V p y j ^ 2))
    rw [abs_neg, sub_neg_eq_add] at tri
    have : ν / (2 * b ^ 2) * (b : ℝ) ^ 2 = ν / 2 := by field_simp
    linarith
  calc _ ≤ ∑ x : Fin n → Bool, (∑ i, (if ¬ |inn p x (y i) + c| ≤ w then wt p x * Lr p W x else 0) + (if ¬ |∑ j, xi p (x j)| ≤ w then wt p x * Lr p W x else 0) +
        (if ¬ |∑ j, V p y j ^ 2 * xi p (x j)| ≤ ν then wt p x * Lr p W x else 0)) := by
        refine sum_le_sum fun x _ => ?_
        have ps : ∀ i, 0 ≤ (if ¬ |inn p x (y i) + c| ≤ w then wt p x * Lr p W x else 0) := fun i => by split_ifs; exacts [le_rfl, t0 x]
        have p2 : 0 ≤ (if ¬ |∑ j, xi p (x j)| ≤ w then wt p x * Lr p W x else 0) := by split_ifs; exacts [le_rfl, t0 x]
        have p3 : 0 ≤ (if ¬ |∑ j, V p y j ^ 2 * xi p (x j)| ≤ ν then wt p x * Lr p W x else 0) := by split_ifs; exacts [le_rfl, t0 x]
        have pss := sum_nonneg fun i (_ : i ∈ (univ : Finset (Fin b))) => ps i
        by_cases q2 : |∑ j, xi p (x j)| ≤ w
        swap
        · rw [ite_eq_left q2]; rw [ite_eq_left q2] at p2
          split_ifs at p3 ⊢ <;> linarith [t0 x]
        by_cases q3 : |∑ j, V p y j ^ 2 * xi p (x j)| ≤ ν
        swap
        · rw [ite_eq_left q3]
          split_ifs at p2 ⊢ <;> linarith [t0 x]
        by_cases q1 : ∀ i, |inn p x (y i) + c| ≤ w
        · have : Hit p y c w ν x := ⟨q1, q2, q3⟩
          rw [ite_eq_right (not_not.2 this)]; linarith
        · push Not at q1
          obtain ⟨i, hi⟩ := q1
          have := single_le_sum (fun i _ => ps i) (mem_univ i)
          rw [ite_eq_left (not_le.2 hi)] at this
          split_ifs at p2 p3 ⊢ <;> linarith [t0 x]
    _ ≤ (∑ _i : Fin b, (n / (w / 2) ^ 2 : ℝ)) + n / (w / 2) ^ 2 + n / (ν / (2 * b ^ 2)) ^ 2 := by
        rw [sum_add_distrib, sum_add_distrib, sum_comm]
        exact add_le_add (add_le_add (sum_le_sum fun i _ => c1 i) c2) c3
    _ = _ := by simp; ring

end SquaresFar
