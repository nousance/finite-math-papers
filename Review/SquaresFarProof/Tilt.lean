module

public import Review.SquaresAtomsProof.Split

@[expose] public section

/-! # Tilted rows: product weights and Chebyshev's inequality -/

noncomputable section
namespace SquaresFar
open Finset SquaresAt
open scoped Classical

variable {n : ℕ}

lemma sum_prod (g : Fin n → Bool → ℝ) : ∑ x : Fin n → Bool, ∏ j, g j (x j) = ∏ j, (g j true + g j false) := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset Bool)) g
  simp only [Fintype.sum_bool, Fintype.piFinset_univ] at h
  exact h.symm

/-- The second moment of a sum of centered independent terms. -/
lemma second (q g : Fin n → Bool → ℝ) (hq : ∀ j, q j true + q j false = 1) (hg : ∀ j, q j true * g j true + q j false * g j false = 0) :
    ∑ x : Fin n → Bool, (∏ j, q j (x j)) * (∑ j, g j (x j)) ^ 2 = ∑ j, (q j true * g j true ^ 2 + q j false * g j false ^ 2) := by
  have pull : ∀ (x : Fin n → Bool) (k : Fin n), g k (x k) = ∏ i, (if i = k then g i (x i) else 1) := by intro x k; simp
  have e : ∀ j k, ∑ x : Fin n → Bool, (∏ i, q i (x i)) * (g j (x j) * g k (x k)) = if j = k then q j true * g j true ^ 2 + q j false * g j false ^ 2 else 0 := by
    intro j k
    have h1 : ∀ x : Fin n → Bool, (∏ i, q i (x i)) * (g j (x j) * g k (x k)) = ∏ i, (q i (x i) * ((if i = j then g i (x i) else 1) * (if i = k then g i (x i) else 1))) := by
      intro x
      rw [pull x j, pull x k, ← prod_mul_distrib, ← prod_mul_distrib]
    simp only [h1]
    rw [sum_prod fun i b => q i b * ((if i = j then g i b else 1) * (if i = k then g i b else 1))]
    split_ifs with h
    · subst h
      rw [prod_eq_single j]
      · simp; ring
      · intro i _ hi; simp [hi, hq]
      · simp
    · apply prod_eq_zero (mem_univ j)
      simp [h, hg]
  simp only [sq, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp only [e]
  simp [sq]

/-- Chebyshev's inequality. -/
lemma cheb (q c : Fin n → Bool → ℝ) (m : Fin n → ℝ) (hq : ∀ j, q j true + q j false = 1) (q0 : ∀ j b, 0 ≤ q j b)
    (hm : ∀ j, q j true * c j true + q j false * c j false = m j) (hc : ∀ j, |c j true - c j false| ≤ 1) {T : ℝ} (T0 : 0 < T) (P : (Fin n → Bool) → Prop) {dP : DecidablePred P}
    (hP : ∀ x, P x → T ≤ |∑ j, c j (x j) - ∑ j, m j|) :
    ∑ x : Fin n → Bool, (if P x then ∏ j, q j (x j) else 0) ≤ n / T ^ 2 := by
  have h := second q (fun j b => c j b - m j) hq (fun j => by
    have := hm j; have := hq j
    calc _ = (q j true * c j true + q j false * c j false) - m j * (q j true + q j false) := by ring
      _ = 0 := by rw [hm, hq]; ring)
  have v : ∀ j, q j true * (c j true - m j) ^ 2 + q j false * (c j false - m j) ^ 2 ≤ 1 := by
    intro j
    have a := hq j
    have a0 := q0 j true
    have a1 := q0 j false
    have d1 : c j true - m j = q j false * (c j true - c j false) := by rw [← hm j]; linear_combination -(c j true) * a
    have d2 : c j false - m j = - (q j true * (c j true - c j false)) := by rw [← hm j]; linear_combination -(c j false) * a
    have d3 : (c j true - c j false) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hc j)
    rw [d1, d2]
    have e : q j false = 1 - q j true := by linarith
    rw [e]
    have : q j true * (1 - q j true) ≤ 1 := by nlinarith
    have : 0 ≤ q j true * (1 - q j true) := mul_nonneg a0 (by linarith)
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  calc _ = ∑ x : Fin n → Bool, (if P x then ∏ j, q j (x j) else 0) * T ^ 2 := by rw [sum_mul]
    _ ≤ ∑ x : Fin n → Bool, (∏ j, q j (x j)) * (∑ j, (c j (x j) - m j)) ^ 2 := by
        refine sum_le_sum fun x _ => ?_
        have pr : 0 ≤ ∏ j, q j (x j) := prod_nonneg fun j _ => q0 j _
        split_ifs with hx
        · refine mul_le_mul_of_nonneg_left ?_ pr
          rw [sum_sub_distrib, ← sq_abs (∑ j, c j (x j) - _)]
          exact pow_le_pow_left₀ T0.le (hP x hx) 2
        · rw [zero_mul]; positivity
    _ = _ := h
    _ ≤ ∑ _j : Fin n, (1 : ℝ) := sum_le_sum fun j _ => v j
    _ = n := by simp

def xi (p : ℝ) (b : Bool) : ℝ := (if b then 1 else 0) - p

/-- The likelihood ratio of the tilt by W. -/
def Lr (p : ℝ) (W : Fin n → ℝ) (x : Fin n → Bool) : ℝ := ∏ j, (1 - W j * xi p (x j))

lemma wt_eq (p : ℝ) (x : Fin n → Bool) : wt p x = ∏ j, (if x j then p else 1 - p) := rfl

lemma Lr_nonneg {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) {W : Fin n → ℝ} (hW : ∀ j, |W j| ≤ 1) (x : Fin n → Bool) : 0 ≤ Lr p W x := by
  refine prod_nonneg fun j _ => ?_
  have h1 : |xi p (x j)| ≤ 1 := by unfold xi; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have := (abs_le.1 (show |W j * xi p (x j)| ≤ 1 by rw [abs_mul]; exact mul_le_one₀ (hW j) (abs_nonneg _) h1)).2
  linarith

lemma Lr_one (p : ℝ) (W : Fin n → ℝ) : ∑ x : Fin n → Bool, wt p x * Lr p W x = 1 := by
  simp only [wt_eq, Lr, ← prod_mul_distrib]
  rw [sum_prod fun j b => (if b then p else 1 - p) * (1 - W j * xi p b)]
  refine prod_eq_one fun j _ => ?_
  simp [xi]; ring

lemma Lr_two {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) {W W' : Fin n → ℝ} (hW : ∀ j, |W j| ≤ 1) (hW' : ∀ j, |W' j| ≤ 1) :
    ∑ x : Fin n → Bool, wt p x * (Lr p W x * Lr p W' x) ≤ Real.exp (p * (1 - p) * ∑ j, W j * W' j) := by
  simp only [wt_eq, Lr, ← prod_mul_distrib]
  rw [sum_prod fun j b => (if b then p else 1 - p) * ((1 - W j * xi p b) * (1 - W' j * xi p b)), mul_sum, Real.exp_sum]
  have e : ∀ j, (if true then p else 1 - p) * ((1 - W j * xi p true) * (1 - W' j * xi p true)) + (if false = true then p else 1 - p) * ((1 - W j * xi p false) * (1 - W' j * xi p false)) = 1 + p * (1 - p) * (W j * W' j) := by
    intro j; simp [xi]; ring
  refine prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
  · have h1 : p * (1 - p) ≤ 1 := by nlinarith
    have h2 : 0 ≤ p * (1 - p) := mul_nonneg p0 (by linarith)
    have h3 : |p * (1 - p) * (W j * W' j)| ≤ 1 := by
      rw [abs_mul (p * (1 - p)), abs_mul (W j), abs_of_nonneg h2]
      exact mul_le_one₀ h1 (by positivity) (mul_le_one₀ (hW j) (abs_nonneg _) (hW' j))
    have := (abs_le.1 h3).1
    have := e j
    simp only at this ⊢
    linarith
  · have := e j
    simp only at this ⊢
    rw [this, add_comm]
    exact Real.add_one_le_exp _

/-- The second moment argument: most rows see their share of the groups. -/
theorem share {G : Type} [Fintype G] {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (W : G → Fin n → ℝ) (hW : ∀ g j, |W g j| ≤ 1) (A : G → (Fin n → Bool) → Prop)
    {δ Λ K : ℝ} (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) (Λ0 : 0 < Λ) (hG : 0 < Fintype.card G)
    (h1 : ∀ g, ∑ x : Fin n → Bool, (if ¬ A g x then wt p x * Lr p (W g) x else 0) ≤ δ) (h2 : ∀ g x, A g x → Lr p (W g) x ≤ Λ)
    (h3 : ∀ g, (#{g' | ¬ p * (1 - p) * ∑ j, W g j * W g' j ≤ δ} : ℝ) ≤ K) (h4 : K * Λ ≤ δ * Fintype.card G) :
    ∑ x : Fin n → Bool, (if (#{g | A g x} : ℝ) < Fintype.card G / (2 * Λ) then wt p x else 0) ≤ 20 * δ := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Fintype.card G := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; exact_mod_cast hG
  rw [← hM] at h4 ⊢
  let y : G → (Fin n → Bool) → ℝ := fun g x => if A g x then Lr p (W g) x else 0
  have L0 : ∀ g x, 0 ≤ Lr p (W g) x := fun g x => Lr_nonneg p0 p1 (hW g) x
  have y0 : ∀ g x, 0 ≤ y g x := fun g x => by simp only [y]; split_ifs; exacts [L0 g x, le_rfl]
  have y1 : ∀ g x, y g x ≤ Lr p (W g) x := fun g x => by simp only [y]; split_ifs; exacts [le_rfl, L0 g x]
  have w0 : ∀ x : Fin n → Bool, 0 ≤ wt p x := wt_nonneg p0 p1
  have yΛ : ∀ g x, y g x ≤ Λ := fun g x => by simp only [y]; split_ifs with h; exacts [h2 g x h, Λ0.le]
  have m1 : ∀ g, 1 - δ ≤ ∑ x, wt p x * y g x := by
    intro g
    have : ∑ x, wt p x * y g x + ∑ x : Fin n → Bool, (if ¬ A g x then wt p x * Lr p (W g) x else 0) = 1 := by
      rw [← Lr_one p (W g), ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      simp only [y]; by_cases h : A g x <;> simp [h]
    linarith [h1 g]
  have tot : ∑ x : Fin n → Bool, wt p x = 1 := by
    have := Lr_one (n := n) p (fun _ => 0)
    simpa [Lr] using this
  have m2 : ∀ g g', ∑ x, wt p x * (y g x * y g' x) ≤ (1 + 2 * δ) + if ¬ p * (1 - p) * ∑ j, W g j * W g' j ≤ δ then Λ else 0 := by
    intro g g'
    split_ifs with h
    · rw [add_zero]
      calc _ ≤ ∑ x, wt p x * (Lr p (W g) x * Lr p (W g') x) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (mul_le_mul (y1 g x) (y1 g' x) (y0 g' x) (L0 g x)) (w0 x)
        _ ≤ _ := Lr_two p0 p1 (hW g) (hW g')
        _ ≤ Real.exp δ := Real.exp_le_exp.2 h
        _ ≤ 1 + 2 * δ := by
            have := Real.abs_exp_sub_one_le (x := δ) (by rw [abs_of_nonneg δ0]; exact δ1)
            rw [abs_of_nonneg δ0] at this
            linarith [(abs_le.1 this).2]
    · calc _ ≤ ∑ x, wt p x * (Λ * Lr p (W g') x) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (mul_le_mul (yΛ g x) (y1 g' x) (y0 g' x) Λ0.le) (w0 x)
        _ = Λ * ∑ x, wt p x * Lr p (W g') x := by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
        _ = Λ := by rw [Lr_one, mul_one]
        _ ≤ _ := by linarith
  let Y : (Fin n → Bool) → ℝ := fun x => ∑ g, y g x
  have E1 : M * (1 - δ) ≤ ∑ x, wt p x * Y x := by
    calc _ = ∑ _g : G, (1 - δ) := by rw [sum_const, card_univ, nsmul_eq_mul, hM]
      _ ≤ ∑ g, ∑ x, wt p x * y g x := sum_le_sum fun g _ => m1 g
      _ = _ := by rw [sum_comm]; exact sum_congr rfl fun x _ => by simp only [Y, mul_sum]
  have E2 : ∑ x, wt p x * (Y x) ^ 2 ≤ M * (M * (1 + 2 * δ) + K * Λ) := by
    calc _ = ∑ g, ∑ g', ∑ x, wt p x * (y g x * y g' x) := by
          have : ∀ x, wt p x * (Y x) ^ 2 = ∑ g, ∑ g', wt p x * (y g x * y g' x) := fun x => by
            simp only [Y, sq]; rw [sum_mul_sum, mul_sum]; exact sum_congr rfl fun g _ => mul_sum _ _ _
          simp only [this]
          rw [sum_comm]; exact sum_congr rfl fun g _ => sum_comm
      _ ≤ ∑ g, ∑ g', ((1 + 2 * δ) + if ¬ p * (1 - p) * ∑ j, W g j * W g' j ≤ δ then Λ else 0) := sum_le_sum fun g _ => sum_le_sum fun g' _ => m2 g g'
      _ ≤ ∑ _g : G, (M * (1 + 2 * δ) + K * Λ) := by
          refine sum_le_sum fun g _ => ?_
          rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← hM, ← sum_filter, sum_const, nsmul_eq_mul]
          have := h3 g
          gcongr
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, hM]
  have E3 : ∑ x, wt p x * (M - Y x) ^ 2 ≤ 5 * δ * M ^ 2 := by
    calc _ = M ^ 2 * ∑ x : Fin n → Bool, wt p x - 2 * M * ∑ x, wt p x * Y x + ∑ x, wt p x * (Y x) ^ 2 := by
          rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
      _ ≤ M ^ 2 * 1 - 2 * M * (M * (1 - δ)) + M * (M * (1 + 2 * δ) + δ * M) := by
          rw [tot]
          have : M * (M * (1 + 2 * δ) + K * Λ) ≤ M * (M * (1 + 2 * δ) + δ * M) := by gcongr
          have : 2 * M * (M * (1 - δ)) ≤ 2 * M * ∑ x, wt p x * Y x := by gcongr
          linarith
      _ = _ := by ring
  have bad : ∑ x : Fin n → Bool, (if (#{g | A g x} : ℝ) < M / (2 * Λ) then wt p x else 0) * (M ^ 2 / 4) ≤ ∑ x, wt p x * (M - Y x) ^ 2 := by
    refine sum_le_sum fun x _ => ?_
    split_ifs with h
    · refine mul_le_mul_of_nonneg_left ?_ (w0 x)
      have a : Y x ≤ #{g | A g x} * Λ := by
        calc Y x = ∑ g ∈ univ.filter (fun g => A g x), Lr p (W g) x := by simp only [Y, y]; rw [sum_filter]
          _ ≤ ∑ _g ∈ univ.filter (fun g => A g x), Λ := sum_le_sum fun g hg => h2 g x (mem_filter.1 hg).2
          _ = _ := by rw [sum_const, nsmul_eq_mul]
      rw [lt_div_iff₀ (by positivity)] at h
      nlinarith
    · rw [zero_mul]; exact mul_nonneg (w0 x) (sq_nonneg _)
  rw [← sum_mul] at bad
  have := bad.trans E3
  have M2 : 0 < M ^ 2 := by positivity
  refine le_of_mul_le_mul_right (a := M ^ 2) ?_ M2
  linarith

end SquaresFar
