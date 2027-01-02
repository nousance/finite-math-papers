module

public import Review.LawSplitProof.Rare

/-! The two terms of Section 22.1 as expected numbers of equal rows, the decay
of the probability, and the coefficients of Proposition 22.1. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Split

open Finset Filter Topology JSS.Moving Matrix
open scoped Classical

variable {T : Type*} {l : Filter T} {k : ℕ} {ι : Type} [Fintype ι]

theorem scale_pow (hk : 2 ≤ k) {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (-((2 + 2/k) * Real.log m))^k = ((m : ℝ)^(2*k+2))⁻¹ := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [← Real.exp_natCast_mul,← Real.exp_log (pow_pos hm0 (2*k+2)),← Real.exp_neg,Real.log_pow]
  congr 1
  push_cast
  field_simp

/-- The scaled probability of equal rows. -/
theorem equal_rows (ha : 2 ≤ Fintype.card ι) (hk : 2 ≤ k)
    {m n : T → ℕ} (hm : Tendsto m l atTop) (hmn : ∀ᶠ s in l, m s < n s) {v : T → ι → ℝ}
    (hv : ∀ s, ∑ x, v s x = 0) (hw : ∀ s x, 0 ≤ 1/(Fintype.card ι : ℝ) + v s x) {t : ℝ}
    (ht : Tendsto (fun s => n s * Fintype.card ι * ∑ x, v s x^2 - 2/k * Real.log (m s)) l (𝓝 t))
    {j : ℕ} (hj : 1 ≤ j) (hjk : j = 1 ∨ j = k) :
    Tendsto (fun s => (m s : ℝ)^(j+1) * Real.exp (-((2 + 2/k) * Real.log (m s)))^j *
      ((Fintype.card ι : ℝ)^j * ∑ x, (1/(Fintype.card ι : ℝ) + v s x)^(j+1))^(n s)) l
      (𝓝 (Real.exp (((j+1).choose 2 : ℝ) * t))) := by
  let b : ι → ℚ := fun x => (Fintype.equivFin ι x).val + 1
  have hb : Function.Injective b := fun x y h => by
    apply (Fintype.equivFin ι).injective
    apply Fin.ext
    have : ((Fintype.equivFin ι x).val : ℚ) = (Fintype.equivFin ι y).val := by
      simpa [b] using h
    exact_mod_cast this
  have h0 (x : ι) : b x ≠ 0 := by
    have : (0:ℚ) < (Fintype.equivFin ι x).val + 1 := by positivity
    exact this.ne'
  have near := bias_near hb h0 ha hk hm hmn hv hw ht
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let one : ratios b := ⟨1,by
    obtain ⟨x⟩ := hne
    exact mem_ratios.mpr ⟨x,x,h0 x,h0 x,div_self (h0 x)⟩⟩
  have hsym : ∀ i : Fin j, Sym b id ((fun _ => one : Fin j → ratios b) i : ℚ) := fun _ x => ⟨x,by simp [one]⟩
  have h1 := near.sym_growth hj hsym
  have h2 := bias_term hk hm (τ := fun s => n s * Fintype.card ι * ∑ x, v s x^2) ht hj
    (by rcases hjk with h | h <;> omega)
  rw [ite_eq_left hjk] at h2
  have h3 := h2.mul h1
  rw [mul_one] at h3
  apply h3.congr
  intro s
  have hs (i : Fin (j+1)) (x : ι) : shift b id (fun _ => one : Fin j → ratios b) (v s) i x = v s x := by
    have h1 : (Fin.cons 1 (fun _ => (one : ℚ)) : Fin (j+1) → ℚ) i = 1 := by
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simp [one]
    unfold shift
    rw [h1,one_mul]
    exact JSS.Proper.atom_letter (a := fun x => b (id x)) hb x
  have hp : pattern b (fun x => 1/(Fintype.card ι : ℝ) + v s x) (fun _ : Fin j => one) =
      ∑ x, (1/(Fintype.card ι : ℝ) + v s x)^(j+1) := by
    unfold pattern
    apply sum_congr rfl
    intro i _
    simp only [one,one_mul,JSS.Proper.atom_letter hb,prod_const,card_univ,Fintype.card_fin]
    ring
  simp_rw [hs,pairs_const]
  rw [hp,← mul_sum]
  simp only [sub_zero,one_pow,div_one]
  have e : ((j+1).choose 2 : ℝ) * (n s * Fintype.card ι * ∑ x, v s x^2) =
      n s * (Fintype.card ι * (((j+1).choose 2 : ℝ) * ∑ x, v s x^2)) := by ring
  rw [e]
  have hx := (Real.exp_add (n s * (Fintype.card ι * (((j+1).choose 2 : ℝ) * ∑ x, v s x^2)))
    (-(n s * (Fintype.card ι * (((j+1).choose 2 : ℝ) * ∑ x, v s x^2))))).symm
  rw [add_neg_cancel,Real.exp_zero] at hx
  have g (A B C D : ℝ) (h : C * D = 1) : A * C * (B * D) = A * B := by
    calc _ = A * B * (C * D) := by ring
      _ = _ := by rw [h,mul_one]
  exact g _ _ _ _ hx

theorem terms_limit (ha : 2 ≤ Fintype.card ι) (hk : 2 ≤ k)
    {m n : T → ℕ} (hm : Tendsto m l atTop) (hmn : ∀ᶠ s in l, m s < n s) {v : T → ι → ℝ}
    (hv : ∀ s, ∑ x, v s x = 0) (hw : ∀ s x, 0 ≤ 1/(Fintype.card ι : ℝ) + v s x) {t : ℝ}
    (ht : Tendsto (fun s => n s * Fintype.card ι * ∑ x, v s x^2 - 2/k * Real.log (m s)) l (𝓝 t)) :
    Tendsto (fun s => (Fintype.card ι : ℝ)^(n s * k) * (((m s).descFactorial (2*k) : ℝ) / (2^k * k.factorial) *
        ((∑ x, (1/(Fintype.card ι : ℝ) + v s x)^2)^(n s))^k) / (m s : ℝ)^(2*k+2)) l
      (𝓝 (Real.exp (k*t) / (2^k * k.factorial))) ∧
    Tendsto (fun s => (Fintype.card ι : ℝ)^(n s * k) * (((m s).choose (k+1) : ℝ) *
        (∑ x, (1/(Fintype.card ι : ℝ) + v s x)^(k+1))^(n s)) / (m s : ℝ)^(2*k+2)) l
      (𝓝 (Real.exp (((k+1).choose 2 : ℝ) * t) / (k+1).factorial)) := by
  constructor
  · have h1 := equal_rows ha hk hm hmn hv hw ht (j := 1) le_rfl (Or.inl rfl)
    have h2 := ((desc_ratio hm (2*k)).mul (h1.pow k)).div_const ((2:ℝ)^k * k.factorial)
    have e : Real.exp (((1+1).choose 2 : ℝ) * t)^k = Real.exp (k*t) := by
      rw [← Real.exp_natCast_mul]; simp
    rw [e,one_mul] at h2
    apply h2.congr'
    filter_upwards [hm.eventually_ge_atTop 1] with s hs
    have hm0 : (m s : ℝ) ≠ 0 := by exact_mod_cast (by omega : m s ≠ 0)
    have h3 := scale_pow hk hs
    rw [mul_pow,mul_pow,pow_one,pow_one,h3,mul_pow,mul_pow]
    simp only [show 1 + 1 = 2 from rfl]
    rw [← pow_mul,← pow_mul]
    field_simp
  · have h1 := equal_rows ha hk hm hmn hv hw ht (j := k) (by omega) (Or.inr rfl)
    have h2 := ((desc_ratio hm (k+1)).mul h1).div_const ((k+1).factorial : ℝ)
    rw [one_mul] at h2
    apply h2.congr'
    filter_upwards [hm.eventually_ge_atTop 1] with s hs
    have hm0 : (m s : ℝ) ≠ 0 := by exact_mod_cast (by omega : m s ≠ 0)
    rw [scale_pow hk hs,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,mul_pow,← pow_mul,Nat.mul_comm k]
    have h4 : ((k+1).factorial : ℝ) ≠ 0 := by positivity
    field_simp

/-- A probability of this order of magnitude decays exponentially. -/
theorem rare_decay (ha : 2 ≤ Fintype.card ι) (hk : 2 ≤ k) {m n : T → ℕ} (hm : Tendsto m l atTop)
    (hmn : ∀ᶠ s in l, m s < n s) {P : T → ℝ} (hP : ∀ s, 0 ≤ P s) {L : ℝ}
    (h : Tendsto (fun s => (Fintype.card ι : ℝ)^(n s * k) * P s / (m s : ℝ)^(2*k+2)) l (𝓝 L)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in l, P s ≤ Real.exp (-c * n s) := by
  have hn : Tendsto n l atTop := tendsto_atTop_mono' l (hmn.mono fun s hs => hs.le) hm
  let x := Real.exp (Real.log 2 / 2) / (Fintype.card ι : ℝ)^k
  have ha2 : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast ha
  have hx0 : 0 ≤ x := by positivity
  have hx : x < 1 := by
    have h1 : (2:ℝ)^2 ≤ (Fintype.card ι : ℝ)^k :=
      (pow_le_pow_left₀ (by norm_num) ha2 2).trans (pow_le_pow_right₀ (by linarith) hk)
    have h2 : Real.exp (Real.log 2 / 2) ≤ 2 := by
      calc _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by have := Real.log_pos (by norm_num : (1:ℝ) < 2); linarith)
        _ = 2 := Real.exp_log (by norm_num)
    simp only [x]
    rw [div_lt_one (by positivity)]
    linarith
  have hdec := (poly_decay hn (x := fun _ => x) (fun _ => hx0) hx (Eventually.of_forall fun _ => le_rfl)
    (2*k+2)).const_mul (|L| + 1)
  rw [mul_zero] at hdec
  refine ⟨Real.log 2 / 2,by have := Real.log_pos (by norm_num : (1:ℝ) < 2); linarith,?_⟩
  filter_upwards [hdec.eventually_le_const one_pos,
    h.eventually_le_const (u := |L| + 1) (by have := le_abs_self L; linarith),hmn,
    hm.eventually_ge_atTop 1] with s h1 h2 h3 h4
  have hm0 : (0:ℝ) < m s := by exact_mod_cast h4
  have hA : (0:ℝ) < (Fintype.card ι : ℝ)^(n s * k) := by positivity
  rw [div_le_iff₀ (pow_pos hm0 _)] at h2
  have h5 : (m s : ℝ)^(2*k+2) ≤ (n s : ℝ)^(2*k+2) :=
    pow_le_pow_left₀ hm0.le (by exact_mod_cast h3.le) _
  have h6 : x^(n s) = Real.exp (Real.log 2 / 2 * n s) / (Fintype.card ι : ℝ)^(n s * k) := by
    simp only [x]
    rw [div_pow,← Real.exp_natCast_mul,← pow_mul,Nat.mul_comm k,mul_comm (n s : ℝ)]
  rw [h6] at h1
  have h7 : (|L| + 1) * (n s : ℝ)^(2*k+2) * Real.exp (Real.log 2 / 2 * n s) ≤ (Fintype.card ι : ℝ)^(n s * k) := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_one hA] at h1
    linarith
  have h8 : (Fintype.card ι : ℝ)^(n s * k) * P s ≤ (|L| + 1) * (n s : ℝ)^(2*k+2) :=
    h2.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
  have h9 : (Fintype.card ι : ℝ)^(n s * k) * (P s * Real.exp (Real.log 2 / 2 * n s)) ≤
      (Fintype.card ι : ℝ)^(n s * k) * 1 := by
    rw [← mul_assoc,mul_one]
    exact (mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le).trans h7
  have h10 := le_of_mul_le_mul_left h9 hA
  rw [neg_mul,Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)]
  exact h10

/-- The coefficient with the index of the statement. -/
theorem coefficient_Icc (k : ℕ) (c : ℕ → ℝ) :
    ∑' i : ℕ, ((∑ j ∈ Icc 1 k, Polynomial.C (c j) * Polynomial.X^j)^i).coeff k / (i.factorial : ℝ) =
      blocks k (fun j => c (j.val+1)) := by
  rw [← coefficient_eq]
  have : ∑ j ∈ Icc 1 k, Polynomial.C (c j) * Polynomial.X^j =
      ∑ j : Fin k, Polynomial.C (c (j.val+1)) * Polynomial.X^(j.val+1) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => Polynomial.C (c (j+1)) * Polynomial.X^(j+1)) k,
      range_eq_Ico,sum_Ico_add' (fun j => Polynomial.C (c j) * Polynomial.X^j) 0 k 1]
    rfl
  rw [this]

theorem pairs_sum {J : ℕ} (f : Fin J → ι → ℝ) :
    ∑ x, pairs (fun i => f i x) = ∑ i, ∑ i', if i < i' then ∑ x, f i x * f i' x else 0 := by
  unfold pairs
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro i' _
  split
  · rfl
  · simp

end JSS.Split
