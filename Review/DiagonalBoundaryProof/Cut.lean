module

public import Review.DiagonalBoundaryProof.Group
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

/-! # The permanent across a cut of the columns

The rows are tilted until the first group of columns has the right expected total. The cost of the tilt pays for the
variance that it creates. -/

set_option autoImplicit false

noncomputable section
namespace DiagonalBoundary
open Finset MvPolynomial Matching
open scoped Nat

variable {σ : Type} [Fintype σ] [DecidableEq σ]

lemma row_log {a u : σ → ℝ} (a0 : ∀ j, 0 < a j) (a1 : ∑ j, a j = 1) (u0 : ∀ j, 0 < u j) :
    ∑ j, a j * Real.log (u j) ≤ Real.log (∑ j, a j * u j) := by
  have ne : Nonempty σ := by
    by_contra c; rw [not_nonempty_iff] at c; simp at a1
  set M := ∑ j, a j * u j with hM
  have M0 : 0 < M := sum_pos (fun j _ => mul_pos (a0 j) (u0 j)) univ_nonempty
  have : ∀ j, a j * Real.log (u j) ≤ a j * Real.log M + (a j * u j) / M - a j := by
    intro j
    have := Real.log_le_sub_one_of_pos (div_pos (u0 j) M0)
    rw [Real.log_div (u0 j).ne' M0.ne'] at this
    have := mul_le_mul_of_nonneg_left this (a0 j).le
    rw [mul_div_assoc]; linarith
  refine (sum_le_sum fun j _ => this j).trans (le_of_eq ?_)
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_div, a1, ← hM, div_self M0.ne']; ring

lemma balance {a b : σ → ℝ} (a0 : ∀ i, 0 < a i) (b0 : ∀ i, 0 < b i) {s : ℕ} (s1 : 1 ≤ s) (sn : s + 1 ≤ Fintype.card σ) :
    ∃ z : ℝ, 0 < z ∧ ∑ i, z * a i / (z * a i + b i) = s := by
  have ne : Nonempty σ := Fintype.card_pos_iff.1 (by omega)
  set f : ℝ → ℝ := fun z => ∑ i, z * a i / (z * a i + b i) with hf
  have P : 0 < ∑ i, a i / b i := sum_pos (fun i _ => div_pos (a0 i) (b0 i)) univ_nonempty
  have R : 0 < ∑ i, b i / a i := sum_pos (fun i _ => div_pos (b0 i) (a0 i)) univ_nonempty
  have cont : ContinuousOn f (Set.Ioi 0) := by
    apply continuousOn_finsetSum; intro i _
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro z hz
    exact (add_pos (mul_pos hz (a0 i)) (b0 i)).ne'
  have low : f (∑ i, a i / b i)⁻¹ ≤ s := by
    set z := (∑ i, a i / b i)⁻¹ with hz
    have z0 : 0 < z := inv_pos.2 P
    have : f z ≤ ∑ i, z * (a i / b i) := by
      apply sum_le_sum; intro i _
      have := mul_pos z0 (a0 i)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_left this.le (b0 i) (by linarith)
    rw [← mul_sum, hz, inv_mul_cancel₀ P.ne'] at this
    exact this.trans (by exact_mod_cast s1)
  have high : (s : ℝ) ≤ f (∑ i, b i / a i) := by
    set z := ∑ i, b i / a i with hz
    have : ∑ i, (1 - b i / a i / z) ≤ f z := by
      apply sum_le_sum; intro i _
      have h1 := mul_pos R (a0 i)
      have h2 := a0 i
      have h3 := b0 i
      rw [show z * a i / (z * a i + b i) = 1 - b i / (z * a i + b i) by field_simp; ring, div_div, mul_comm (a i)]
      have := div_le_div_of_nonneg_left h3.le h1 (show z * a i ≤ z * a i + b i by linarith)
      linarith
    rw [sum_sub_distrib, ← sum_div, ← hz, div_self R.ne'] at this
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at this
    have : ((s + 1 : ℕ) : ℝ) ≤ Fintype.card σ := by exact_mod_cast sn
    push_cast at this
    linarith
  obtain ⟨z, z0, hz⟩ := isPreconnected_Ioi.intermediate_value (Set.mem_Ioi.2 (inv_pos.2 P)) (Set.mem_Ioi.2 R) cont ⟨low, high⟩
  exact ⟨z, z0, hz⟩

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

lemma tilted [Nonempty A] [Nonempty B] {a : A ⊕ B → A ⊕ B → ℝ} (a0 : ∀ i j, 0 < a i j) (r : ∀ i, ∑ j, a i j = 1)
    (c : ∀ j, ∑ i, a i j = 1) {x : A ⊕ B → ℝ} (x0 : ∀ i, 0 < x i)
    (mean : ∑ i, (∑ j, a i (Sum.inl j) * x (Sum.inl j)) /
      (∑ j, a i (Sum.inl j) * x (Sum.inl j) + ∑ j, a i (Sum.inr j) * x (Sum.inr j)) = Fintype.card A) :
    1 / (18 * Real.sqrt (1 + ∑ i, (∑ j, a i (Sum.inl j)) * (1 - ∑ j, a i (Sum.inl j)))) * ∏ j, x j ≤
      co (fun i => ∑ j, a i (Sum.inl j) * x (Sum.inl j)) (fun i => ∑ j, a i (Sum.inr j) * x (Sum.inr j)) univ (Fintype.card A) := by
  set α : A ⊕ B → ℝ := fun i => ∑ j, a i (Sum.inl j) * x (Sum.inl j) with hα
  set β : A ⊕ B → ℝ := fun i => ∑ j, a i (Sum.inr j) * x (Sum.inr j) with hβ
  set p : A ⊕ B → ℝ := fun i => ∑ j, a i (Sum.inl j) with hp
  set V := ∑ i, p i * (1 - p i) with hV
  have α0 : ∀ i, 0 < α i := fun i => sum_pos (fun j _ => mul_pos (a0 _ _) (x0 _)) univ_nonempty
  have β0 : ∀ i, 0 < β i := fun i => sum_pos (fun j _ => mul_pos (a0 _ _) (x0 _)) univ_nonempty
  have p0 : ∀ i, 0 ≤ p i := fun i => sum_nonneg fun j _ => (a0 _ _).le
  have pr : ∀ i, ∑ j, a i (Sum.inr j) = 1 - p i := by
    intro i; have := r i; rw [Fintype.sum_sum_type] at this; simp only [hp]; linarith
  have p1 : ∀ i, p i ≤ 1 := by
    intro i; have := pr i; have := sum_nonneg fun j (_ : j ∈ (univ : Finset B)) => (a0 i (Sum.inr j)).le; linarith
  have V0 : 0 ≤ V := sum_nonneg fun i _ => mul_nonneg (p0 i) (by linarith [p1 i])
  have S0 : ∀ i, 0 < α i + β i := fun i => add_pos (α0 i) (β0 i)
  set q : A ⊕ B → ℝ := fun i => α i / (α i + β i) with hq
  have q0 : ∀ i, 0 < q i := fun i => div_pos (α0 i) (S0 i)
  have q1 : ∀ i, q i < 1 := fun i => (div_lt_one (S0 i)).2 (by linarith [β0 i])
  have qr : ∀ i, 1 - q i = β i / (α i + β i) := by intro i; rw [eq_div_iff (S0 i).ne', sub_mul, div_mul_cancel₀ _ (S0 i).ne']; ring
  set E := ∑ i, Real.log (α i + β i) - ∑ j, Real.log (x j) with hE
  have cols : ∑ i, ∑ j, a i j * Real.log (x j) = ∑ j, Real.log (x j) := by
    rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [← sum_mul, c, one_mul]
  have E0 : 0 ≤ E := by
    have : ∑ i, ∑ j, a i j * Real.log (x j) ≤ ∑ i, Real.log (α i + β i) := by
      apply sum_le_sum; intro i _
      have := row_log (a0 i) (r i) x0
      rwa [Fintype.sum_sum_type (f := fun j => a i j * x j)] at this
    linarith
  -- the variance of the tilted rows
  have var : ∑ i, q i * (1 - q i) ≤ 2 * E + 4 * V := by
    have half : ∀ (i : A ⊕ B) (l m : ℝ), 0 < l → 0 < m → ∑ j, a i j * Real.log (x j) + p i * Real.log l + (1 - p i) * Real.log m ≤
        Real.log (α i + β i) + Real.log (q i * l + (1 - q i) * m) := by
      intro i l m l0 m0
      have h := row_log (u := Sum.elim (fun j => l * x (Sum.inl j)) (fun j => m * x (Sum.inr j))) (a0 i) (r i)
        (by rintro (j | j); exacts [mul_pos l0 (x0 _), mul_pos m0 (x0 _)])
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
      simp only [Sum.elim_inl, Sum.elim_inr] at h
      have e1 : ∑ j, a i (Sum.inl j) * Real.log (l * x (Sum.inl j)) = ∑ j, a i (Sum.inl j) * Real.log (x (Sum.inl j)) + p i * Real.log l := by
        simp only [hp]
        rw [sum_mul, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by rw [Real.log_mul l0.ne' (x0 _).ne']; ring
      have e2 : ∑ j, a i (Sum.inr j) * Real.log (m * x (Sum.inr j)) = ∑ j, a i (Sum.inr j) * Real.log (x (Sum.inr j)) + (1 - p i) * Real.log m := by
        rw [← pr, sum_mul, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by rw [Real.log_mul m0.ne' (x0 _).ne']; ring
      have e3 : ∑ j, a i (Sum.inl j) * (l * x (Sum.inl j)) + ∑ j, a i (Sum.inr j) * (m * x (Sum.inr j)) = (α i + β i) * (q i * l + (1 - q i) * m) := by
        rw [qr]; simp only [hq]
        have := (S0 i).ne'
        have f1 : ∑ j, a i (Sum.inl j) * (l * x (Sum.inl j)) = α i * l := by
          simp only [hα]; rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
        have f2 : ∑ j, a i (Sum.inr j) * (m * x (Sum.inr j)) = β i * m := by
          simp only [hβ]; rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
        rw [f1, f2]; field_simp
      have pos : 0 < q i * l + (1 - q i) * m := add_pos (mul_pos (q0 i) l0) (mul_pos (by linarith [q1 i]) m0)
      rw [e1, e2, e3, Real.log_mul (S0 i).ne' pos.ne'] at h
      rw [Fintype.sum_sum_type]
      linarith
    have l2 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have l21 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have l20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have each : ∀ i, q i * (1 - q i) + 2 * ∑ j, a i j * Real.log (x j) ≤ 2 * Real.log (α i + β i) + 4 * (p i * (1 - p i)) := by
      intro i
      have P0 := p0 i; have P1 := p1 i; have Q0 := q0 i; have Q1 := q1 i
      rcases le_total (p i) (1 / 2) with h | h
      · have := half i (1 / 2) 1 (by norm_num) one_pos
        rw [l2, Real.log_one, show q i * (1 / 2) + (1 - q i) * 1 = 1 - q i / 2 by ring] at this
        have := Real.log_le_sub_one_of_pos (show 0 < 1 - q i / 2 by linarith)
        nlinarith [mul_nonneg P0 (sub_nonneg.2 l21), mul_nonneg P0 (sub_nonneg.2 h)]
      · have := half i 1 (1 / 2) one_pos (by norm_num)
        rw [l2, Real.log_one, show q i * 1 + (1 - q i) * (1 / 2) = 1 - (1 - q i) / 2 by ring] at this
        have := Real.log_le_sub_one_of_pos (show 0 < 1 - (1 - q i) / 2 by linarith)
        nlinarith [mul_nonneg (sub_nonneg.2 P1) (sub_nonneg.2 l21), mul_nonneg (sub_nonneg.2 P1) (sub_nonneg.2 h)]
    have := sum_le_sum fun i (_ : i ∈ (univ : Finset (A ⊕ B))) => each i
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, cols] at this
    linarith
  have key := at_mean_scaled (S := univ) α0 β0 (s := Fintype.card A) (by rw [card_univ, Fintype.card_sum]; have := Fintype.card_pos (α := B); omega) mean
  refine le_trans ?_ key
  have F : ∏ i, (α i + β i) = Real.exp E * ∏ j, x j := by
    rw [hE, Real.exp_sub, Real.exp_sum, Real.exp_sum, prod_congr rfl fun i _ => Real.exp_log (S0 i),
      prod_congr rfl fun i _ => Real.exp_log (x0 i), div_mul_cancel₀ _ (prod_pos fun i _ => x0 i).ne']
  have X0 : 0 < ∏ j, x j := prod_pos fun i _ => x0 i
  rw [F, mul_comm (Real.exp E), mul_assoc, mul_comm]
  apply mul_le_mul_of_nonneg_left _ X0.le
  have U0 : 0 ≤ ∑ i, q i * (1 - q i) := sum_nonneg fun i _ => mul_nonneg (q0 i).le (by linarith [q1 i])
  have sq : Real.sqrt (1 + ∑ i, q i * (1 - q i)) ≤ 2 * Real.sqrt (1 + V) * Real.exp E := by
    apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), ← Real.exp_nat_mul]
    have := Real.add_one_le_exp (((2 : ℕ) : ℝ) * E)
    push_cast at this ⊢
    nlinarith [mul_nonneg V0 E0, mul_le_mul_of_nonneg_left this (show 0 ≤ 1 + V by linarith)]
  have r0 : 0 < Real.sqrt (1 + ∑ i, q i * (1 - q i)) := Real.sqrt_pos.2 (by linarith)
  have r1 : 0 < Real.sqrt (1 + V) := Real.sqrt_pos.2 (by linarith)
  change 1 / (18 * Real.sqrt (1 + V)) ≤ Real.exp E * (1 / (9 * Real.sqrt (1 + ∑ i, q i * (1 - q i))))
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem cut_pos [Nonempty A] [Nonempty B] {a : A ⊕ B → A ⊕ B → ℝ} (a0 : ∀ i j, 0 < a i j) (r : ∀ i, ∑ j, a i j = 1)
    (c : ∀ j, ∑ i, a i j = 1) :
    1 / (18 * Real.sqrt (1 + ∑ i, (∑ j, a i (Sum.inl j)) * (1 - ∑ j, a i (Sum.inl j)))) *
      (((Fintype.card A) ! : ℝ) / (Fintype.card A : ℝ) ^ Fintype.card A) *
      (((Fintype.card B) ! : ℝ) / (Fintype.card B : ℝ) ^ Fintype.card B) ≤ ∑ τ : Equiv.Perm (A ⊕ B), ∏ i, a i (τ i) := by
  apply two_groups a0 (by positivity)
  intro x x0
  have α0 : ∀ i, 0 < ∑ j, a i (Sum.inl j) * x (Sum.inl j) := fun i => sum_pos (fun j _ => mul_pos (a0 _ _) (x0 _)) univ_nonempty
  have β0 : ∀ i, 0 < ∑ j, a i (Sum.inr j) * x (Sum.inr j) := fun i => sum_pos (fun j _ => mul_pos (a0 _ _) (x0 _)) univ_nonempty
  obtain ⟨z, z0, hz⟩ := balance α0 β0 (s := Fintype.card A) Fintype.card_pos (by rw [Fintype.card_sum]; have := Fintype.card_pos (α := B); omega)
  have e : ∀ i, ∑ j, a i (Sum.inl j) * (z * x (Sum.inl j)) = z * ∑ j, a i (Sum.inl j) * x (Sum.inl j) := by
    intro i; rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have := tilted a0 r c (x := Sum.elim (fun j => z * x (Sum.inl j)) fun j => x (Sum.inr j))
    (by rintro (j | j); exacts [mul_pos z0 (x0 _), x0 _]) (by simp only [Sum.elim_inl, Sum.elim_inr, e]; exact hz)
  rw [Fintype.prod_sum_type] at this
  simp only [Sum.elim_inl, Sum.elim_inr, e, prod_mul_distrib, prod_const, card_univ] at this
  have co_eq : co (fun i => z * ∑ j, a i (Sum.inl j) * x (Sum.inl j)) (fun i => ∑ j, a i (Sum.inr j) * x (Sum.inr j)) univ (Fintype.card A) =
      z ^ Fintype.card A * co (fun i => ∑ j, a i (Sum.inl j) * x (Sum.inl j)) (fun i => ∑ j, a i (Sum.inr j) * x (Sum.inr j)) univ (Fintype.card A) := by
    unfold co; rw [mul_sum]
    apply sum_congr rfl; intro t ht
    unfold wt; rw [prod_mul_distrib, prod_const, (mem_powersetCard.1 ht).2]; ring
  rw [co_eq] at this
  have zp : 0 < z ^ Fintype.card A := by positivity
  apply le_of_mul_le_mul_left _ zp
  rw [Fintype.prod_sum_type]
  refine le_trans (le_of_eq ?_) this
  ring

/-- The bound for nonnegative entries. -/
theorem cut [Nonempty A] [Nonempty B] {a : A ⊕ B → A ⊕ B → ℝ} (a0 : ∀ i j, 0 ≤ a i j) (r : ∀ i, ∑ j, a i j = 1)
    (c : ∀ j, ∑ i, a i j = 1) :
    1 / (18 * Real.sqrt (1 + ∑ i, (∑ j, a i (Sum.inl j)) * (1 - ∑ j, a i (Sum.inl j)))) *
      (((Fintype.card A) ! : ℝ) / (Fintype.card A : ℝ) ^ Fintype.card A) *
      (((Fintype.card B) ! : ℝ) / (Fintype.card B : ℝ) ^ Fintype.card B) ≤ ∑ τ : Equiv.Perm (A ⊕ B), ∏ i, a i (τ i) := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card (A ⊕ B) := ⟨_, rfl⟩
  have N0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  let m : ℝ → A ⊕ B → A ⊕ B → ℝ := fun ε i j => (1 - ε) * a i j + ε / N
  have line : ∀ (ε : ℝ) (f : A ⊕ B → ℝ), ∑ j, f j = 1 → ∑ j, ((1 - ε) * f j + ε / N) = 1 := by
    intro ε f h
    rw [sum_add_distrib, ← mul_sum, h, sum_const, card_univ, nsmul_eq_mul, ← hN]
    field_simp; ring
  let F : ℝ → ℝ := fun ε => ∑ τ : Equiv.Perm (A ⊕ B), ∏ i, m ε i (τ i)
  let V : ℝ → ℝ := fun ε => ∑ i, (∑ j, m ε i (Sum.inl j)) * (1 - ∑ j, m ε i (Sum.inl j))
  let G : ℝ → ℝ := fun ε => 1 / (18 * Real.sqrt (1 + V ε)) * (((Fintype.card A) ! : ℝ) / (Fintype.card A : ℝ) ^ Fintype.card A) *
      (((Fintype.card B) ! : ℝ) / (Fintype.card B : ℝ) ^ Fintype.card B)
  have mc : ∀ i j, Continuous fun ε => m ε i j := by intro i j; simp only [m]; fun_prop
  have cF : Continuous F := by
    apply continuous_finsetSum; intro τ _
    apply continuous_finsetProd; intro i _; exact mc _ _
  have cs : ∀ i, Continuous fun ε => ∑ j, m ε i (Sum.inl j) := fun i => continuous_finsetSum _ fun j _ => mc _ _
  have cV : Continuous V := continuous_finsetSum _ fun i _ => (cs i).mul (continuous_const.sub (cs i))
  have m0 : ∀ i j, m 0 i j = a i j := by intro i j; simp [m]
  have V0 : 0 ≤ V 0 := by
    apply sum_nonneg; intro i _
    simp only [m0]
    have h1 := sum_nonneg fun j (_ : j ∈ (univ : Finset A)) => a0 i (Sum.inl j)
    have h2 := sum_nonneg fun j (_ : j ∈ (univ : Finset B)) => a0 i (Sum.inr j)
    have := r i; rw [Fintype.sum_sum_type] at this
    exact mul_nonneg h1 (by linarith)
  have cG : ContinuousAt G 0 := by
    apply ContinuousAt.mul _ continuousAt_const
    apply ContinuousAt.mul _ continuousAt_const
    apply ContinuousAt.div continuousAt_const
    · exact (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.add cV))).continuousAt
    · have : 0 < Real.sqrt (1 + V 0) := Real.sqrt_pos.2 (by linarith)
      positivity
  have goal : G 0 ≤ F 0 := by
    refine le_of_tendsto_of_tendsto (b := nhdsWithin 0 (Set.Ioi (0 : ℝ))) (cG.tendsto.mono_left nhdsWithin_le_nhds)
      (cF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    exact cut_pos (a := m ε)
      (fun i j => add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hε.2]) (a0 i j)) (div_pos hε.1 N0))
      (fun i => line ε _ (r i)) fun j => line ε (fun i => a i j) (c j)
  simpa only [G, V, F, m0] using goal

end DiagonalBoundary
