module

public import Review.BallsBalanceProof.Alphabets

@[expose] public section

/-! Zero sums when each place has its own list of permitted letters. -/

noncomputable section
namespace BallsWeights
open Finset BallsBalance MeasureTheory
open scoped Classical Real

variable {r n : ℕ} {L : Finset (Fin r → ℕ)}

/-- A signed sum has probability at most a constant times I_n. -/
theorem prob_le (h : Good L) : ∃ C, 0 ≤ C ∧ ∀ (ι : Type) [Fintype ι] (n : ℕ), 1 ≤ n →
    n ≤ 2 * Fintype.card ι → ∀ (σ : ι → ℤ), (∀ i, σ i = 1 ∨ σ i = -1) → ∀ v : Fin r → ℤ,
    prob L σ v ≤ C * In L n := by
  obtain ⟨c, c0, low⟩ := h.lower
  have d0 := h.rate_pos
  refine ⟨((2 * π) ^ r)⁻¹ * √(π / rate L) ^ r * √2 ^ r / c, by positivity, fun ι _ n hn le2 σ hσ v => ?_⟩
  set N := Fintype.card ι
  have N1 : 1 ≤ N := by omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have N0 : (0 : ℝ) < N := by exact_mod_cast N1
  have le2R : (n : ℝ) ≤ 2 * N := by exact_mod_cast le2
  have k2 : (√(N : ℝ))⁻¹ ≤ √2 * (√(n : ℝ))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
      ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by linarith)
  have norms : ∀ θ, ‖trans L σ v θ‖ ≤ ‖phi L θ‖ ^ N := by
    intro θ
    unfold BallsBalance.trans
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_prod]
    refine le_of_eq ?_
    rw [prod_congr rfl fun i _ => show ‖phi L ((σ i : ℝ) • θ)‖ = ‖phi L θ‖ by
      rcases hσ i with e | e <;> rw [e]
      · simp
      · rw [show ((-1 : ℤ) : ℝ) • θ = -θ by simp, phi_neg, Complex.norm_conj]]
    simp [N]
  have key := cube_le (f := fun θ => (trans L σ v θ).re) (K := 1) (c := rate L * N) zero_le_one (by positivity)
    fun θ hθ => by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (h.phi_rate hθ) N
      rw [exp_pow] at h1
      rw [one_mul]
      exact (Complex.abs_re_le_norm _).trans ((norms θ).trans h1)
  rw [sqrt_div d0, mul_pow, one_mul] at key
  rw [prob_re]
  calc _ ≤ ((2 * π) ^ r)⁻¹ * (√(π / rate L) ^ r * (√(N : ℝ))⁻¹ ^ r) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans key) (by positivity)
    _ ≤ ((2 * π) ^ r)⁻¹ * (√(π / rate L) ^ r * (√2 * (√(n : ℝ))⁻¹) ^ r) := by gcongr
    _ = ((2 * π) ^ r)⁻¹ * √(π / rate L) ^ r * √2 ^ r / c * (c * (√(n : ℝ))⁻¹ ^ r) := by
        rw [mul_pow (√2)]
        have : c ≠ 0 := c0.ne'
        generalize (√(n : ℝ))⁻¹ ^ r = z
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (low n hn) (by positivity)

theorem mem_hits {ι : Type} [Fintype ι] {σ : ι → ℤ} {v : Fin r → ℤ} {x : ι → Fin r → ℕ} :
    x ∈ hits L σ v ↔ (∀ i, x i ∈ L) ∧ ∀ a, ∑ i, σ i * (x i a : ℤ) = v a := by
  unfold hits; rw [mem_filter, Fintype.mem_piFinset]

/-- The choices from the lists F with signed sum zero. -/
def zeros (F : Fin n → Finset (Fin r → ℕ)) (σ : Fin n → ℤ) : Finset (Fin n → Fin r → ℕ) :=
  {x ∈ Fintype.piFinset F | ∀ a, ∑ i, σ i * (x i a : ℤ) = 0}

theorem split_zeros (F : Fin n → Finset (Fin r → ℕ)) (σ : Fin n → ℤ) :
    (#(zeros F σ) : ℝ) = ∑ w ∈ Fintype.piFinset (fun i : {i // ¬ F i = L} => F i.1),
      (#(hits L (fun i : {i // F i = L} => σ i.1) fun a => -∑ i : {i // ¬ F i = L}, σ i.1 * (w i a : ℤ)) : ℝ) := by
  have maps : ∀ x ∈ zeros F σ, (fun i : {i // ¬ F i = L} => x i.1) ∈
      Fintype.piFinset (fun i : {i // ¬ F i = L} => F i.1) := fun x hx =>
    Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i.1
  rw [card_eq_sum_card_fiberwise maps]; push_cast
  refine sum_congr rfl fun w hw => ?_
  congr 1
  have sums : ∀ (x : Fin n → Fin r → ℕ) (a : Fin r), ∑ i, σ i * (x i a : ℤ) =
      ∑ i : {i // F i = L}, σ i.1 * (x i.1 a : ℤ) + ∑ i : {i // ¬ F i = L}, σ i.1 * (x i.1 a : ℤ) := fun x a =>
    (Fintype.sum_subtype_add_sum_subtype (fun i => F i = L) fun i => σ i * (x i a : ℤ)).symm
  refine card_nbij' (fun x i => x i.1) (fun u i => if h : F i = L then u ⟨i, h⟩ else w ⟨i, h⟩) ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_coe, mem_filter] at hx
    obtain ⟨hx', rfl⟩ := hx
    obtain ⟨m, z⟩ := mem_filter.mp hx'
    refine mem_hits.mpr ⟨fun i => ?_, fun a => ?_⟩
    · have := Fintype.mem_piFinset.mp m i.1
      rwa [i.2] at this
    have := z a; rw [sums] at this
    exact eq_neg_of_add_eq_zero_left this
  · intro u hu
    obtain ⟨m, z⟩ := mem_hits.mp hu
    rw [mem_coe, mem_filter]
    refine ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, fun a => ?_⟩, ?_⟩
    · by_cases h : F i = L
      · simp only [dif_pos h]; rw [h]; exact m ⟨i, h⟩
      · simp only [dif_neg h]; exact Fintype.mem_piFinset.mp hw ⟨i, h⟩
    · rw [sums]
      have e1 : ∑ i : {i // F i = L}, σ i.1 * (((if h : F i.1 = L then u ⟨i.1, h⟩ else w ⟨i.1, h⟩) a : ℕ) : ℤ) =
          ∑ i : {i // F i = L}, σ i.1 * (u i a : ℤ) := sum_congr rfl fun i _ => by rw [dif_pos i.2]
      have e2 : ∑ i : {i // ¬ F i = L}, σ i.1 * (((if h : F i.1 = L then u ⟨i.1, h⟩ else w ⟨i.1, h⟩) a : ℕ) : ℤ) =
          ∑ i : {i // ¬ F i = L}, σ i.1 * (w i a : ℤ) := sum_congr rfl fun i _ => by rw [dif_neg i.2]
      rw [e1, e2, z a, neg_add_cancel]
    · funext i; exact dif_neg i.2
  · intro x hx
    rw [mem_coe, mem_filter] at hx
    obtain ⟨hx', rfl⟩ := hx
    funext i
    by_cases h : F i = L
    · simp only [dif_pos h]
    · simp only [dif_neg h]
  · intro u _
    funext i; exact dif_pos i.2

theorem prod_lists (F : Fin n → Finset (Fin r → ℕ)) : ∏ i, (#(F i) : ℝ) =
    (#L : ℝ) ^ Fintype.card {i // F i = L} * #(Fintype.piFinset fun i : {i // ¬ F i = L} => F i.1) := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => F i = L) fun i => (#(F i) : ℝ), Fintype.card_piFinset]
  push_cast; congr 1
  rw [prod_congr rfl fun (i : {i // F i = L}) _ => by rw [i.2]]; simp

/-- Balancing with lists. The number of restricted places is a. -/
theorem side (h : Good L) (small : ∀ x ∈ L, ∀ a, x a ≤ 1) : ∃ C, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (σ : Fin n → ℤ),
    (∀ i, σ i = 1 ∨ σ i = -1) → ∀ F : Fin n → Finset (Fin r → ℕ), (∀ i, F i ⊆ L) → 2 * #{i | F i ≠ L} ≤ n →
    (#(zeros F σ) : ℝ) ≤ C * (In L n * ∏ i, (#(F i) : ℝ)) ∧
    |(#(zeros F σ) : ℝ) - In L n * ∏ i, (#(F i) : ℝ)| ≤
      C * (In L n * ∏ i, (#(F i) : ℝ)) * (((∑ i, σ i : ℤ) : ℝ) ^ 2 + (#{i | F i ≠ L} : ℝ) ^ 2) / n := by
  obtain ⟨C₁, C10, up⟩ := prob_le h
  obtain ⟨C₂, C20, bal⟩ := h.balance
  obtain ⟨c, c0, low⟩ := h.lower
  have m0 := h.card_pos
  refine ⟨C₁ + C₂ * (3 + r), by positivity, fun n hn σ hσ F sub few => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have I0 : 0 < In L n := lt_of_lt_of_le (by positivity) (low n hn)
  set a := #{i | F i ≠ L} with ha
  have cardW : Fintype.card {i // ¬ F i = L} = a := by rw [Fintype.card_subtype]
  have cardU : Fintype.card {i // F i = L} + a = n := by
    rw [← cardW]; have := Fintype.card_subtype_compl (fun i => F i = L)
    rw [Fintype.card_fin] at this
    have := Fintype.card_subtype_le (fun i => F i = L); rw [Fintype.card_fin] at this; omega
  set U := Fintype.card {i // F i = L} with hU
  set Wl := Fintype.piFinset fun i : {i // ¬ F i = L} => F i.1
  have eh : ∀ v, (#(hits L (fun i : {i // F i = L} => σ i.1) v) : ℝ) = prob L (fun i : {i // F i = L} => σ i.1) v * (#L : ℝ) ^ U := by
    intro v; unfold prob; rw [div_mul_cancel₀ _ (by positivity)]
  have sg : ∀ i : {i // F i = L}, σ i.1 = 1 ∨ σ i.1 = -1 := fun i => hσ i.1
  have pr := prod_lists (L := L) F
  have P0 : 0 ≤ ∏ i, (#(F i) : ℝ) := prod_nonneg fun _ _ => Nat.cast_nonneg _
  set v : ({i // ¬ F i = L} → Fin r → ℕ) → Fin r → ℤ := fun w a => -∑ i : {i // ¬ F i = L}, σ i.1 * (w i a : ℤ)
  have r1 : (#(zeros F σ) : ℝ) = ∑ w ∈ Wl, prob L (fun i : {i // F i = L} => σ i.1) (v w) * (#L : ℝ) ^ U := by
    rw [split_zeros (L := L)]; exact sum_congr rfl fun w _ => eh _
  have r2 : In L n * ∏ i, (#(F i) : ℝ) = ∑ w ∈ Wl, In L n * (#L : ℝ) ^ U := by
    rw [pr, sum_const, nsmul_eq_mul]; ring
  set t : ℝ := (((∑ i, σ i : ℤ) : ℝ) ^ 2 + (a : ℝ) ^ 2) / n with ht
  have t0 : 0 ≤ t := by positivity
  constructor
  · calc _ = _ := r1
      _ ≤ ∑ w ∈ Wl, C₁ * (In L n * (#L : ℝ) ^ U) := sum_le_sum fun w _ => by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (up _ n hn (by omega) _ sg _) (by positivity)
      _ = C₁ * (In L n * ∏ i, (#(F i) : ℝ)) := by rw [← mul_sum, r2]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [show 0 ≤ C₂ * (3 + (r : ℝ)) by positivity]) (by positivity)
  · have each : ∀ w ∈ Wl, |prob L (fun i : {i // F i = L} => σ i.1) (v w) * (#L : ℝ) ^ U - In L n * (#L : ℝ) ^ U| ≤
        C₂ * (3 + r) * t * (In L n * (#L : ℝ) ^ U) := by
      intro w hw
      have b := bal {i // F i = L} n hn (by omega) (by omega) (fun i => σ i.1) sg (v w)
      rw [div_sub_one I0.ne', abs_div, abs_of_pos I0, div_le_iff₀ I0] at b
      have aa : (a : ℝ) ≤ (a : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by norm_num) a
      have b1 : (n : ℝ) - U = a := by
        have : (U : ℝ) + a = n := by exact_mod_cast cardU
        linarith
      have wsum : |((∑ i : {i // ¬ F i = L}, σ i.1 : ℤ) : ℝ)| ≤ a := by
        have h1 : |∑ i : {i // ¬ F i = L}, σ i.1| ≤ a := by
          refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans ?_)
          · rcases hσ i.1 with e | e <;> rw [e] <;> simp
          · rw [card_univ, cardW]; simp
        exact_mod_cast h1
      have b2 : ((∑ i : {i // F i = L}, σ i.1 : ℤ) : ℝ) ^ 2 ≤ 2 * ((∑ i, σ i : ℤ) : ℝ) ^ 2 + 2 * (a : ℝ) ^ 2 := by
        have e := Fintype.sum_subtype_add_sum_subtype (fun i => F i = L) σ
        have e' : ((∑ i : {i // F i = L}, σ i.1 : ℤ) : ℝ) = ((∑ i, σ i : ℤ) : ℝ) - ((∑ i : {i // ¬ F i = L}, σ i.1 : ℤ) : ℝ) := by
          rw [← e]; push_cast; ring
        have := sq_le_sq' (abs_le.mp wsum).1 (abs_le.mp wsum).2
        rw [e']
        nlinarith [sq_nonneg (((∑ i, σ i : ℤ) : ℝ) + ((∑ i : {i // ¬ F i = L}, σ i.1 : ℤ) : ℝ))]
      have b3 : ∑ b, (v w b : ℝ) ^ 2 ≤ r * (a : ℝ) ^ 2 := by
        refine (sum_le_card_nsmul _ _ ((a : ℝ) ^ 2) fun b _ => ?_).trans (by simp)
        have h1 : |v w b| ≤ a := by
          simp only [v, abs_neg]
          refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans ?_)
          · have := small _ (sub i.1 (Fintype.mem_piFinset.mp hw i)) b
            rw [abs_mul]
            have h2 : |σ i.1| = 1 := by rcases hσ i.1 with e | e <;> rw [e] <;> simp
            rw [h2, one_mul, Nat.abs_cast]; exact_mod_cast this
          · rw [card_univ, cardW]; simp
        have h2 : |(v w b : ℝ)| ≤ a := by exact_mod_cast h1
        exact sq_le_sq' (abs_le.mp h2).1 (abs_le.mp h2).2
      rw [← sub_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (#L : ℝ) ^ U)]
      have fin : C₂ * (((n : ℝ) - U) + ((∑ i : {i // F i = L}, σ i.1 : ℤ) : ℝ) ^ 2 + ∑ b, (v w b : ℝ) ^ 2) / n ≤ C₂ * (3 + r) * t := by
        rw [ht, ← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ n0.le
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ C20
        rw [b1]
        have := sq_nonneg ((∑ i, σ i : ℤ) : ℝ)
        have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        nlinarith [mul_nonneg r0 this]
      calc _ ≤ C₂ * (3 + r) * t * In L n * (#L : ℝ) ^ U := by
            gcongr; exact b.trans (mul_le_mul_of_nonneg_right fin I0.le)
        _ = _ := by ring
    rw [r2, r1, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum each).trans ?_)
    rw [← mul_sum, ← r2]
    have : 0 ≤ In L n * ∏ i, (#(F i) : ℝ) := by positivity
    calc _ = C₂ * (3 + r) * ((In L n * ∏ i, (#(F i) : ℝ)) * t) := by ring
      _ ≤ (C₁ + C₂ * (3 + r)) * ((In L n * ∏ i, (#(F i) : ℝ)) * t) := by gcongr; linarith
      _ = _ := by rw [ht]; ring

end BallsWeights
