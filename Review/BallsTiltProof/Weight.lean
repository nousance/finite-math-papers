module

public import Review.BallsTiltProof.Conc

@[expose] public section

/-! Exponential moments, and the law reweighted by exp(-D) on an event that is not too rare. -/

noncomputable section
namespace BallsTilt
open Finset
open scoped Classical

variable {Z : Type} [Fintype Z] {n : ℕ} {u : Fin n → Z → ℝ}

/-- The hypotheses: M j x is a lower bound for D that does not depend on the draw j. -/
structure Drop (u : Fin n → Z → ℝ) (D : (Fin n → Z) → ℝ) (M : Fin n → (Fin n → Z) → ℝ) (V : ℝ) : Prop where
  law : Law u
  indep : ∀ j x z, M j (Function.update x j z) = M j x
  le : ∀ x, (∀ j, 0 < u j (x j)) → ∀ j, M j x ≤ D x
  sum : ∀ x, (∀ j, 0 < u j (x j)) → ∑ j, (D x - M j x) ^ 2 ≤ V

variable {D : (Fin n → Z) → ℝ} {M : Fin n → (Fin n → Z) → ℝ} {V : ℝ}

lemma iterate (h : Drop u D M V) (hV : 0 ≤ V) : ∀ (k : ℕ) (t : ℝ), t ^ 2 * V ≤ 1 / 2 →
    ex u (fun x => Real.exp (t * D x)) ≤ Real.exp (4 * (t ^ 2 * V) - 4 * (t ^ 2 * V) / 2 ^ k) * ex u (fun x => Real.exp (t / 2 ^ k * D x)) ^ 2 ^ k
  | 0, t, _ => by simp
  | k + 1, t, ht => by
    have a1 := halve h.law h.indep h.le h.sum ht
    have a2 := iterate h hV k (t / 2) (by
      have : (t / 2) ^ 2 * V = t ^ 2 * V / 4 := by ring
      have := mul_nonneg (sq_nonneg t) hV
      linarith)
    have n1 : 0 ≤ ex u (fun x => Real.exp (t / 2 * D x)) := ex_nonneg h.law fun x => (Real.exp_pos _).le
    refine a1.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ n1 a2 2) (Real.exp_pos _).le).trans (le_of_eq ?_))
    rw [mul_pow, ← mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add, ← pow_mul, ← pow_succ]
    congr 2
    · push_cast; field_simp; ring
    · congr 1; funext x; congr 1; rw [pow_succ]; field_simp

/-- The exponential moments are at most those of a normal variable with variance 8 V. -/
theorem moments (h : Drop u D M V) (hV : 0 ≤ V) {t : ℝ} (ht : t ^ 2 * V ≤ 1 / 2) :
    ex u (fun x => Real.exp (t * D x)) ≤ Real.exp (t * ex u D + 4 * (t ^ 2 * V)) := by
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |D x| ≤ B :=
    ⟨∑ x, |D x|, sum_nonneg fun x _ => abs_nonneg _, fun x => single_le_sum (f := fun x => |D x|) (fun x _ => abs_nonneg _) (mem_univ x)⟩
  have small : ∀ s : ℝ, |s| * B ≤ 1 → ex u (fun x => Real.exp (s * D x)) ≤ Real.exp (s * ex u D + s ^ 2 * B ^ 2) := by
    intro s hs
    have h1 : ex u (fun x => Real.exp (s * D x)) ≤ ex u (fun x => (1 + s ^ 2 * B ^ 2) + s * D x) := by
      refine ex_mono h.law fun x _ => ?_
      have h2 : |s * D x| ≤ 1 := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hB x) (abs_nonneg s)).trans hs
      have h3 := Real.abs_exp_sub_one_sub_id_le h2
      have h4 : (s * D x) ^ 2 ≤ s ^ 2 * B ^ 2 := by
        rw [mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
        rw [← sq_abs (D x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
      have := (abs_le.1 h3).2
      linarith
    rw [ex_add, ex_const h.law, ex_mul] at h1
    refine h1.trans ?_
    have := Real.add_one_le_exp (s * ex u D + s ^ 2 * B ^ 2)
    linarith
  have V0 := mul_nonneg (sq_nonneg t) hV
  have step : ∀ k : ℕ, |t| * B ≤ 2 ^ k → ex u (fun x => Real.exp (t * D x)) ≤ Real.exp (t * ex u D + 4 * (t ^ 2 * V) + t ^ 2 * B ^ 2 / 2 ^ k) := by
    intro k hk
    have p : (0 : ℝ) < 2 ^ k := by positivity
    have s1 := small (t / 2 ^ k) (by rw [abs_div, abs_of_pos p, div_mul_eq_mul_div, div_le_one p]; exact hk)
    refine (iterate h hV k t ht).trans ?_
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ex_nonneg h.law fun x => (Real.exp_pos _).le) s1 _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e : ((2 ^ k : ℕ) : ℝ) * (t / 2 ^ k * ex u D + (t / 2 ^ k) ^ 2 * B ^ 2) = t * ex u D + t ^ 2 * B ^ 2 / 2 ^ k := by
      push_cast; field_simp
    rw [e]
    have : 0 ≤ 4 * (t ^ 2 * V) / 2 ^ k := by positivity
    linarith
  have lim : Filter.Tendsto (fun k : ℕ => Real.exp (t * ex u D + 4 * (t ^ 2 * V) + t ^ 2 * B ^ 2 / 2 ^ k)) Filter.atTop
      (nhds (Real.exp (t * ex u D + 4 * (t ^ 2 * V) + 0))) := by
    refine (Real.continuous_exp.tendsto _).comp (Filter.Tendsto.const_add _ ?_)
    exact Filter.Tendsto.const_div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)) _
  rw [add_zero] at lim
  refine ge_of_tendsto lim ?_
  have := (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).eventually (Filter.eventually_ge_atTop (|t| * B))
  exact this.mono step

/-- The probability of an event of the draws. -/
def pr (u : Fin n → Z → ℝ) (E : (Fin n → Z) → Prop) : ℝ := ex u fun x => if E x then 1 else 0

/-- The mass of an event for the weight exp(-D) f. -/
def mass (u : Fin n → Z → ℝ) (D f : (Fin n → Z) → ℝ) (E : (Fin n → Z) → Prop) : ℝ := ex u fun x => if E x then Real.exp (-D x) * f x else 0

/-- Upper and lower bounds for the mass of an event after centering D. -/
theorem mass_bounds (h : Drop u D M V) (hV : 0 ≤ V) {τ a lo hi : ℝ} (hτ : 1 ≤ τ) (ha : 0 ≤ a) (hτV : τ ^ 2 * V ≤ 1 / 2) (hlo : 0 < lo)
    {f : (Fin n → Z) → ℝ} (hf : ∀ x, (∀ j, 0 < u j (x j)) → lo ≤ f x ∧ f x ≤ hi) (E : (Fin n → Z) → Prop) :
    mass u D f E ≤ Real.exp (-ex u D) * (hi * (Real.exp a * pr u E + 2 * Real.exp (4 * (τ ^ 2 * V) - (τ - 1) * a))) ∧
      Real.exp (-ex u D) * (lo * (Real.exp (-a) * (pr u E - 2 * Real.exp (4 * (τ ^ 2 * V) - (τ - 1) * a)))) ≤ mass u D f E := by
  obtain ⟨m, hm⟩ : ∃ m, m = ex u D := ⟨_, rfl⟩
  have m1 := moments h hV (t := τ) hτV
  have m2 := moments h hV (t := -τ) (by rw [neg_sq]; exact hτV)
  rw [neg_sq] at m2
  rw [← hm] at m1 m2 ⊢
  -- the two tails, already with the weight
  obtain ⟨R, hR⟩ : ∃ R : (Fin n → Z) → ℝ, R = fun x => Real.exp (-(τ * m) - (τ - 1) * a) * Real.exp (τ * D x) +
    Real.exp (τ * m - (τ - 1) * a) * Real.exp (-τ * D x) := ⟨_, rfl⟩
  have hRe : ex u R ≤ 2 * Real.exp (4 * (τ ^ 2 * V) - (τ - 1) * a) := by
    rw [hR, ex_add, ex_mul, ex_mul]
    have b1 := mul_le_mul_of_nonneg_left m1 (Real.exp_pos (-(τ * m) - (τ - 1) * a)).le
    have b2 := mul_le_mul_of_nonneg_left m2 (Real.exp_pos (τ * m - (τ - 1) * a)).le
    rw [← Real.exp_add] at b1 b2
    rw [show -(τ * m) - (τ - 1) * a + (τ * m + 4 * (τ ^ 2 * V)) = 4 * (τ ^ 2 * V) - (τ - 1) * a by ring] at b1
    rw [show τ * m - (τ - 1) * a + (-τ * m + 4 * (τ ^ 2 * V)) = 4 * (τ ^ 2 * V) - (τ - 1) * a by ring] at b2
    linarith
  have R0 : ∀ x, 0 ≤ R x := fun x => by rw [hR]; positivity
  have up : ∀ x, a < m - D x → Real.exp (m - D x) ≤ R x := by
    intro x hx
    have : Real.exp (m - D x) ≤ Real.exp (τ * m - (τ - 1) * a) * Real.exp (-τ * D x) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      nlinarith
    rw [hR]; have := (mul_pos (Real.exp_pos (-(τ * m) - (τ - 1) * a)) (Real.exp_pos (τ * D x))).le; simp only; linarith
  have out : ∀ x, a < |D x - m| → 1 ≤ R x := by
    intro x hx
    rcases lt_abs.1 hx with h1 | h1
    · have : 1 ≤ Real.exp (-(τ * m) - (τ - 1) * a) * Real.exp (τ * D x) := by
        rw [← Real.exp_add]; refine Real.one_le_exp ?_; nlinarith
      rw [hR]; have := (mul_pos (Real.exp_pos (τ * m - (τ - 1) * a)) (Real.exp_pos (-τ * D x))).le; simp only; linarith
    · exact (Real.one_le_exp (by linarith)).trans (up x (by linarith))
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * Real.exp (4 * (τ ^ 2 * V) - (τ - 1) * a) := ⟨_, rfl⟩
  rw [← hb] at hRe ⊢
  have ew : ∀ x, Real.exp (-D x) = Real.exp (-m) * Real.exp (m - D x) := fun x => by rw [← Real.exp_add]; congr 1; ring
  have hne : ∃ x : Fin n → Z, ∀ j, 0 < u j (x j) := by
    have : ∀ j, ∃ z, 0 < u j z := by
      intro j; by_contra h1; push Not at h1
      have := h.law.one j
      have := sum_nonpos fun z (_ : z ∈ univ) => h1 z
      linarith
    choose x hx using this; exact ⟨x, hx⟩
  have hhi : 0 ≤ hi := by obtain ⟨x, hx⟩ := hne; have := hf x hx; linarith
  constructor
  · have h1 : mass u D f E ≤ ex u (fun x => Real.exp (-m) * (hi * (Real.exp a * (if E x then 1 else 0) + R x))) := by
      refine ex_mono h.law fun x hx => ?_
      have f1 := hf x hx
      split_ifs with hE
      · rw [ew, mul_assoc, mul_one, mul_comm (Real.exp (m - D x))]
        refine mul_le_mul_of_nonneg_left (mul_le_mul f1.2 ?_ (Real.exp_pos _).le hhi) (Real.exp_pos _).le
        by_cases hx2 : a < m - D x
        · have := up x hx2; have := Real.exp_pos a; linarith
        · push Not at hx2
          have := Real.exp_le_exp.2 hx2; have := R0 x; linarith
      · have := R0 x; positivity
    refine h1.trans ?_
    rw [ex_mul, ex_mul, ex_add, ex_mul]
    unfold pr
    gcongr
  · have h1 : ex u (fun x => Real.exp (-m) * (lo * (Real.exp (-a) * ((if E x then 1 else 0) + (-1) * R x)))) ≤ mass u D f E := by
      refine ex_mono h.law fun x hx => ?_
      have f1 := hf x hx
      have r0 := R0 x
      split_ifs with hE
      · rw [ew, mul_assoc, mul_comm (Real.exp (m - D x))]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        refine le_trans ?_ (mul_le_mul_of_nonneg_right f1.1 (Real.exp_pos _).le)
        refine mul_le_mul_of_nonneg_left ?_ hlo.le
        by_cases hx2 : a < |D x - m|
        · have := out x hx2
          have : Real.exp (-a) * (1 + -1 * R x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
          exact this.trans (Real.exp_pos _).le
        · push Not at hx2
          have h3 := (abs_le.1 hx2).2
          have h4 : Real.exp (-a) ≤ Real.exp (m - D x) := Real.exp_le_exp.2 (by linarith)
          have := Real.exp_pos (-a)
          nlinarith
      · have h5 : lo * (Real.exp (-a) * (0 + -1 * R x)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hlo.le (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith))
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h5
    refine le_trans ?_ h1
    rw [ex_mul, ex_mul, ex_mul, ex_add, ex_mul]
    unfold pr
    have : -b ≤ -1 * ex u R := by linarith
    gcongr
    linarith

end BallsTilt
