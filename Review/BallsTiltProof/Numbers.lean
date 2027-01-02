module

public import Review.BallsTiltProof.Assemble
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! The numbers for the tilt. -/

noncomputable section
namespace BallsTilt
open Finset Filter Topology

lemma ev_log (C : ℝ) (m : ℕ) {s : ℝ} (hs : 0 < s) : ∀ᶠ n : ℕ in atTop, C * Real.log n ^ m ≤ (n : ℝ) ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop (m : ℝ) hs).bound (c := (|C| + 1)⁻¹) (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 1] with n hn h1
  have l0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have r0 : (0 : ℝ) ≤ (n : ℝ) ^ s := by positivity
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg l0 m), Real.norm_of_nonneg r0, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hn
  have : C * Real.log n ^ m ≤ (|C| + 1) * Real.log n ^ m := by gcongr; linarith [le_abs_self C]
  linarith

/-- The size of the groups: K = ⌈(log n)^(2/3)⌉. -/
def size (n : ℕ) : ℕ := ⌈Real.log n ^ (2 / 3 : ℝ)⌉₊

lemma size_le : ∀ᶠ n : ℕ in atTop, (size n + 1 : ℝ) ≤ 2 * Real.log n := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 : ℝ)] with n hn
  simp only [Function.comp] at hn
  have h1 : (size n : ℝ) < Real.log n ^ (2 / 3 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : Real.log n ^ (2 / 3 : ℝ) ≤ Real.log n := by
    calc _ ≤ Real.log n ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = _ := Real.rpow_one _
  linarith

lemma numbers (l A : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ X : ℝ, X ≤ 1 / 2 →
    2 * Real.exp (4 * X - ((n : ℝ) ^ (1 / 10 : ℝ) - 1) * (n : ℝ) ^ (-(1 / 20) : ℝ)) ≤ 1 / (n : ℝ) ^ A * (((6 * (size n + 1) * n : ℕ) : ℝ) ^ ((size n + 1) * l))⁻¹ := by
  filter_upwards [size_le, ev_log (4 + 8 * l + A) 2 (s := 1 / 20) (by norm_num), eventually_ge_atTop 6,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 : ℝ)] with n h1 h2 h3 h4 X hX
  simp only [Function.comp] at h4
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have n6 : (6 : ℝ) ≤ n := by exact_mod_cast h3
  have e1 : ((n : ℝ) ^ (1 / 10 : ℝ) - 1) * (n : ℝ) ^ (-(1 / 20) : ℝ) = (n : ℝ) ^ (1 / 20 : ℝ) - (n : ℝ) ^ (-(1 / 20) : ℝ) := by
    rw [sub_mul, ← Real.rpow_add n0]; norm_num
  have e2 : (n : ℝ) ^ (-(1 / 20) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have m0 : (0 : ℝ) < ((6 * (size n + 1) * n : ℕ) : ℝ) := by positivity
  have c1 : Real.log ((6 * (size n + 1) * n : ℕ) : ℝ) ≤ 4 * Real.log n := by
    have : ((6 * (size n + 1) * n : ℕ) : ℝ) ≤ (n : ℝ) ^ 4 := by
      push_cast
      have : (size n + 1 : ℝ) ≤ 2 * n := h1.trans (by have := Real.log_le_self n0.le; linarith)
      calc (6 : ℝ) * (size n + 1) * n ≤ 6 * (2 * n) * n := by gcongr
        _ = 12 * n ^ 2 := by ring
        _ ≤ (n * n) * n ^ 2 := by gcongr; nlinarith
        _ = _ := by ring
    calc _ ≤ Real.log ((n : ℝ) ^ 4) := Real.log_le_log m0 this
      _ = _ := by rw [Real.log_pow]; norm_num
  have c2 : (((size n + 1) * l : ℕ) : ℝ) * Real.log ((6 * (size n + 1) * n : ℕ) : ℝ) ≤ 8 * l * Real.log n ^ 2 := by
    have : (((size n + 1) * l : ℕ) : ℝ) ≤ 2 * Real.log n * l := by push_cast; gcongr
    calc _ ≤ (2 * Real.log n * l) * (4 * Real.log n) := by gcongr
      _ = _ := by ring
  rw [e1, one_div ((n : ℝ) ^ A), ← mul_inv]
  have p1 : (0 : ℝ) < (n : ℝ) ^ A * ((6 * (size n + 1) * n : ℕ) : ℝ) ^ ((size n + 1) * l) := by positivity
  rw [le_inv_comm₀ (by positivity) p1, ← Real.exp_log p1, ← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_add, ← Real.exp_neg, Real.exp_le_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have l2 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have c3 : (A : ℝ) * Real.log n ≤ A * Real.log n ^ 2 := by gcongr; nlinarith
  have c4 : 1 ≤ Real.log n ^ 2 := one_le_pow₀ h4
  nlinarith

lemma adm_mono {G : Type} [Fintype G] {X : G → Type} [∀ g, Fintype (X g)] {w : ∀ g, X g → ℝ} {W : (∀ g, X g) → ℝ} {l : ℕ} {α β α' β' : ℝ}
    (h : BallsAbs.Admissible w W l α β) (hw : ∀ g x, 0 ≤ w g x) (h1 : α ≤ α') (h2 : β ≤ β') : BallsAbs.Admissible w W l α' β' := by
  refine ⟨h.full, h.one, fun F hF x₀ E hE => (h.close F hF x₀ E hE).trans ?_⟩
  have : 0 ≤ BallsAbs.pr (BallsAbs.prod w) E := sum_nonneg fun x _ => prod_nonneg fun g _ => hw g _
  gcongr

theorem tilt (l A : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (G : Type) [Fintype G] (k : G → ℕ) (T : G → Fin n → ℕ) (d : ℕ), (∀ g, 1 ≤ k g ∧ k g ≤ size n + 1) → Nonempty (∀ g, Filling k T d g) →
    ∀ (D : Tab k n → ℝ) (f : (∀ g, Filling k T d g) → ℝ),
    (∀ F : Finset G, #F ≤ l → ∀ y : Tab k n, (∀ g j, #{i | y g i j = true} = T g j) → (∀ g, g ∉ F → ∀ i, #{j | y g i j = true} = d) →
      ∑ j, (D y - lowest T D F j y) ^ 2 ≤ (n : ℝ) ^ (-(1 / 4) + δ : ℝ)) →
    (∀ x, 0 < f x) → (∀ F : Finset G, #F ≤ l → ∀ x y : ∀ g, Filling k T d g, (∀ g, g ∉ F → x g = y g) → f x ≤ (1 + δ) * f y) →
      BallsAbs.Admissible (unif k T d) (tilted D f) l ε (1 / (n : ℝ) ^ A) := by
  obtain ⟨δ, δ0, δ1, δ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 40 ∧ (1 + δ) ^ 2 < 1 + ε := by
    refine ⟨min (1 / 40) (ε / 4), by positivity, min_le_left _ _, ?_⟩
    have h1 := min_le_left (1 / 40 : ℝ) (ε / 4)
    have h2 := min_le_right (1 / 40 : ℝ) (ε / 4)
    have h3 : 0 < min (1 / 40 : ℝ) (ε / 4) := by positivity
    nlinarith
  refine ⟨δ, δ0, ?_⟩
  have t1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 20) : ℝ)) atTop (𝓝 0) := (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have t2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 40) : ℝ)) atTop (𝓝 0) := (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have t3 : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ (A + 1)) atTop (𝓝 0) := by
    simp only [one_div]
    exact (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop))
  have t4 : Tendsto (fun n : ℕ => (1 + δ) ^ 2 * Real.exp ((n : ℝ) ^ (-(1 / 20) : ℝ)) ^ 2 / (1 - 1 / (n : ℝ) ^ (A + 1))) atTop (𝓝 ((1 + δ) ^ 2)) := by
    have := (((Real.continuous_exp.tendsto 0).comp t1).pow 2).const_mul ((1 + δ) ^ 2) |>.div (t3.const_sub 1) (by norm_num)
    simp only [sub_zero, Real.exp_zero, one_pow, mul_one, div_one] at this
    exact this
  filter_upwards [t2.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num), t3.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num), t4.eventually_le_const δ2,
    numbers l (A + 1), eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 + ε)] with n h2 h3 h4 h5 n1 h6 G _ k T d hk hne D f hV f0 hf
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have n1' : (1 : ℝ) ≤ n := by exact_mod_cast n1
  obtain ⟨x₁⟩ := hne
  have hT : ∀ g j, T g j ≤ k g := fun g j => by
    rw [← (x₁ g).2.1 j]; exact (card_filter_le _ _).trans (by simp)
  have htot : ∀ g, ∑ j, T g j = k g * d := by
    intro g
    have : ∑ j, T g j = ∑ i, #{j | (x₁ g).1 i j = true} := by
      simp only [← (x₁ g).2.1, card_filter]; exact sum_comm
    rw [this, sum_congr rfl fun i _ => (x₁ g).2.2 i]; simp
  have e : ((n : ℝ) ^ (1 / 10 : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 / 4) + δ : ℝ) ≤ 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le, ← Real.rpow_add n0]
    exact (Real.rpow_le_rpow_of_exponent_le n1' (by push_cast; linarith)).trans h2
  have q := tilt_finite (n := n) n1 (κ := size n + 1) (l := l) (by omega) hk hT htot ⟨x₁⟩ δ0.le (by positivity) hV f0 hf
    (Real.one_le_rpow n1' (by norm_num)) (a := (n : ℝ) ^ (-(1 / 20) : ℝ)) (by positivity) e h3 (h5 _ e)
  refine adm_mono q (fun g x => by unfold unif; positivity) (by linarith) ?_
  rw [mul_div_right_comm]
  calc _ ≤ (n : ℝ) * (1 / (n : ℝ) ^ (A + 1)) := by gcongr; linarith
    _ = _ := by rw [pow_succ]; field_simp

end BallsTilt
