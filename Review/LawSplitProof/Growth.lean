module

public import Review.LawSplitProof.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Powers of numbers near one. -/

@[expose] public section
noncomputable section
namespace JSS.Split

open Finset Filter Topology

variable {T : Type*} {l : Filter T}

theorem log_error {y : ℝ} (hy : |y| ≤ 1/2) : |Real.log (1+y) - y| ≤ 2*y^2 := by
  obtain ⟨h1,h2⟩ := abs_le.mp hy
  have pos : 0 < 1+y := by linarith
  have up := Real.log_le_sub_one_of_pos pos
  have low := Real.one_sub_inv_le_log_of_pos pos
  have e : y - (1 - (1+y)⁻¹) = y^2 / (1+y) := by field_simp; ring
  have : y^2 / (1+y) ≤ 2*y^2 := by
    rw [div_le_iff₀ pos]
    nlinarith [sq_nonneg y]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg y]

theorem pow_growth {n : T → ℕ} {y L : T → ℝ} (hy : Tendsto y l (𝓝 0))
    (h1 : Tendsto (fun s => n s * y s - L s) l (𝓝 0))
    (h2 : Tendsto (fun s => n s * y s^2) l (𝓝 0)) :
    Tendsto (fun s => (1 + y s)^(n s) * Real.exp (-L s)) l (𝓝 1) := by
  have small : ∀ᶠ s in l, |y s| ≤ 1/2 := by
    have := hy.abs
    rw [abs_zero] at this
    exact this.eventually_le_const (by norm_num)
  have h3 : Tendsto (fun s => n s * (Real.log (1 + y s) - y s)) l (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun s => 2 * (n s * y s^2))
    · filter_upwards [small] with s hs
      rw [Real.norm_eq_abs,abs_mul,Nat.abs_cast]
      calc (n s : ℝ) * |Real.log (1 + y s) - y s| ≤ n s * (2 * y s^2) :=
            mul_le_mul_of_nonneg_left (log_error hs) (Nat.cast_nonneg _)
        _ = _ := by ring
    · simpa using h2.const_mul 2
  have h4 := (Real.continuous_exp.tendsto _).comp (h1.add h3)
  rw [add_zero,Real.exp_zero] at h4
  apply h4.congr'
  filter_upwards [small] with s hs
  have pos : 0 < 1 + y s := by have := (abs_le.mp hs).1; linarith
  simp only [Function.comp]
  rw [show (n s : ℝ) * y s - L s + n s * (Real.log (1 + y s) - y s) = Real.log (1 + y s) * n s + -L s by ring,
    Real.exp_add,mul_comm (Real.log _),Real.exp_natCast_mul,Real.exp_log pos]

/-- Polynomials in `n` lose against a power with a limiting base below one. -/
theorem poly_decay {n : T → ℕ} (hn : Tendsto n l atTop) {x : T → ℝ} (hx : ∀ s, 0 ≤ x s) {θ : ℝ}
    (hθ : θ < 1) (h : ∀ᶠ s in l, x s ≤ θ) (p : ℕ) : Tendsto (fun s => (n s : ℝ)^p * x s^(n s)) l (𝓝 0) := by
  have h0 : Tendsto (fun s => (n s : ℝ)^p * (max θ 0)^(n s)) l (𝓝 0) :=
    (tendsto_pow_const_mul_const_pow_of_abs_lt_one p (r := max θ 0)
      (by rw [abs_of_nonneg (le_max_right _ _)]; exact max_lt hθ one_pos)).comp hn
  apply squeeze_zero' _ _ h0
  · exact Eventually.of_forall fun s => mul_nonneg (by positivity) (pow_nonneg (hx s) _)
  · filter_upwards [h] with s hs
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx s) (hs.trans (le_max_left _ _)) _) (by positivity)

variable {ι : Type} [Fintype ι] {J : ℕ}

theorem pairs_scale (c : ℝ) (x : Fin J → ℝ) : pairs (fun i => c * x i) = c^2 * pairs x := by
  unfold pairs
  simp only [mul_sum,mul_ite,mul_zero]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · ring
  · rfl

/-- The `n`-th power of the mass of a multiplier pattern near the uniform law. The number `e` is what the
other letters contribute. -/
theorem pattern_growth [Nonempty ι] {n : T → ℕ} {δ : T → Fin J → ι → ℝ} {e u d : T → ℝ}
    (hsum : ∀ᶠ s in l, ∀ i, ∑ x, δ s i x = 0) (hd : ∀ s, 0 ≤ d s) (hδ : ∀ᶠ s in l, ∀ i x, |δ s i x| ≤ d s)
    (hd0 : Tendsto d l (𝓝 0)) (hd3 : Tendsto (fun s => n s * d s^3) l (𝓝 0))
    (hu : Tendsto u l (𝓝 0)) (he : Tendsto e l (𝓝 0)) (hne : Tendsto (fun s => n s * e s) l (𝓝 0)) :
    Tendsto (fun s => ((Fintype.card ι : ℝ)^J / Fintype.card ι *
        (e s + (1 - u s)^J * ∑ x, ∏ i, (1/(Fintype.card ι : ℝ) + δ s i x)) / (1 - u s)^J)^(n s) *
        Real.exp (-(n s * (Fintype.card ι * ∑ x, pairs (fun i => δ s i x))))) l (𝓝 1) := by
  set a : ℝ := (Fintype.card ι : ℝ)
  have ha : 0 < a := by simp only [a]; exact_mod_cast Fintype.card_pos
  let E : T → ℝ := fun s => a^J/a * e s / (1 - u s)^J
  let z : T → ℝ := fun s => (1/a) * ∑ x, (∏ i, (1 + a * δ s i x) - 1 - ∑ i, a * δ s i x)
  let r : T → ℝ := fun s => (1/a) * ∑ x, (∏ i, (1 + a * δ s i x) - 1 - ∑ i, a * δ s i x -
    pairs (fun i => a * δ s i x))
  have hden : Tendsto (fun s => (1 - u s)^J) l (𝓝 1) := by
    have := (hu.const_sub 1).pow J
    simpa using this
  have hE : Tendsto E l (𝓝 0) := by
    have := (he.const_mul (a^J/a)).div hden one_ne_zero
    simp only [mul_zero,zero_div] at this
    exact this
  have hnE : Tendsto (fun s => n s * E s) l (𝓝 0) := by
    have := (hne.const_mul (a^J/a)).div hden one_ne_zero
    simp only [mul_zero,zero_div] at this
    exact this.congr fun s => by simp only [E,Pi.div_apply]; ring
  have had : Tendsto (fun s => a * d s) l (𝓝 0) := by simpa using hd0.const_mul a
  have had1 : ∀ᶠ s in l, a * d s ≤ 1 := had.eventually_le_const one_pos
  have average (f : ι → ℝ) {b : ℝ} (hf : ∀ x, |f x| ≤ b) : |(1/a) * ∑ x, f x| ≤ b := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 1/a),one_div,inv_mul_le_iff₀ ha]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hf x).trans (le_of_eq ?_))
    simp [a]
  have bounds : ∀ᶠ s in l, |z s| ≤ 2^J * a^2 * d s^2 ∧ |r s| ≤ 2^J * a^3 * d s^3 := by
    filter_upwards [hδ,had1] with s h1 h2
    have h3 (x : ι) := product_second (fun i => a * δ s i x) (mul_nonneg ha.le (hd s)) h2
      (fun i => by rw [abs_mul,abs_of_pos ha]; exact mul_le_mul_of_nonneg_left (h1 i x) ha.le)
    constructor
    · refine average _ fun x => (h3 x).2.1.trans (le_of_eq (by ring))
    · refine average _ fun x => (h3 x).2.2.trans (le_of_eq (by ring))
  have hz : Tendsto z l (𝓝 0) := by
    apply squeeze_zero_norm' (bounds.mono fun s hs => hs.1)
    simpa using (hd0.pow 2).const_mul (2^J * a^2)
  have hnr : Tendsto (fun s => n s * r s) l (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun s => 2^J * a^3 * (n s * d s^3))
    · filter_upwards [bounds] with s hs
      rw [Real.norm_eq_abs,abs_mul,Nat.abs_cast]
      exact (mul_le_mul_of_nonneg_left hs.2 (Nat.cast_nonneg _)).trans (le_of_eq (by ring))
    · simpa using hd3.const_mul (2^J * a^3)
  have hnz : Tendsto (fun s => n s * z s^2) l (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun s => (2^J * a^2)^2 * (d s * (n s * d s^3)))
    · filter_upwards [bounds] with s hs
      rw [Real.norm_eq_abs,abs_mul,Nat.abs_cast,abs_pow]
      calc (n s : ℝ) * |z s|^2 ≤ n s * (2^J * a^2 * d s^2)^2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hs.1 2) (Nat.cast_nonneg _)
        _ = _ := by ring
    · simpa using (hd0.mul hd3).const_mul ((2^J * a^2)^2)
  have hy : Tendsto (fun s => E s + z s) l (𝓝 0) := by simpa using hE.add hz
  have hy2 : Tendsto (fun s => n s * (E s + z s)^2) l (𝓝 0) := by
    apply squeeze_zero (g := fun s => 2 * (E s * (n s * E s)) + 2 * (n s * z s^2))
    · intro s; positivity
    · intro s
      have : (E s + z s)^2 ≤ 2 * E s^2 + 2 * z s^2 := by nlinarith [sq_nonneg (E s - z s)]
      exact (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)).trans (le_of_eq (by ring))
    · simpa using ((hE.mul hnE).const_mul 2).add (hnz.const_mul 2)
  have hL : Tendsto (fun s => n s * (E s + z s) - n s * (a * ∑ x, pairs (fun i => δ s i x))) l (𝓝 0) := by
    have : ∀ s, n s * (E s + z s) - n s * (a * ∑ x, pairs (fun i => δ s i x)) =
        n s * E s + n s * r s := by
      intro s
      have : z s = r s + a * ∑ x, pairs (fun i => δ s i x) := by
        simp only [z,r,pairs_scale]
        rw [sum_sub_distrib (f := fun x => ∏ i, (1 + a * δ s i x) - 1 - ∑ i, a * δ s i x),
          ← mul_sum univ (fun x => pairs fun i => δ s i x)]
        field_simp
        ring
      rw [this]
      ring
    simp_rw [this]
    simpa using hnE.add hnr
  apply (pow_growth hy hL hy2).congr'
  have hu1 : ∀ᶠ s in l, u s < 1 := hu.eventually_lt_const one_pos
  filter_upwards [hsum,hu1] with s hs hus
  have h1 : (1 - u s)^J ≠ 0 := pow_ne_zero _ (by linarith)
  have hz' : z s = (1/a) * ∑ x, ∏ i, (1 + a * δ s i x) - 1 := by
    simp only [z]
    rw [sum_sub_distrib,sum_sub_distrib,sum_comm]
    simp_rw [← mul_sum,hs]
    simp [mul_sub,a]
  have hprod (x : ι) : ∏ i, (1 + a * δ s i x) = a^J * ∏ i, (1/a + δ s i x) := by
    rw [show a^J = ∏ _i : Fin J, a by simp,← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by field_simp
  congr 2
  rw [hz']
  simp_rw [hprod]
  rw [← mul_sum]
  simp only [E]
  field_simp
  ring

end JSS.Split
