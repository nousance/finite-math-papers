module

public import Review.BinaryProductProof.CapacitySequences
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! # Leading terms -/

noncomputable section
namespace SignProjection.Spanning.Tables.Terms

open Finset Asymptotics Filter
open scoped Classical Nat

theorem powers_cons (t : ℕ × ℤ) (T : List (ℕ × ℤ)) (n : ℕ) :
    powers (t::T) n = (t.2 : ℚ) * (t.1 : ℚ)^n + powers T n := by simp [powers]

theorem grow_le {a b : ℕ} (h : a ≤ b) : (fun n : ℕ => (a : ℝ)^n) =O[atTop] fun n => (b : ℝ)^n :=
  IsBigO.of_bound 1 (Eventually.of_forall fun n => by
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg a) (Nat.cast_le.mpr h) n)

theorem powers_growth {b : ℕ} {T : List (ℕ × ℤ)} (h : ∀ t ∈ T, t.1 ≤ b) :
    (fun n => ((powers T n : ℚ) : ℝ)) =O[atTop] fun n => (b : ℝ)^n := by
  induction T with
  | nil => simpa [powers] using isBigO_zero _ _
  | cons t T ih =>
    have e : (fun n => ((powers (t::T) n : ℚ) : ℝ)) =
        fun n => (t.2 : ℝ) * (t.1 : ℝ)^n + ((powers T n : ℚ) : ℝ) := by
      funext n; rw [powers_cons]; push_cast; ring
    rw [e]
    exact ((grow_le (h t List.mem_cons_self)).const_mul_left _).add
      (ih fun s hs => h s (List.mem_cons_of_mem _ hs))

theorem square_leading (h6 : ∀ i j, basics 6 i j = entry table6 i j) :
    (fun n => (squareCount 6 n : ℝ) - (16*448^n + 99*396^n + 288*384^n + 561*374^n) / 5760)
      =O[atTop] fun n => (363 : ℝ)^n := by
  have rest : ∀ t ∈ square6.drop 4, t.1 ≤ 363 := by decide +kernel
  have split : square6 = (448, 16) :: (396, 99) :: (384, 288) :: (374, 561) :: square6.drop 4 := by
    decide +kernel
  have g := (powers_growth rest).const_mul_left (1/5760 : ℝ)
  rw [Nat.cast_ofNat] at g
  refine g.congr_left fun n => ?_
  have h : (squareCount 6 n : ℝ) = ((powers square6 n / 5760 : ℚ) : ℝ) := by
    rw [← square_six h6 n, Rat.cast_natCast]
  rw [h, split]
  simp only [powers_cons, List.drop_succ_cons, List.drop_zero]
  push_cast
  ring

theorem first_leading (h6 : ∀ i j, basics 6 i j = entry table6 i j)
    {μ : ∀ n, Submodule ℝ (Fin n → ℝ) → ℤ} (hμ : ∀ n, Mobius (μ n)) :
    (fun n => (firstKind 6 n (μ n) : ℝ) - (64^n/720 - 48^n/24 + 29*40^n/288))
      =O[atTop] fun n => (36 : ℝ)^n := by
  have rest : ∀ t ∈ first6.drop 3, t.1 ≤ 36 := by decide +kernel
  have split : first6 = (64, 16) :: (48, -480) :: (40, 1160) :: first6.drop 3 := by decide +kernel
  have g := (powers_growth rest).const_mul_left (1/11520 : ℝ)
  rw [Nat.cast_ofNat] at g
  refine g.congr_left fun n => ?_
  have h : (firstKind 6 n (μ n) : ℝ) = ((powers first6 n / 11520 : ℚ) : ℝ) := by
    rw [← first_six h6 (hμ n), Rat.cast_intCast]
  rw [h, split]
  simp only [powers_cons, List.drop_succ_cons, List.drop_zero]
  push_cast
  ring

theorem second_leading (hJ : ∀ a q, J 6 a q q = lookup saturated6 a q) :
    (fun n => (secondKind 6 n : ℝ) - (64^n/720 - 5*48^n/48 + 157*40^n/288))
      =O[atTop] fun n => (36 : ℝ)^n := by
  have rest : ∀ t ∈ second6.drop 3, t.1 ≤ 36 := by decide +kernel
  have split : second6 = (64, 16) :: (48, -1200) :: (40, 6280) :: second6.drop 3 := by decide +kernel
  have g := (powers_growth rest).const_mul_left (1/11520 : ℝ)
  rw [Nat.cast_ofNat] at g
  refine g.congr_left fun n => ?_
  have h : (secondKind 6 n : ℝ) = ((powers second6 n / 11520 : ℚ) : ℝ) := by
    rw [← second_six hJ n, Rat.cast_natCast]
  rw [h, split]
  simp only [powers_cons, List.drop_succ_cons, List.drop_zero]
  push_cast
  ring

/-- The ratio of two sums with the same main term. -/
theorem ratio_of {w f : ℕ → ℝ}
    (hw : (fun n => w n - (64^n/720 - 48^n/24 + 29*40^n/288)) =O[atTop] fun n => (36 : ℝ)^n)
    (hf : (fun n => f n - (64^n/720 - 5*48^n/48 + 157*40^n/288)) =O[atTop] fun n => (36 : ℝ)^n) :
    (fun n => w n / f n - (1 + 45*(3/4)^n)) =O[atTop] fun n => (5/8 : ℝ)^n := by
  have g36 : (fun n : ℕ => (36 : ℝ)^n) =O[atTop] fun n => (40 : ℝ)^n := by
    simpa using grow_le (show 36 ≤ 40 by norm_num)
  have g40 := isBigO_refl (fun n : ℕ => (40 : ℝ)^n) atTop
  have hw' := (hw.trans g36).add (g40.const_mul_left (29/288))
  have hf' := (hf.trans g36).add (g40.const_mul_left (157/288))
  have u : (fun n : ℕ => (1 + 45*(3/4 : ℝ)^n)) =O[atTop] fun _ => (1 : ℝ) := by
    refine IsBigO.of_bound 46 (Eventually.of_forall fun n => ?_)
    have : (3/4 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [Real.norm_of_nonneg (by positivity), norm_one]
    linarith
  have top : (fun n => w n - f n * (1 + 45*(3/4)^n)) =O[atTop] fun n => (40 : ℝ)^n := by
    have product := hf'.mul u
    simp only [mul_one] at product
    have := hw'.sub product
    refine (this.add (g36.const_mul_left (75*45/720))).congr_left fun n => ?_
    have e1 : (48 : ℝ)^n = 64^n * (3/4)^n := by rw [← mul_pow]; norm_num
    have e2 : (36 : ℝ)^n = 64^n * (3/4)^n * (3/4)^n := by rw [← mul_pow, ← mul_pow]; norm_num
    rw [e1, e2]
    ring
  have low : ∀ᶠ n in atTop, (64 : ℝ)^n / 1440 ≤ f n := by
    have small : (fun n : ℕ => (48 : ℝ)^n) =o[atTop] fun n => (64 : ℝ)^n :=
      isLittleO_pow_pow_of_lt_left (by norm_num) (by norm_num)
    have g48 : (fun n : ℕ => (40 : ℝ)^n) =O[atTop] fun n => (48 : ℝ)^n := by
      simpa using grow_le (show 40 ≤ 48 by norm_num)
    have := ((hf'.trans g48).sub ((isBigO_refl (fun n : ℕ => (48 : ℝ)^n) atTop).const_mul_left
      (5/48))).trans_isLittleO small
    filter_upwards [this.def (show (0 : ℝ) < 1/1440 by norm_num)] with n hn
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hn
    have := (abs_le.mp hn).1
    linarith
  obtain ⟨c, hc⟩ := top.bound
  refine IsBigO.of_bound (1440*c) ?_
  filter_upwards [low, hc] with n h1 h2
  have p : (0 : ℝ) < 64^n := by positivity
  have pos : 0 < f n := by linarith [show (0 : ℝ) < 64^n/1440 by positivity]
  have e : w n / f n - (1 + 45*(3/4)^n) = (w n - f n * (1 + 45*(3/4)^n)) / f n := by
    field_simp
  have e5 : (40 : ℝ)^n = 64^n * (5/8)^n := by rw [← mul_pow]; norm_num
  rw [Real.norm_of_nonneg (show (0 : ℝ) ≤ 40^n by positivity)] at h2
  rw [e, norm_div, Real.norm_of_nonneg pos.le, Real.norm_of_nonneg (show (0 : ℝ) ≤ (5/8)^n by positivity),
    div_le_iff₀ pos]
  have c0 : 0 ≤ c * (5/8 : ℝ)^n := by
    have : 0 ≤ c * 40^n := (norm_nonneg _).trans h2
    rw [e5] at this
    by_contra lt
    nlinarith
  calc _ ≤ c * 40^n := h2
    _ = 1440 * (c * (5/8)^n) * (64^n/1440) := by rw [e5]; ring
    _ ≤ 1440 * (c * (5/8)^n) * f n := by gcongr
    _ = _ := by ring

theorem ratio (h6 : ∀ i j, basics 6 i j = entry table6 i j)
    (hJ : ∀ a q, J 6 a q q = lookup saturated6 a q)
    {μ : ∀ n, Submodule ℝ (Fin n → ℝ) → ℤ} (hμ : ∀ n, Mobius (μ n)) :
    (fun n => (firstKind 6 n (μ n) : ℝ) / secondKind 6 n - (1 + 45*(3/4)^n))
      =O[atTop] fun n => (5/8 : ℝ)^n :=
  ratio_of (first_leading h6 hμ) (second_leading hJ)

end SignProjection.Spanning.Tables.Terms
