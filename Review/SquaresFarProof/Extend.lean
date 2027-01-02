module

public import Review.SquaresFarProof.Weak

@[expose] public section

/-! # How far the interval of densities can be extended -/

noncomputable section
namespace SquaresFar
open Finset SquaresCt SquaresRg
open scoped Topology

lemma gap_mu (p : ℝ) : Real.binEntropy p - mu p = - gap p := by unfold gap mu; ring

/-- The surplus has a positive derivative at its smaller zero. -/
lemma slope_pos {s : ℝ} (s0 : 1 / 27 < s) (s1 : s < 1 / 2) (g0 : gap s = 0) : 0 < d1 s := by
  obtain ⟨q, q0, q1, hv, hc⟩ := turn
  have mv : ∀ f f' : ℝ → ℝ, (∀ x, 0 < x → x < 1 → HasDerivAt f (f' x) x) → ∀ x y, 0 < x → x < y → y < 1 → ∃ c, x < c ∧ c < y ∧ f' c * (y - x) = f y - f x := by
    intro f f' h x y x0 xy y1
    obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope f f' xy (fun z hz => (h z (by linarith [hz.1]) (by linarith [hz.2])).continuousAt.continuousWithinAt)
      fun z hz => h z (by linarith [hz.1]) (by linarith [hz.2])
    exact ⟨c, hc.1, hc.2, by rw [e]; field_simp [(sub_pos.2 xy).ne']⟩
  have M1 := mv gap d1 fun x h0 h1 => has1 h0 h1
  have M2 := mv d1 d2 fun x h0 h1 => has2 h0 h1
  by_cases h : s ≤ q
  · have neg : gap (1 / 54) < 0 := by
      have l3 := log3
      have e : 3 * Real.log 3 ≤ Real.log (54 : ℝ) := by
        rw [show 3 * Real.log 3 = Real.log 27 by rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]; norm_num]
        exact Real.log_le_log (by norm_num) (by norm_num)
      have e2 : Real.log (1 / 54 : ℝ) = -Real.log 54 := by rw [one_div, Real.log_inv]
      have e3 : Real.log (1 - 1 / 54 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
      unfold gap
      rw [ent, e2]
      nlinarith
    obtain ⟨c, c1, c2, e⟩ := M1 (1 / 54) s (by norm_num) (by linarith) (by linarith)
    have hc0 : 0 < d1 c := by
      have : 0 < d1 c * (s - 1 / 54) := by rw [e, g0]; linarith
      exact (pos_iff_pos_of_mul_pos this).2 (by linarith)
    obtain ⟨f, f1, f2, e'⟩ := M2 c s (by linarith) c2 (by linarith)
    have := mul_nonneg (hv f (by linarith) (by linarith)) (show 0 ≤ s - c by linarith)
    linarith
  · push Not at h
    obtain ⟨c, c1, c2, e⟩ := M1 s (1 / 2) (by linarith) s1 (by norm_num)
    have hc0 : 0 < d1 c := by
      have : 0 < d1 c * (1 / 2 - s) := by rw [e, g0, sub_zero]; exact gap_half
      exact (pos_iff_pos_of_mul_pos this).2 (by linarith)
    obtain ⟨f, f1, f2, e'⟩ := M2 s c (by linarith) c1 (by linarith)
    have := mul_nonpos_of_nonpos_of_nonneg (hc f (by linarith) (by linarith)) (show 0 ≤ c - s by linarith)
    linarith

lemma RR_small {κ : ℝ} (hκ : 0 < κ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n ∧ RR n / n ≤ κ := by
  obtain ⟨n₀, h⟩ := MarginGood.log_small (show 0 < κ ^ 2 by positivity)
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  have h := h n (by omega)
  have n0 : 0 < n := by omega
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  refine ⟨n0, ?_⟩
  rw [div_le_iff₀ nr]
  unfold RR
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

theorem extend {s C : ℝ} (s0 : 1 / 27 < s) (s1 : s < 1 / 2) (g0 : gap s = 0) (pos : ∀ p, s < p → p ≤ 1 / 2 → 0 < gap p) (C0 : 0 < C)
    (hC : C < 2 * Real.sqrt 2 * (s * (1 - s)) * Real.log 3 / d1 s) :
    ∃ η > (0 : ℝ), ∃ t : ℝ, 0 < t ∧ t < 2 * Real.sqrt 2 ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, s - C * RR n / n ≤ p → p ≤ 1 - s + C * RR n / n → Window η t n p := by
  have d0 := slope_pos s0 s1 g0
  have l3 : 0 < Real.log 3 := by linarith [log3]
  have v0 : 0 < s * (1 - s) := mul_pos (by linarith) (by linarith)
  have s2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  rw [lt_div_iff₀ d0] at hC
  -- the number t
  obtain ⟨t, t1, t2⟩ : ∃ t, C * d1 s / (s * (1 - s) * Real.log 3) < t ∧ t < 2 * Real.sqrt 2 := by
    apply exists_between
    rw [div_lt_iff₀ (by positivity)]; linarith
  have t0 : 0 < t := lt_trans (by positivity) t1
  rw [div_lt_iff₀ (by positivity)] at t1
  -- near s
  obtain ⟨ε, ε0, hε⟩ : ∃ ε > (0 : ℝ), C * (d1 s + ε) < t * (s * (1 - s) * Real.log 3) - ε := by
    refine ⟨(t * (s * (1 - s) * Real.log 3) - C * d1 s) / (2 * (C + 1)), div_pos (by linarith) (by positivity), ?_⟩
    obtain ⟨x, hx⟩ : ∃ x, x = (t * (s * (1 - s) * Real.log 3) - C * d1 s) / (2 * (C + 1)) := ⟨_, rfl⟩
    have x0 : 0 < x := by rw [hx]; exact div_pos (by linarith) (by positivity)
    have : x * (2 * (C + 1)) = t * (s * (1 - s) * Real.log 3) - C * d1 s := by rw [hx]; field_simp
    rw [← hx]
    nlinarith
  have near1 : ∀ᶠ p in 𝓝 s, |gap p - gap s - (p - s) * d1 s| ≤ ε * |p - s| := by
    have := (has1 (p := s) (by linarith) (by linarith)).isLittleO.def ε0
    simpa [Real.norm_eq_abs, smul_eq_mul] using this
  have near2 : ∀ᶠ p in 𝓝 s, t * (s * (1 - s) * Real.log 3) - ε < t * (p * (1 - p)) * Real.log 3 := by
    have cont : Continuous fun p : ℝ => t * (p * (1 - p)) * Real.log 3 := by fun_prop
    refine cont.continuousAt.eventually (lt_mem_nhds ?_)
    linarith
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 (near1.and near2)
  obtain ⟨n₀, H⟩ := RR_small (show 0 < min (δ / 2) (s / 2) / C by positivity)
  refine ⟨s / 2, by linarith, t, t0, t2, n₀, fun n hn => ?_⟩
  obtain ⟨n0, small⟩ := H n hn
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  obtain ⟨r, hr⟩ : ∃ r, r = RR n / n := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact div_nonneg (Real.sqrt_nonneg _) nr.le
  rw [← hr, le_div_iff₀ C0] at small
  have r1 : r * C ≤ δ / 2 := small.trans (min_le_left _ _)
  have r2 : r * C ≤ s / 2 := small.trans (min_le_right _ _)
  -- the lower half
  have half : ∀ p, s - C * r ≤ p → p ≤ 1 / 2 → s / 2 ≤ p ∧ -gap p ≤ t * (p * (1 - p)) * Real.log 3 * r := by
    intro p h1 h2
    have p0 : s / 2 ≤ p := by linarith
    have q0 : 0 ≤ t * (p * (1 - p)) * Real.log 3 := by
      have : 0 ≤ p * (1 - p) := mul_nonneg (by linarith) (by linarith)
      positivity
    refine ⟨p0, ?_⟩
    rcases lt_trichotomy p s with h | h | h
    · obtain ⟨a1, a2⟩ := hδ (show dist p s < δ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rw [g0, sub_zero, abs_of_neg (show p - s < 0 by linarith)] at a1
      have a1 := (abs_le.1 a1).1
      have b1 : -gap p ≤ (s - p) * (d1 s + ε) := by linarith
      have b2 : (s - p) * (d1 s + ε) ≤ (C * r) * (d1 s + ε) := by gcongr; linarith
      have b3 : C * (d1 s + ε) * r ≤ t * (p * (1 - p)) * Real.log 3 * r := mul_le_mul_of_nonneg_right (by linarith) r0
      linarith
    · rw [h, g0, neg_zero]; rw [h] at q0; positivity
    · have := pos p h h2
      have := mul_nonneg q0 r0
      linarith
  intro p h1 h2
  rw [mul_div_assoc, ← hr] at h1 h2
  unfold Window
  rw [gap_mu, mul_div_assoc, ← hr]
  by_cases h : p ≤ 1 / 2
  · obtain ⟨a1, a2⟩ := half p h1 h
    exact ⟨a1, by linarith, a2⟩
  · obtain ⟨a1, a2⟩ := half (1 - p) (by linarith) (by linarith)
    rw [gap_symm] at a2
    refine ⟨by linarith, by linarith, a2.trans (le_of_eq ?_)⟩
    ring

/-- The endpoints of the interval mu > H, with the extension. -/
theorem interval_extend {s : ℝ} (s0 : 0 < s) (s6 : s < 1 / 6) (hs' : ∀ p, 0 < p → p < 1 → (Real.binEntropy p < mu p ↔ s < p ∧ p < 1 - s)) : 0 < d1 s ∧
    ∀ C, 0 < C → C < 2 * Real.sqrt 2 * (s * (1 - s)) * Real.log 3 / d1 s →
      ∃ η > (0 : ℝ), ∃ t : ℝ, 0 < t ∧ t < 2 * Real.sqrt 2 ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, s - C * RR n / n ≤ p → p ≤ 1 - s + C * RR n / n → Window η t n p := by
  have hs : ∀ p, 0 < p → p < 1 → (0 < gap p ↔ s < p ∧ p < 1 - s) := fun p h0 h1 => by
    rw [← hs' p h0 h1]
    have := gap_mu p
    constructor <;> intro h <;> linarith
  have g0 : gap s = 0 := by
    refine le_antisymm (not_lt.1 fun h => lt_irrefl s ((hs s s0 (by linarith)).1 h).1) ?_
    refine ge_of_tendsto (gap_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi s))) ?_
    filter_upwards [Ioo_mem_nhdsGT (show s < 1 / 2 by linarith)] with p hp
    exact ((hs p (s0.trans hp.1) (by linarith [hp.2])).2 ⟨hp.1, by linarith [hp.2]⟩).le
  have s27 : 1 / 27 < s := by
    by_contra h
    push Not at h
    obtain ⟨m, m1, m2⟩ : ∃ m, m = (1 / 27 : ℝ) ∧ m < 1 / 6 := ⟨_, rfl, by norm_num⟩
    rcases h.lt_or_eq with h | h
    · exact absurd ((hs (1 / 27) (by norm_num) (by norm_num)).2 ⟨h, by linarith⟩) (not_lt.2 (small (by norm_num) le_rfl))
    · -- the surplus is negative at 1/27
      have l3 := log3
      have e2 : Real.log (1 / 27 : ℝ) = -(3 * Real.log 3) := by rw [one_div, Real.log_inv, show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]; norm_num
      have e3 : Real.log (1 - 1 / 27 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
      rw [h] at g0
      unfold gap at g0
      rw [ent, e2] at g0
      nlinarith
  refine ⟨slope_pos s27 (by linarith) g0, fun C C0 hC => ?_⟩
  exact extend s27 (by linarith) g0 (fun p h1 h2 => (hs p (by linarith) (by linarith)).2 ⟨h1, by linarith⟩) C0 hC

theorem interval_exists : ∃ s : ℝ, 0 < s ∧ s < 1 / 6 ∧ ∀ p, 0 < p → p < 1 → (Real.binEntropy p < mu p ↔ s < p ∧ p < 1 - s) := by
  obtain ⟨s, s0, s6, hs⟩ := SquaresRg.range
  refine ⟨s, s0, s6, fun p h0 h1 => ?_⟩
  rw [← hs p h0 h1]
  have := gap_mu p
  constructor <;> intro h <;> linarith

lemma d1_eq {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : d1 p = 3 * (1 - 2 * p) * Real.log 3 - Real.log ((1 - p) / p) := by
  unfold d1; rw [Real.log_div (by linarith) h0.ne']

end SquaresFar
