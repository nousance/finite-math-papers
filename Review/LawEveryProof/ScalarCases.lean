module

public import Review.LawEveryProof.ScalarBounds
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-!
# Lemma 17.1, the scalar estimate

In the paper's notation `r = α / l` and `h = 1 - r / 2`. The cases are `l s ≤ 1/4096`, `s ≥ s₀`, and the range between them.
The paper has `10^(-6)` in place of `1/4096`. The numbers `s₀` and the cutoff for `l` come from limits and are not explicit.
-/

noncomputable section
namespace FiniteMath.LawEvery
open Finset Filter
open scoped Classical Topology

theorem small_square {k s r : ℝ} (hk : 0 < k) (hs : 0 ≤ s) (hr : r ≤ 1 / 2) (hr' : k ^ r ≤ 2)
    (hks : k * s ≤ 1 / 4096) : k * (s ^ (1 - r / 2)) ^ 2 ≤ s / 32 := by
  have hk' : 0 ≤ k * s := by positivity
  have hb : (k * s) ^ (1 - r) ≤ 1 / 64 := by
    refine (Real.rpow_le_rpow_of_exponent_ge' hk' (by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by linarith : 1 / 2 ≤ 1 - r)).trans ?_
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  calc
    k * (s ^ (1 - r / 2)) ^ 2 = k ^ r * (k * s) ^ (1 - r) * s := by
      rw [Real.mul_rpow hk.le hs, ← mul_assoc, ← Real.rpow_add hk, add_sub_cancel,
        Real.rpow_one, mul_assoc, ← Real.rpow_add_one' hs (by linarith : 1 - r + 1 ≠ 0),
        ← Real.rpow_two, ← Real.rpow_mul hs]
      ring_nf
    _ ≤ 2 * (1 / 64) * s := by gcongr
    _ = s / 32 := by ring

variable {ι : Type} [Fintype ι] {q : ℕ} [NeZero q] [Fact q.Prime]

/-- All but at most `1 / (4096 l)` of the mass is at one letter. -/
theorem case_small (b : ι → ZMod q) (hb : Function.Injective b) (v : ι → ℝ) (hv : ∀ x, 0 ≤ v x) (hv1 : ∑ x, v x ≤ 1)
    (l : ℕ) (hl1 : 1 ≤ l) (r : ℝ) (hr0 : 0 < r) (hr : r ≤ 1 / 2) (hN : (Fintype.card ι : ℝ) ^ r ≤ 2)
    (hl : (l : ℝ) ^ r ≤ 2) (y : ι) (hls : l * ∑ x ∈ univ.erase y, v x ≤ 1 / 4096) :
    ∑ ζ, ‖S b (fun x => v x ^ (1 - r / 2)) ζ‖ ^ (2 * l) ≤ (q : ℝ) := by
  set s := ∑ x ∈ univ.erase y, v x
  have hs0 : 0 ≤ s := sum_nonneg fun x _ => hv x
  have hl0 : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hvy : v y + s ≤ 1 := by rwa [← add_sum_erase _ _ (mem_univ y)] at hv1
  have hc (x) : 0 ≤ v x ^ (1 - r / 2) := Real.rpow_nonneg (hv x) _
  simp only [norm_S_eq b (fun x => v x ^ (1 - r / 2)) y]
  have h := small_mass (fun ζ : ZMod q => ∑ x ∈ univ.erase y, ((v x ^ (1 - r / 2) : ℝ) : ℂ) *
    ZMod.stdAddChar (ζ * (b x - b y))) (sum_rest b hb _ y) (s := s) (D := ∑ x ∈ univ.erase y, v x ^ (1 - r / 2)) (k := l)
    (a := ((v y ^ (1 - r / 2) : ℝ) : ℂ)) hl0 (hls.trans (by norm_num)) hs0 ?_ (norm_rest_le b _ hc y) ?_
  · rwa [ZMod.card] at h
  · rw [Complex.norm_real, Real.norm_of_nonneg (hc y), ← Real.rpow_two, ← Real.rpow_mul (hv y)]
    exact (Real.rpow_le_self_of_le_one (hv y) (by linarith) (by linarith)).trans (by linarith)
  · have hD0 : 0 ≤ ∑ x ∈ univ.erase y, v x ^ (1 - r / 2) := sum_nonneg fun x _ => hc x
    have h1 := holder_sum (univ.erase y) (fun _ => (1 : ℝ)) v (fun _ _ => zero_le_one) (fun x _ => hv x) (1 - r / 2)
      (by linarith) (by linarith)
    simp only [Real.one_rpow, one_mul, sum_const, nsmul_eq_mul, mul_one, sub_sub_cancel] at h1
    have hcard : (((univ.erase y).card : ℝ)) ^ (r / 2) ≤ (Fintype.card ι : ℝ) ^ (r / 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast card_le_univ _) (by linarith)
    have hsh : 0 ≤ s ^ (1 - r / 2) := Real.rpow_nonneg hs0 _
    have h2 := pow_le_pow_left₀ hD0 (h1.trans (mul_le_mul_of_nonneg_right hcard hsh)) 2
    rw [mul_pow, ← Real.rpow_two ((Fintype.card ι : ℝ) ^ (r / 2)), ← Real.rpow_mul (Nat.cast_nonneg _),
      div_mul_cancel₀ _ (two_ne_zero' ℝ)] at h2
    have h3 := small_square (by linarith : (0 : ℝ) < l) hs0 hr hl hls
    calc (l : ℝ) * (∑ x ∈ univ.erase y, v x ^ (1 - r / 2)) ^ 2
        ≤ l * ((Fintype.card ι : ℝ) ^ r * (s ^ (1 - r / 2)) ^ 2) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = (Fintype.card ι : ℝ) ^ r * (l * (s ^ (1 - r / 2)) ^ 2) := by ring
      _ ≤ 2 * (s / 32) := mul_le_mul hN h3 (by positivity) (by norm_num)
      _ = s / 16 := by ring

omit [NeZero q] [Fact q.Prime] in
/-- The second bound of the paper. -/
theorem second_bound (v : ι → ℝ) (hv : ∀ x, 0 ≤ v x) (hv1 : ∑ x, v x ≤ 1) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (y : ι) (s : ℝ)
    (hs : ∑ x ∈ univ.erase y, v x ≤ s) :
    ∑ x, v x ^ (1 - r / 2) ≤ (1 + √(Fintype.card ι * s)) ^ r := by
  have h1 := holder_sum univ v (fun x => √(v x)) (fun x _ => hv x) (fun x _ => Real.sqrt_nonneg _) r hr0 hr1
  have h2 (x : ι) : v x ^ (1 - r) * √(v x) ^ r = v x ^ (1 - r / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hv x), ← Real.rpow_add_of_nonneg (hv x) (by linarith) (by positivity)]
    congr 1
    ring
  rw [sum_congr rfl fun x _ => h2 x] at h1
  have h3 : (∑ x, v x) ^ (1 - r) ≤ 1 := Real.rpow_le_one (sum_nonneg fun x _ => hv x) hv1 (by linarith)
  have h4 : ∑ x, √(v x) ≤ 1 + √(Fintype.card ι * s) := by
    rw [← add_sum_erase _ _ (mem_univ y)]
    refine add_le_add (Real.sqrt_le_one.2 ((single_le_sum (fun x _ => hv x) (mem_univ y)).trans hv1)) ?_
    refine Real.le_sqrt_of_sq_le ((sq_sum_le_card_mul_sum_sq (s := univ.erase y) (f := fun x => √(v x))).trans ?_)
    rw [sum_congr rfl fun x _ => Real.sq_sqrt (hv x)]
    exact mul_le_mul (by exact_mod_cast card_le_univ _) hs (sum_nonneg fun x _ => hv x) (Nat.cast_nonneg _)
  have h5 : 0 ≤ ∑ x, √(v x) := sum_nonneg fun x _ => Real.sqrt_nonneg _
  exact h1.trans ((mul_le_of_le_one_left (Real.rpow_nonneg h5 r) h3).trans (Real.rpow_le_rpow h5 h4 hr0.le))

/-- The mass `s₀` below which the second bound suffices. -/
theorem exists_mass (N K α Q : ℝ) (hα : 0 < α) (hK : K < Q) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ (1 + √(N * s₀)) ^ (2 * α) * K ≤ Q := by
  have hc : Continuous fun s : ℝ => (1 + √(N * s)) ^ (2 * α) * K :=
    ((continuous_const.add (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))).rpow_const
      fun s => Or.inr (by positivity)).mul continuous_const
  have h1 : Tendsto (fun s : ℝ => (1 + √(N * s)) ^ (2 * α) * K) (𝓝[>] 0) (𝓝 K) := by
    have h2 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h2
  obtain ⟨s, h3, h4⟩ := ((h1.eventually_lt_const hK).and self_mem_nhdsWithin).exists
  exact ⟨s, h4, h3.le⟩

/-- Lemma 17.1, with `r = α / l` and `h = 1 - r / 2`. The hypothesis on `α` is `α < log q / log (1/p)` if the sum of `ω` is
`1/p`. -/
theorem scalar_bound [Nonempty ι] (b : ι → ZMod q) (hb : Function.Injective b) (ω : ι → ℝ) (hω0 : ∀ x, 0 < ω x)
    (hω1 : ∀ x, ω x ≤ 1) (α : ℝ) (hα : 0 < α) (hΩ : (∑ x, ω x) ^ α < q) :
    ∀ᶠ l : ℕ in atTop, ∀ u : ι → ℝ, (∀ x, 0 ≤ u x) → ∑ x, u x = 1 →
      ∑ ζ, ‖S b (fun x => ω x ^ (α / l / 2) * u x ^ (1 - α / l / 2)) ζ‖ ^ (2 * l) ≤ (q : ℝ) := by
  set Ω := ∑ x, ω x
  have hΩ0 : 0 < Ω := sum_pos (fun x _ => hω0 x) univ_nonempty
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hq : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  obtain ⟨δ, hδ0, -, hδ⟩ := exists_gap q
  set β := δ / Fintype.card ι
  have hβ : 0 < β := div_pos hδ0 hN
  have hK : 1 + (q - 1) * Real.exp (-(β * (1 / 4096))) < q := by
    have h1 : Real.exp (-(β * (1 / 4096))) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    nlinarith
  obtain ⟨s₀, hs₀, hK'⟩ := exists_mass (Fintype.card ι) _ α q hα hK
  have hlim : Tendsto (fun l : ℕ => α / (l : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat α
  have e2 := hlim.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)
  have e3 : ∀ᶠ l : ℕ in atTop, (Fintype.card ι : ℝ) ^ (α / (l : ℝ)) ≤ 2 := by
    have h1 := (Real.continuousAt_const_rpow (b := 0) hN.ne').tendsto.comp hlim
    rw [Real.rpow_zero] at h1
    exact h1.eventually_le_const (by norm_num)
  have e4 : ∀ᶠ l : ℕ in atTop, Ω ^ (α / (l : ℝ) / 2) ≤ 2 := by
    have h0 : Tendsto (fun l : ℕ => α / (l : ℝ) / 2) atTop (𝓝 0) := by simpa using hlim.div_const 2
    have h1 := (Real.continuousAt_const_rpow (b := 0) hΩ0.ne').tendsto.comp h0
    rw [Real.rpow_zero] at h1
    exact h1.eventually_le_const (by norm_num)
  have e6 : ∀ᶠ l : ℕ in atTop, Ω ^ α * (1 + (q - 1) * Real.exp (-(β * s₀ * l))) ≤ q := by
    have h0 : Tendsto (fun l : ℕ => -(β * s₀ * (l : ℝ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hβ hs₀))
    have h1 := (((Real.tendsto_exp_atBot.comp h0).const_mul ((q : ℝ) - 1)).const_add 1).const_mul (Ω ^ α)
    simp only [mul_zero, add_zero, mul_one] at h1
    exact h1.eventually_le_const hΩ
  filter_upwards [eventually_ge_atTop 1, e2, e3, e4, Scalar.eventually_exponent α, e6] with l hl1 h2 h3 h4 h5 h6 u hu0 hu1
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  set r := α / (l : ℝ) with hr
  have hr0 : 0 < r := div_pos hα hl0
  have hrl : r * l = α := div_mul_cancel₀ α hl0.ne'
  have hh : 0 < 1 - r / 2 := by linarith
  -- the masses `v`
  set v : ι → ℝ := fun x => ω x ^ (r / 2 / (1 - r / 2)) * u x with hv
  have hv0 (x) : 0 ≤ v x := mul_nonneg (Real.rpow_nonneg (hω0 x).le _) (hu0 x)
  have hvu (x) : v x ≤ u x := mul_le_of_le_one_left (hu0 x) (Real.rpow_le_one (hω0 x).le (hω1 x) (by positivity))
  have hv1 : ∑ x, v x ≤ 1 := (sum_le_sum fun x _ => hvu x).trans_eq hu1
  have hvx (x) : v x ≤ 1 := (single_le_sum (fun x _ => hv0 x) (mem_univ x)).trans hv1
  have hc : (fun x => ω x ^ (r / 2) * u x ^ (1 - r / 2)) = fun x => v x ^ (1 - r / 2) := by
    funext x
    rw [hv, Real.mul_rpow (Real.rpow_nonneg (hω0 x).le _) (hu0 x), ← Real.rpow_mul (hω0 x).le, div_mul_cancel₀ _ hh.ne']
  have hc0 (x) : 0 ≤ v x ^ (1 - r / 2) := Real.rpow_nonneg (hv0 x) _
  -- the first bound
  have hA1 : ∑ x, v x ^ (1 - r / 2) ≤ Ω ^ (r / 2) := by
    have h7 := holder_sum univ ω u (fun x _ => (hω0 x).le) (fun x _ => hu0 x) (1 - r / 2) hh (by linarith)
    rw [hu1, Real.one_rpow, mul_one, sub_sub_cancel] at h7
    rwa [← hc]
  have hA0 : 0 < ∑ x, v x ^ (1 - r / 2) := by
    obtain ⟨x, -, hx⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ : ι => (0 : ℝ)) (g := u) (by simp [hu1])
    exact sum_pos' (fun x _ => hc0 x) ⟨x, mem_univ x, Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos (hω0 x) _) hx) _⟩
  rw [hc]
  obtain ⟨y, -, hy⟩ := exists_max_image univ (fun x => v x ^ (1 - r / 2)) univ_nonempty
  set s := ∑ x ∈ univ.erase y, v x
  have hs0 : 0 ≤ s := sum_nonneg fun x _ => hv0 x
  by_cases hsmall : l * s ≤ 1 / 4096
  · exact case_small b hb v hv0 hv1 l hl1 r hr0 h2 h3 h5 y hsmall
  have hbig : 1 / 4096 < l * s := not_le.1 hsmall
  have hsc : s ≤ ∑ x ∈ univ.erase y, v x ^ (1 - r / 2) := sum_le_sum fun x _ =>
    Real.self_le_rpow_of_le_one (hv0 x) (hvx x) (by linarith)
  have h7 := decay b hb _ hc0 y (fun x => hy x (mem_univ x)) δ hδ0.le hδ hA0 (hA1.trans h4) s hs0 hsc l
  refine h7.trans ?_
  have hE (t : ℝ) (ht : t ≤ β * s * l) :
      1 + ((q : ℝ) - 1) * Real.exp (-(β * s * l)) ≤ 1 + (q - 1) * Real.exp (-t) := by
    have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ht)) (by linarith : (0 : ℝ) ≤ q - 1)
    linarith
  have hE0 (t : ℝ) : 0 ≤ 1 + ((q : ℝ) - 1) * Real.exp t :=
    add_nonneg zero_le_one (mul_nonneg (by linarith) (Real.exp_pos _).le)
  by_cases hs : s₀ ≤ s
  · refine (mul_le_mul ?_ (hE (β * s₀ * l) ?_) (hE0 _) (Real.rpow_nonneg hΩ0.le α)).trans h6
    · refine (pow_le_pow_left₀ hA0.le hA1 _).trans_eq ?_
      rw [← Real.rpow_mul_natCast hΩ0.le]
      congr 1
      push_cast
      linarith
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hβ.le) hl0.le
  · refine (mul_le_mul ?_ (hE (β * (1 / 4096)) ?_) (hE0 _) (Real.rpow_nonneg (by positivity) _)).trans hK'
    · have h8 := second_bound v hv0 hv1 r hr0 (by linarith) y s₀ (not_le.1 hs).le
      refine (pow_le_pow_left₀ hA0.le h8 _).trans_eq ?_
      rw [← Real.rpow_mul_natCast (by positivity)]
      congr 1
      push_cast
      linarith
    · nlinarith

end FiniteMath.LawEvery
