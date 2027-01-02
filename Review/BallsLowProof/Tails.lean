module

public import Review.BallsSliceProof.Conditional
public import Review.BallsLowProof.Absence

@[expose] public section

/-! # Tails of one and two scores in an environment -/

set_option linter.unusedSectionVars false
noncomputable section
namespace BallsLow
open Finset MeasureTheory Filter Topology ProbabilityTheory
open BallsNormal (gauss Nonaffine)
open BallsGumbel (Q phi mills phi_pos)
open BallsGroup (Table Grouped W M Frequent places width log_top)
open BallsRows (tables env given)
open scoped Classical

lemma Q_pos {u : ℝ} (hu : 0 < u) : 0 < Q u := by
  have := (mills hu).2
  have p := phi_pos u
  have : 0 < phi u / u := by positivity
  have h2 : 0 < 1 + 1 / u ^ 2 := by positivity
  by_contra h
  nlinarith [(mills hu).2, not_lt.1 h]

lemma phi_ratio (u v : ℝ) : phi v = phi u * Real.exp ((u ^ 2 - v ^ 2) / 2) := by
  unfold phi; rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Close arguments give close tails. -/
lemma Q_near {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 10 ∧ ∀ u v : ℝ, 1 / δ ≤ u → |v - u| * u ≤ δ → Q v ≤ (1 + ε) * Q u := by
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 10 ∧ 20 * δ ≤ ε := ⟨min (1 / 10) (ε / 20), by positivity, min_le_left _ _, by linarith [min_le_right (1 / 10 : ℝ) (ε / 20)]⟩
  refine ⟨δ, d0, d1, fun u v hu hv => ?_⟩
  have u10 : 10 ≤ u := by refine le_trans ?_ hu; rw [le_div_iff₀ d0]; linarith
  have u0 : 0 < u := by linarith
  have a1 : |v - u| ≤ δ := by
    have := abs_nonneg (v - u); nlinarith
  obtain ⟨l1, l2⟩ := abs_le.1 a1
  have v0 : 0 < v := by linarith
  have m1 := (mills v0).1
  have m2 := (mills u0).2
  have q0 := Q_pos u0
  have e1 : Real.exp ((u ^ 2 - v ^ 2) / 2) ≤ 1 + 4 * δ := by
    have h1 : (u ^ 2 - v ^ 2) / 2 ≤ 3 / 2 * δ := by
      have : u ^ 2 - v ^ 2 = (u - v) * (u + v) := by ring
      have h2 : (u - v) * (u + v) ≤ |v - u| * (u + v) := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith); rw [abs_sub_comm]; exact le_abs_self _
      have h3 : |v - u| * v ≤ 2 * δ := by
        calc _ ≤ |v - u| * (2 * u) := by gcongr; linarith
          _ = 2 * (|v - u| * u) := by ring
          _ ≤ _ := by linarith
      rw [this]; nlinarith
    have h4 : |3 / 2 * δ| ≤ 1 := by rw [abs_of_pos (by positivity)]; linarith
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h4)).2
    calc _ ≤ Real.exp (3 / 2 * δ) := Real.exp_le_exp.2 h1
      _ ≤ _ := by nlinarith
  have e2 : u ≤ (1 + 2 * δ) * v := by nlinarith
  have e3 : 1 / u ^ 2 ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ d0).1 hu
    nlinarith
  have p0 := phi_pos u
  calc Q v ≤ phi v / v := m1
    _ = phi u / u * (Real.exp ((u ^ 2 - v ^ 2) / 2) * (u / v)) := by rw [phi_ratio u v]; field_simp
    _ ≤ (1 + 1 / u ^ 2) * Q u * ((1 + 4 * δ) * (1 + 2 * δ)) := by
        have : u / v ≤ 1 + 2 * δ := by rw [div_le_iff₀ v0]; exact e2
        gcongr
    _ ≤ (1 + δ) * Q u * ((1 + 4 * δ) * (1 + 2 * δ)) := by gcongr
    _ ≤ _ := by
        have : (1 + δ) * ((1 + 4 * δ) * (1 + 2 * δ)) ≤ 1 + ε := by nlinarith [mul_pos d0 d0, mul_pos (mul_pos d0 d0) d0]
        nlinarith

/-- Tails at multiples of sqrt(log n) are at least a power of n. -/
lemma Q_power (V : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 1 ≤ t → t ≤ V * √(Real.log n) → (n : ℝ) ^ (-(V ^ 2 / 2 + 1)) ≤ Q t := by
  have h1 := BallsGroup.log_pow_small 1 (s := 1) one_pos
  have big := (h1.const_mul (2 * √(2 * Real.pi) * (V ^ 2 + 1)))
  rw [mul_zero] at big
  filter_upwards [big.eventually_le_const one_pos, log_top.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hn l1 n1 t t1 t2
  have nr : (0 : ℝ) < n := by exact_mod_cast n1
  set L := Real.log n
  have t0 : 0 < t := by linarith
  have sL : √L ^ 2 = L := Real.sq_sqrt (by linarith)
  have tt : t ^ 2 ≤ V ^ 2 * L := by
    rw [← sL, ← mul_pow]; gcongr
  have m := (mills t0).2
  have q0 := Q_pos t0
  have m' : phi t / t ≤ 2 * Q t := by
    refine m.trans ?_
    have : 1 / t ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    nlinarith
  have tV : t ≤ (V ^ 2 + 1) * L := by nlinarith
  have pt : (n : ℝ) ^ (-(V ^ 2 / 2)) ≤ Real.exp (-(t ^ 2 / 2)) := by
    rw [Real.rpow_def_of_pos nr]; refine Real.exp_le_exp.2 ?_; change L * _ ≤ _; nlinarith
  have s0 : 0 < √(2 * Real.pi) := by positivity
  rw [pow_one, Real.rpow_one, ← mul_div_assoc, div_le_one nr] at hn
  have e : (n : ℝ) ^ (-(V ^ 2 / 2 + 1)) = (n : ℝ) ^ (-(V ^ 2 / 2)) / n := by rw [neg_add, ← sub_eq_add_neg, Real.rpow_sub nr, Real.rpow_one]
  rw [e, div_le_iff₀ nr]
  calc (n : ℝ) ^ (-(V ^ 2 / 2)) ≤ Real.exp (-(t ^ 2 / 2)) := pt
    _ = phi t / t * (√(2 * Real.pi) * t) := by unfold phi; field_simp
    _ ≤ 2 * Q t * (√(2 * Real.pi) * ((V ^ 2 + 1) * L)) := by gcongr
    _ = Q t * (2 * √(2 * Real.pi) * (V ^ 2 + 1) * L) := by ring
    _ ≤ _ := by gcongr

lemma form_scaled {m : ℕ} (v : Fin m → ℝ) {σ : ℝ} (hσ : 0 < σ) (h : ∑ k, v k * v k = σ ^ 2) (t : ℝ) :
    (gauss (Fin m)).real {ξ | t < ∑ k, v k * ξ k} = Q (t / σ) := by
  have := BallsGumbel.form_tail (F := Fin m) univ (fun k => v k / σ) (by
    simp only [div_pow, ← sum_div]; rw [← h]; simp only [← sq]; exact div_self (by rw [show ∑ k, v k ^ 2 = σ ^ 2 by rw [← h]; simp only [sq]]; positivity)) (t / σ)
  rw [← this]; congr 1; ext ξ
  simp only [Set.mem_ofPred_eq, div_mul_eq_mul_div, ← sum_div]
  rw [div_lt_div_iff_of_pos_right hσ]

set_option maxHeartbeats 2000000 in
/-- The tail of one score, less its conditional mean, is a normal tail up to a factor near one. -/
theorem single_tail {η : ℝ} (hη : 0 < η) {h : ℕ} {f : ℕ → ℝ} (hf : Nonaffine h f) {v V ε : ℝ} (v0 : 0 < v) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n → ∀ (G : Type) [Fintype G] (ρ : Fin n → Option G), Grouped (width n) ρ →
      ∀ X₀ ∈ tables n d, Frequent h (d / n) ρ X₀ → ∀ I ∈ places ρ h, ∀ t : ℝ, v * √(Real.log n) ≤ t → t ≤ V * √(Real.log n) →
        (1 - ε) * Q t ≤ given ρ d X₀ (fun X => √n * t < W h (d / n) f X I - M h (d / n) f ρ X₀ I) ∧
          given ρ d X₀ (fun X => √n * t < W h (d / n) f X I - M h (d / n) f ρ X₀ I) ≤ (1 + ε) * Q t := by
  obtain ⟨δ, δ0, δ1, near⟩ := Q_near (ε := ε / 8) (by positivity)
  obtain ⟨D, hD⟩ := exists_nat_ge (V ^ 2 / 2 + 1 + 1)
  set τ : ℝ := min (ε / 8) (min (1 / 4) (δ / (8 * (V ^ 2 + 1)))) with hτ
  have τ0 : 0 < τ := by positivity
  obtain ⟨n₁, H⟩ := BallsSlice.conditional (η := η) (B := 1) hη zero_le_one h D hf τ0
  have w1 : Tendsto (fun n : ℕ => V ^ 2 * (Real.log n ^ 1 / (n : ℝ) ^ (1 / 4 : ℝ)) + |V| * (Real.log n ^ 1 / (n : ℝ) ^ (1 / 4 : ℝ))) atTop (𝓝 0) := by
    have a := BallsGroup.log_pow_small 1 (s := 1 / 4) (by norm_num)
    simpa using (a.const_mul (V ^ 2)).add (a.const_mul |V|)
  have w2 : Tendsto (fun n : ℕ => v * √(Real.log n)) atTop atTop := (Real.tendsto_sqrt_atTop.comp log_top).const_mul_atTop v0
  have w3 : Tendsto (fun n : ℕ => (8 / ε) / (n : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨n₂, h₂⟩ := eventually_atTop.1 ((((Q_power V).and (w1.eventually_le_const (show 0 < δ / 4 by positivity))).and
    ((w2.eventually_ge_atTop (2 / δ + 2)).and (w3.eventually_le_const one_pos))).and (log_top.eventually_ge_atTop 1))
  refine ⟨max (max n₁ n₂) 1, fun n d hn d1 d2 G _ ρ hρ X₀ h₀ ft I hI t t1 t2 => ?_⟩
  obtain ⟨⟨⟨qp, s1⟩, s2, s3⟩, l1⟩ := h₂ n (by omega)
  have nr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have nr1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have sn : 0 < √(n : ℝ) := Real.sqrt_pos.2 nr
  set L := Real.log n
  have L0 : 0 < L := by linarith
  have sL : √L ^ 2 = L := Real.sq_sqrt L0.le
  have sL1 : 1 ≤ √L := Real.one_le_sqrt.2 l1
  have td : 2 / δ + 2 ≤ t := s2.trans t1
  have dd : 0 < 2 / δ := by positivity
  have tp : 0 < t := by linarith
  have V0 : 0 < V := by by_contra hV; nlinarith [not_lt.1 hV]
  have tt : t ^ 2 ≤ V ^ 2 * L := by rw [← sL, ← mul_pow]; gcongr
  obtain ⟨m, w, cov, tails⟩ := H n d (by omega) d1 d2 G ρ hρ X₀ h₀ ft (fun _ => I) fun _ => hI
  have p0 : (0 : ℝ) < d / n := by have : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) d1; positivity
  have p1 : (d / n : ℝ) < 1 := by rw [div_lt_one nr]; nlinarith
  have c0 := cov 0 0
  rw [inter_self, (mem_filter.1 hI).2.1, BallsGumbel.rho_full p0 p1 hf] at c0
  -- the variance
  set S := ∑ k, w 0 k * w 0 k with hS
  have τL : τ / L ≤ 1 / 4 := by
    have : τ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
    calc τ / L ≤ τ / 1 := by gcongr
      _ ≤ _ := by linarith
  obtain ⟨c1, c2⟩ := abs_le.1 c0
  have S0 : 3 / 4 ≤ S := by linarith
  set σ := √S with hσ
  have σ0 : 0 < σ := Real.sqrt_pos.2 (by linarith)
  have σS : S = σ ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have σ1 : |σ - 1| ≤ τ / L := by
    have e : (σ - 1) * (σ + 1) = S - 1 := by rw [σS]; ring
    have : |σ - 1| * (σ + 1) ≤ τ / L := by rw [← abs_of_pos (show 0 < σ + 1 by linarith), ← abs_mul, e]; exact c0
    have := abs_nonneg (σ - 1); nlinarith
  have σh : 1 / 2 ≤ σ := by obtain ⟨a, b⟩ := abs_le.1 σ1; linarith
  -- the shifted thresholds
  set s : ℝ := (n : ℝ) ^ (-(1 / 2) + τ) with hs
  have s0 : 0 < s := by positivity
  have sle : s ≤ 1 / (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [one_div, ← Real.rpow_neg nr.le]
    refine Real.rpow_le_rpow_of_exponent_le nr1 ?_
    have : τ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have close : ∀ t' : ℝ, |t' - t| ≤ s → |t' / σ - t| * t ≤ 3 / 4 * δ := by
    intro t' ht'
    have e : t' / σ - t = ((t' - t) - t * (σ - 1)) / σ := by field_simp; ring
    rw [e, abs_div, abs_of_pos σ0, div_mul_eq_mul_div, div_le_iff₀ σ0]
    have b1 : |t' - t - t * (σ - 1)| ≤ s + t * (τ / L) := by
      refine (abs_sub _ _).trans (add_le_add ht' ?_)
      rw [abs_mul, abs_of_pos tp]; gcongr
    have b2 : t * (τ / L) * t ≤ δ / 8 := by
      have t3 : τ ≤ δ / (8 * (V ^ 2 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      calc _ = τ * (t ^ 2 / L) := by ring
        _ ≤ τ * V ^ 2 := by gcongr; rw [div_le_iff₀ L0]; exact tt
        _ ≤ δ / (8 * (V ^ 2 + 1)) * V ^ 2 := by gcongr
        _ ≤ _ := by rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have b3 : s * t ≤ δ / 4 := by
      refine le_trans ?_ s1
      have : t ≤ |V| * L ^ 1 := by rw [abs_of_pos V0, pow_one]; refine t2.trans ?_; gcongr; nlinarith
      have x0 : 0 ≤ V ^ 2 * (L ^ 1 / (n : ℝ) ^ (1 / 4 : ℝ)) := by positivity
      calc s * t ≤ 1 / (n : ℝ) ^ (1 / 4 : ℝ) * (|V| * L ^ 1) := by gcongr
        _ = |V| * (L ^ 1 / (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ ≤ _ := by linarith
    calc _ ≤ (s + t * (τ / L)) * t := by gcongr
      _ ≤ 3 / 4 * δ * (1 / 2) := by nlinarith
      _ ≤ _ := by gcongr
  have q0 := Q_pos tp
  -- the additive error
  have add : 1 / (n : ℝ) ^ D ≤ ε / 8 * Q t := by
    have a1 := qp t (by linarith) t2
    have a2 : 1 / (n : ℝ) ^ D ≤ (n : ℝ) ^ (-(V ^ 2 / 2 + 1)) / n := by
      rw [← Real.rpow_natCast, one_div, ← Real.rpow_neg nr.le]
      nth_rewrite 3 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_sub nr]
      exact Real.rpow_le_rpow_of_exponent_le nr1 (by linarith)
    have a3 : 1 / (n : ℝ) ≤ ε / 8 := by
      rw [div_le_one nr] at s3
      rw [div_le_iff₀ nr]; rw [div_le_iff₀ hε] at s3; linarith
    calc _ ≤ (n : ℝ) ^ (-(V ^ 2 / 2 + 1)) / n := a2
      _ = 1 / n * (n : ℝ) ^ (-(V ^ 2 / 2 + 1)) := by ring
      _ ≤ _ := by gcongr
  have T := tails Unit (fun _ i => if i = 0 then 1 else 0) (fun _ i => by split_ifs <;> simp) fun _ => t
  simp only [Fin.sum_univ_two, forall_const, ite_true, one_mul, Fin.isValue, one_ne_zero, ite_false, zero_mul, add_zero] at T
  rw [form_scaled _ σ0 σS, form_scaled _ σ0 σS] at T
  have τe : τ ≤ ε / 8 := min_le_left _ _
  have d12 : 1 / δ ≤ 2 / δ := by gcongr; norm_num
  have u1 := near t ((t - s) / σ) (by linarith) ((close (t - s) (by rw [show t - s - t = -s by ring, abs_neg, abs_of_pos s0])).trans (by linarith))
  have ev : ∀ X : Table n, (√n * t < W h (d / n) f X I - M h (d / n) f ρ X₀ I) ↔ t < (W h (d / n) f X I - M h (d / n) f ρ X₀ I) / √n := fun X => by
    rw [lt_div_iff₀ sn, mul_comm]
  have cl2 := close (t + s) (by rw [show t + s - t = s by ring, abs_of_pos s0])
  set u' := (t + s) / σ with hu'
  have t10 : 10 ≤ t := by
    have : 10 ≤ 1 / δ := by rw [le_div_iff₀ δ0]; linarith
    linarith
  have small : |u' - t| ≤ 1 := by
    have := abs_nonneg (u' - t); nlinarith
  obtain ⟨b1, b2⟩ := abs_le.1 small
  have u2 : Q t ≤ (1 + ε / 8) * Q u' := near u' t (by linarith) (by
    rw [abs_sub_comm]
    calc _ ≤ |u' - t| * (11 / 10 * t) := by gcongr; linarith
      _ = 11 / 10 * (|u' - t| * t) := by ring
      _ ≤ 11 / 10 * (3 / 4 * δ) := by gcongr
      _ ≤ _ := by linarith)
  constructor
  · have gg : BallsRows.given ρ d X₀ (fun X => √n * t < W h (d / n) f X I - M h (d / n) f ρ X₀ I) =
        BallsRows.given ρ d X₀ (fun X => t < (W h (d / n) f X I - M h (d / n) f ρ X₀ I) / √n) := by
      exact le_antisymm (BallsRows.given_mono fun X => (ev X).1) (BallsRows.given_mono fun X => (ev X).2)
    rw [gg]
    set g := BallsRows.given ρ d X₀ (fun X => t < (W h (d / n) f X I - M h (d / n) f ρ X₀ I) / √n) with hg
    have g0 : 0 ≤ g := BallsRows.given_nonneg _
    have T2 : Q u' ≤ (1 + τ) * g + 1 / (n : ℝ) ^ D := T.2
    have T3 : Q u' ≤ (1 + ε / 8) * g + ε / 8 * Q t := T2.trans (by gcongr)
    have T4 : Q t ≤ (1 + ε / 8) * ((1 + ε / 8) * g + ε / 8 * Q t) := u2.trans (by gcongr)
    have T5 : (1 - ε / 8 - (ε / 8) ^ 2) * Q t ≤ (1 + ε / 8) ^ 2 * g := by nlinarith
    have T6 : (1 - ε) * (1 + ε / 8) ^ 2 ≤ 1 - ε / 8 - (ε / 8) ^ 2 := by nlinarith [mul_pos hε hε, mul_pos (mul_pos hε hε) hε]
    have T7 : (1 + ε / 8) ^ 2 * ((1 - ε) * Q t) ≤ (1 + ε / 8) ^ 2 * g := by
      calc _ = (1 - ε) * (1 + ε / 8) ^ 2 * Q t := by ring
        _ ≤ (1 - ε / 8 - (ε / 8) ^ 2) * Q t := by gcongr
        _ ≤ _ := T5
    exact le_of_mul_le_mul_left T7 (by positivity)
  · have q1 : 0 ≤ Q ((t - s) / σ) := by unfold Q; positivity
    have T1 : BallsRows.given ρ d X₀ (fun X => t ≤ (W h (d / n) f X I - M h (d / n) f ρ X₀ I) / √n) ≤ (1 + τ) * Q ((t - s) / σ) + 1 / (n : ℝ) ^ D := T.1
    refine (BallsRows.given_mono fun X hX => ((ev X).1 hX).le).trans (T1.trans ?_)
    have k : (1 + ε / 8) * (1 + ε / 8) + ε / 8 ≤ 1 + ε := by nlinarith
    calc _ ≤ (1 + ε / 8) * ((1 + ε / 8) * Q t) + ε / 8 * Q t := by gcongr
      _ = ((1 + ε / 8) * (1 + ε / 8) + ε / 8) * Q t := by ring
      _ ≤ _ := by gcongr

end BallsLow
