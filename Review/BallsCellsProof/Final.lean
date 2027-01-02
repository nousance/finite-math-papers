module

public import Review.BallsCellsProof.Change

@[expose] public section

/-! The comparison with explicit uniformity. -/

noncomputable section
namespace BallsCell
open Finset BallsNormal MeasureTheory Filter
open scoped Classical ENNReal

lemma eventually_x (D : ℕ) (b : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x : ℝ in atTop, b ≤ x ∧ 4 ≤ x ∧ Real.exp (-x) ≤ ε ∧ Real.exp (-x) ≤ 1 / x ^ D := by
  have h1 : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (nhds 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero D
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop 4, h1.eventually (Iic_mem_nhds hε),
    h2.eventually (Iic_mem_nhds one_pos)] with x a1 a2 a3 a4
  refine ⟨a1, a2, a3, ?_⟩
  rw [le_div_iff₀ (by positivity), mul_comm]; exact a4

variable {J G ι R : Type} [Fintype J] [Fintype G] [Fintype ι] [Fintype R]

lemma pts_card (cl : J → G) (kd : ι → G) (ref : G → ι) (q : ι → ℝ) (A : R → ι → ℤ) (v : R → ℤ) (pv : R → ι) :
    #(pts cl kd ref q A v pv) ≤ (Fintype.card J + 1) ^ Fintype.card ι := by
  unfold pts
  refine (card_filter_le _ _).trans ?_
  rw [Fintype.card_piFinset, prod_const, card_univ, Int.card_Icc]
  have : ((Fintype.card J : ℤ) + 1 - 0).toNat = Fintype.card J + 1 := by omega
  rw [this]
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (Fintype.card_le_of_injective _ Subtype.val_injective)

/-- The hypotheses with all parameters. -/
structure Setting (n B P : ℝ) (cl : J → G) (kd : ι → G) (ref : G → ι) (q : ι → ℝ) (A : R → ι → ℤ) (v : R → ℤ) (pv : R → ι) : Prop where
  good : Good kd ref A pv
  q_pos : ∀ i, 0 < q i
  q_sum : ∀ g, ∑ i with kd i = g, q i = 1
  trials : |(Fintype.card J : ℝ) - n| ≤ B
  few : (Fintype.card ι : ℝ) ≤ P
  large : ∀ i, n / P ≤ mean cl kd q i
  A_le : ∀ r i, |(A r i : ℝ)| ≤ B
  v_near : ∀ r, |(v r : ℝ) - ∑ i, (A r i : ℝ) * mean cl kd q i| ≤ B

variable {cl : J → G} {kd : ι → G} {ref : G → ι} {q : ι → ℝ} {A : R → ι → ℤ} {v : R → ℤ} {pv : R → ι} {n B P x : ℝ}

lemma q_le (h : Setting n B P cl kd ref q A v pv) (i : ι) : q i ≤ 1 := by
  rw [← h.q_sum (kd i)]
  exact single_le_sum (f := q) (fun i _ => (h.q_pos i).le) (mem_filter.2 ⟨mem_univ _, rfl⟩)

lemma mean_le (h : Setting n B P cl kd ref q A v pv) (i : ι) : mean cl kd q i ≤ Fintype.card J := by
  unfold mean
  have h1 : (size cl (kd i) : ℝ) ≤ Fintype.card J := by exact_mod_cast card_le_univ _
  have := q_le h i
  have := h.q_pos i
  nlinarith [Nat.cast_nonneg (α := ℝ) (size cl (kd i))]

lemma slice_of (h : Setting n B P cl kd ref q A v pv) (hB : 1 ≤ B) (hP : 1 ≤ P) (hx : x ^ 100 = n) (x4 : 4 ≤ x) (hPx : P ≤ x)
    (hxB : 60 * B ≤ x) {δ : ℝ} (hδ : 60 * B / x ≤ δ) :
    Slice (mean cl kd q) (lin kd ref A pv) (comp kd ref 0 (part kd ref A pv 0 (off cl kd q A v))) (fun f => mean cl kd q f.1)
      (pts cl kd ref q A v pv) (nat cl kd ref q A v pv) (2 * n) (6 * B * P ^ 2) (x ^ 55) δ := by
  have x0 : 0 < x := by linarith
  have x1 : 1 ≤ x := by linarith
  have P0 : 0 < P := by linarith
  have B0 : 0 < B := by linarith
  have mono : ∀ {a b : ℕ}, a ≤ b → x ^ a ≤ x ^ b := fun h => pow_le_pow_right₀ x1 h
  have hn : 0 < n := by rw [← hx]; positivity
  have xn : x ≤ n := by rw [← hx]; simpa using mono (show 1 ≤ 100 by norm_num)
  have Mlow : ∀ i, x ^ 99 ≤ mean cl kd q i := by
    intro i
    refine le_trans ?_ (h.large i)
    rw [le_div_iff₀ P0, ← hx]
    calc x ^ 99 * P ≤ x ^ 99 * x := by gcongr
      _ = x ^ 100 := by ring
  have Mpos : ∀ i, 0 < mean cl kd q i := fun i => (pow_pos x0 _).trans_le (Mlow i)
  have hJ : (Fintype.card J : ℝ) ≤ n + B := by linarith [(abs_le.1 h.trials).2]
  have P2 : P ≤ P ^ 2 := by nlinarith
  refine ⟨Mpos, fun i => (mean_le h i).trans (by linarith), by linarith, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu i
    refine (part_bound h.good hB hP h.few h.A_le (u := u) (e := 0) (m := 1) (c := 0) zero_le_one le_rfl hu (by simp) i).trans (le_of_eq ?_)
    ring
  · intro i
    refine (part_bound h.good hB hP h.few h.A_le (u := 0) (e := off cl kd q A v) (m := 0) (c := B) le_rfl B0.le (by simp) h.v_near i).trans ?_
    nlinarith
  · intro y hy i
    exact (nat_eq h.good h.q_sum ((mem_pts h.good h.q_sum).1 hy)).1 i
  · intro y hy; exact (mem_pts h.good h.q_sum).2 hy
  · intro i
    have h1 := Mlow i
    have h2 : 2 * x ^ 55 ≤ x ^ 99 := by
      calc 2 * x ^ 55 ≤ x * x ^ 55 := by gcongr; linarith
        _ = x ^ 56 := by ring
        _ ≤ _ := mono (by norm_num)
    linarith
  · calc 4 * (6 * B * P ^ 2) = 24 * B * P ^ 2 := by ring
      _ ≤ x * x ^ 2 := by gcongr; linarith
      _ = x ^ 3 := by ring
      _ ≤ _ := mono (by norm_num)
  · refine le_trans ?_ hδ
    have term : ∀ i, 2 / mean cl kd q i + 4 * (x ^ 55) ^ 3 / mean cl kd q i ^ 2 + x ^ 55 / mean cl kd q i +
        4 * (6 * B * P ^ 2) * x ^ 55 / mean cl kd q i ≤ 60 * B / x ^ 2 := by
      intro i
      have h1 := Mlow i
      have a1 : 2 / mean cl kd q i ≤ 2 * B / x ^ 2 := by
        calc _ ≤ 2 / x ^ 99 := by gcongr
          _ ≤ 2 / x ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) (mono (by norm_num))
          _ ≤ _ := by gcongr; linarith
      have a2 : 4 * (x ^ 55) ^ 3 / mean cl kd q i ^ 2 ≤ 4 * B / x ^ 2 := by
        calc _ ≤ 4 * (x ^ 55) ^ 3 / (x ^ 99) ^ 2 := by gcongr
          _ = 4 / x ^ 33 := by field_simp
          _ ≤ 4 / x ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) (mono (by norm_num))
          _ ≤ _ := by gcongr; linarith
      have a3 : x ^ 55 / mean cl kd q i ≤ B / x ^ 2 := by
        calc _ ≤ x ^ 55 / x ^ 99 := by gcongr
          _ = 1 / x ^ 44 := by field_simp
          _ ≤ 1 / x ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) (mono (by norm_num))
          _ ≤ _ := by gcongr
      have a4 : 4 * (6 * B * P ^ 2) * x ^ 55 / mean cl kd q i ≤ 24 * B / x ^ 2 := by
        calc _ ≤ 4 * (6 * B * x ^ 2) * x ^ 55 / x ^ 99 := by gcongr
          _ = 24 * B / x ^ 42 := by field_simp; ring
          _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (mono (by norm_num))
      have e : 60 * B / x ^ 2 = 2 * B / x ^ 2 + 4 * B / x ^ 2 + B / x ^ 2 + 24 * B / x ^ 2 + 29 * B / x ^ 2 := by ring
      have : 0 ≤ 29 * B / x ^ 2 := by positivity
      linarith
    refine (sum_le_card_nsmul _ _ _ fun i _ => term i).trans ?_
    rw [nsmul_eq_mul, card_univ]
    calc _ ≤ x * (60 * B / x ^ 2) := by gcongr; exact h.few.trans hPx
      _ = _ := by field_simp

lemma log_poly (x4 : 4 ≤ x) (hx : x ^ 100 = n) {a : ℝ} (ha : 1 ≤ a) : Real.log (a * n) ≤ a + 100 * x := by
  have x0 : 0 < x := by linarith
  rw [Real.log_mul (by linarith) (by rw [← hx]; positivity), ← hx, Real.log_pow]
  have h1 := Real.log_le_sub_one_of_pos (show 0 < a by linarith)
  have h2 := Real.log_le_sub_one_of_pos x0
  push_cast; linarith

lemma small_tail (h : Setting n B P cl kd ref q A v pv) (hB : 1 ≤ B) (hP : 1 ≤ P) (hx : x ^ 100 = n) (x4 : 4 ≤ x) (hPx : P ≤ x)
    (hxB : 60 * B ≤ x) {δ : ℝ} (hδ : δ ≤ 1) :
    tailD (mean cl kd q) (pts cl kd ref q A v pv) (2 * n) (x ^ 55) δ ≤ Real.exp (-x) ∧
      Real.exp (-((x ^ 55 / 2) ^ 2 / (4 * (2 * n)))) * 2 ^ Fintype.card (Free kd ref pv) ≤ Real.exp (-x) := by
  have x0 : 0 < x := by linarith
  have x1 : 1 ≤ x := by linarith
  have n0 : 0 < n := by rw [← hx]; positivity
  have xn : x ≤ n := by rw [← hx]; simpa using pow_le_pow_right₀ x1 (show 1 ≤ 100 by norm_num)
  have hι : (Fintype.card ι : ℝ) ≤ x := h.few.trans hPx
  have hJ : (Fintype.card J : ℝ) + 1 ≤ 2 * n := by linarith [(abs_le.1 h.trials).2]
  have x8 : 65536 * x ^ 2 ≤ x ^ 10 := by
    have : (4 : ℝ) ^ 8 ≤ x ^ 8 := by gcongr
    calc 65536 * x ^ 2 = 4 ^ 8 * x ^ 2 := by norm_num
      _ ≤ x ^ 8 * x ^ 2 := by gcongr
      _ = _ := by ring
  constructor
  · unfold tailD
    have c1 : (#(pts cl kd ref q A v pv) : ℝ) ≤ Real.exp (x * (2 + 100 * x)) := by
      have : (#(pts cl kd ref q A v pv) : ℝ) ≤ ((Fintype.card J : ℝ) + 1) ^ Fintype.card ι := by exact_mod_cast pts_card cl kd ref q A v pv
      refine this.trans ((pow_le_pow_left₀ (by positivity) hJ _).trans ?_)
      rw [← Real.exp_log (show 0 < 2 * n by linarith), ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have h1 := log_poly x4 hx (a := 2) (by norm_num)
      have h2 : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
      exact mul_le_mul hι h1 h2 x0.le
    have c2 : ∑ i, Real.log (2 * Real.pi * mean cl kd q i) / 2 ≤ x * (16 + 100 * x) := by
      have t : ∀ i ∈ (univ : Finset ι), Real.log (2 * Real.pi * mean cl kd q i) / 2 ≤ 16 + 100 * x := by
        intro i _
        have m0 : 0 < mean cl kd q i := (div_pos n0 (by linarith)).trans_le (h.large i)
        have h1 : 2 * Real.pi * mean cl kd q i ≤ 16 * n := by
          have := mean_le h i
          have p4 := Real.pi_le_four
          have := Real.pi_pos
          nlinarith
        have h2 := Real.log_le_log (by positivity) h1
        have h3 := log_poly x4 hx (a := 16) (by norm_num)
        have h4 : 0 ≤ Real.log (16 * n) := Real.log_nonneg (by linarith)
        linarith
      refine (sum_le_card_nsmul _ _ _ t).trans ?_
      rw [nsmul_eq_mul, card_univ]; gcongr
    refine (mul_le_mul_of_nonneg_right c1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e : (x ^ 55) ^ 2 / (4 * (2 * n)) = x ^ 10 / 8 := by rw [← hx]; field_simp; norm_num
    rw [e]
    nlinarith
  · have hF : (Fintype.card (Free kd ref pv) : ℝ) ≤ x :=
      le_trans (by exact_mod_cast Fintype.card_le_of_injective _ Subtype.val_injective) hι
    have c1 : (2 : ℝ) ^ Fintype.card (Free kd ref pv) ≤ Real.exp x := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      refine (pow_le_pow_left₀ (by norm_num) h2 _).trans ?_
      rw [← Real.exp_nat_mul, mul_one]; exact Real.exp_le_exp.2 hF
    refine (mul_le_mul_of_nonneg_left c1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e : (x ^ 55 / 2) ^ 2 / (4 * (2 * n)) = x ^ 10 / 32 := by rw [← hx]; field_simp; norm_num
    rw [e]
    nlinarith

/-- The Gaussian law on the slice, in the linear coordinates e and for the scaled variances M/n. -/
def gaussian {f : ℕ} (n : ℝ) (M : ι → ℝ) (e : (Fin f → ℝ) →ₗ[ℝ] (ι → ℝ)) (E : (ι → ℝ) → Prop) : ℝ :=
  (∫⁻ u in {u | E (e u)}, ENNReal.ofReal (Real.exp (-∑ i, e u i ^ 2 / (2 * (M i / n))))).toReal /
    (∫⁻ u, ENNReal.ofReal (Real.exp (-∑ i, e u i ^ 2 / (2 * (M i / n))))).toReal

lemma gaussian_gs {f : ℕ} (n0 : 0 < n) (M : ι → ℝ) (e : (Fin f → ℝ) →ₗ[ℝ] (ι → ℝ)) (E : (ι → ℝ) → Prop) :
    gaussian n M e E = gs M (Real.sqrt n • e) {w | E ((Real.sqrt n)⁻¹ • w)} := by
  have s0 : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 n0).ne'
  have hd : ∀ u, ENNReal.ofReal (Real.exp (-∑ i, e u i ^ 2 / (2 * (M i / n)))) = dens M (Real.sqrt n • e) u := by
    intro u; unfold dens quad
    congr 3; refine sum_congr rfl fun i _ => ?_
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_pow, Real.sq_sqrt n0.le, ← mul_div_assoc, div_div_eq_mul_div, mul_comm]
  have hs : {u | E (e u)} = {u | (Real.sqrt n • e) u ∈ {w | E ((Real.sqrt n)⁻¹ • w)}} := by
    ext u
    simp only [Set.mem_ofPred_eq, LinearMap.smul_apply]
    rw [smul_smul, inv_mul_cancel₀ s0, one_smul]
  unfold gaussian gs nu
  rw [Measure.restrict_univ]
  simp only [hd]
  rw [hs]

theorem cells (hB : 1 ≤ B) (D : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ P : ℝ, 1 ≤ P → P ≤ (n : ℝ) ^ (1 / 100 : ℝ) →
    ∀ (J G ι R : Type) [Fintype J] [Fintype G] [Fintype ι] [Fintype R] (cl : J → G) (kd : ι → G) (ref : G → ι) (q : ι → ℝ)
      (A : R → ι → ℤ) (v : R → ℤ) (pv : R → ι), Setting n B P cl kd ref q A v pv →
      ∀ (f : ℕ) (e : (Fin f → ℝ) →ₗ[ℝ] (ι → ℝ)), Function.Injective e → Set.range e = slice kd A →
        ∀ (T : Type) [Fintype T] (c : T → ι → ℝ), (∀ a i, |c a i| ≤ B) → ∀ t : T → ℝ,
          cond cl kd q A v (fun k => ∀ a, t a ≤ ∑ i, c a i * (((k i : ℝ) - mean cl kd q i) / Real.sqrt n)) ≤
              (1 + ε) * gaussian n (mean cl kd q) e (fun w => ∀ a, t a - 13 * B ^ 2 * P ^ 3 / Real.sqrt n < ∑ i, c a i * w i) + 1 / (n : ℝ) ^ D ∧
          gaussian n (mean cl kd q) e (fun w => ∀ a, t a + 13 * B ^ 2 * P ^ 3 / Real.sqrt n ≤ ∑ i, c a i * w i) ≤
              (1 + ε) * cond cl kd q A v (fun k => ∀ a, t a < ∑ i, c a i * (((k i : ℝ) - mean cl kd q i) / Real.sqrt n)) + 1 / (n : ℝ) ^ D := by
  obtain ⟨δ, δ0, δ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ Real.exp (2 * δ) ≤ 1 + ε / 2 := by
    refine ⟨min 1 (Real.log (1 + ε / 2) / 2), lt_min one_pos (by have := Real.log_pos (show 1 < 1 + ε / 2 by linarith); linarith), min_le_left _ _, ?_⟩
    rw [← Real.exp_log (show 0 < 1 + ε / 2 by linarith)]
    refine Real.exp_le_exp.2 ?_
    rw [Real.exp_log (show 0 < 1 + ε / 2 by linarith)]
    have := min_le_right 1 (Real.log (1 + ε / 2) / 2); linarith
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hlim.eventually (eventually_x (100 * D) (60 * B / δ) (ε := ε / 2 / (1 + ε)) (by positivity)))
  refine ⟨n₀, fun n hn P hP hPn J G ι R _ _ _ _ cl kd ref q A v pv h f e he her T _ c hc t => ?_⟩
  obtain ⟨b1, x4, b2, b3⟩ := hn₀ n hn
  obtain ⟨x, hxd⟩ : ∃ x, x = (n : ℝ) ^ (1 / 100 : ℝ) := ⟨_, rfl⟩
  rw [← hxd] at b1 x4 b2 b3 hPn
  have hx : x ^ 100 = n := by
    rw [hxd, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  have x0 : 0 < x := by linarith
  have n0 : (0 : ℝ) < n := by rw [← hx]; positivity
  have B0 : 0 < B := by linarith
  have hxB : 60 * B ≤ x := by rw [div_le_iff₀ δ0] at b1; nlinarith
  have hS := slice_of h hB hP hx x4 hPn hxB (δ := δ) (by rw [div_le_iff₀ x0]; rw [div_le_iff₀ δ0] at b1; linarith)
  obtain ⟨t1, t2⟩ := small_tail h hB hP hx x4 hPn hxB δ1
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = Real.exp (-x) := ⟨_, rfl⟩
  rw [← hκ] at b2 b3 t1 t2
  have κ0 : 0 < κ := hκ ▸ Real.exp_pos _
  have κ1 : κ * (1 + ε) ≤ ε / 2 := by rwa [le_div_iff₀ (by linarith)] at b2
  have κ2 : κ < 1 := by nlinarith
  have hfac : Real.exp (2 * δ) / (1 - κ) ≤ 1 + ε := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hD : κ ≤ 1 / (n : ℝ) ^ D := by rw [← hx, ← pow_mul]; exact b3
  have hJ : (Fintype.card J : ℝ) ≤ 2 * n := by
    have : x ≤ (n : ℝ) := by rw [← hx]; simpa using pow_le_pow_right₀ (show 1 ≤ x by linarith) (show 1 ≤ 100 by norm_num)
    linarith [(abs_le.1 h.trials).2]
  have hN : ∀ y ∈ pts cl kd ref q A v pv, ∀ i, (nat cl kd ref q A v pv y i : ℝ) ≤ 2 * n := fun y hy i =>
    le_trans (by exact_mod_cast nat_le h.good h.q_sum ((mem_pts h.good h.q_sum).1 hy) i) hJ
  have hcl : ∀ i, 0 < size cl (kd i) := by
    intro i
    have h1 := (div_pos n0 (by linarith : 0 < P)).trans_le (h.large i)
    unfold mean at h1
    rcases Nat.eq_zero_or_pos (size cl (kd i)) with h2 | h2
    · rw [h2] at h1; simp at h1
    · exact h2
  have s0 : 0 < Real.sqrt n := Real.sqrt_pos.2 n0
  have hfree : ∀ (u : Free kd ref pv → ℝ) f, lin kd ref A pv u (Subtype.val f) = u f := fun u f => lin_free u f
  -- the scores move little
  have move : ∀ w w' : ι → ℝ, (∀ i, |w i - w' i| ≤ 2 * (6 * B * P ^ 2)) → ∀ a,
      |∑ i, c a i * (w i / Real.sqrt n) - ∑ i, c a i * (w' i / Real.sqrt n)| < 13 * B ^ 2 * P ^ 3 / Real.sqrt n := by
    intro w w' hw a
    have e : ∑ i, c a i * (w i / Real.sqrt n) - ∑ i, c a i * (w' i / Real.sqrt n) = (∑ i, c a i * (w i - w' i)) / Real.sqrt n := by
      rw [← sum_sub_distrib, sum_div]; refine sum_congr rfl fun i _ => ?_; ring
    rw [e, abs_div, abs_of_pos s0]
    refine div_lt_div_of_pos_right ?_ s0
    have : |∑ i, c a i * (w i - w' i)| ≤ P * (B * (2 * (6 * B * P ^ 2))) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (B * (2 * (6 * B * P ^ 2))) fun i _ => ?_).trans ?_)
      · rw [abs_mul]; exact mul_le_mul (hc a i) (hw i) (abs_nonneg _) B0.le
      · rw [nsmul_eq_mul, card_univ]; exact mul_le_mul_of_nonneg_right h.few (by positivity)
    have p : 0 < B ^ 2 * P ^ 3 := by positivity
    nlinarith
  have mS : ∀ a, Measurable fun w : ι → ℝ => ∑ i, c a i * (w i / Real.sqrt n) := fun a =>
    Finset.measurable_fun_sum _ fun i _ => ((measurable_pi_apply i).div_const _).const_mul _
  have hinv : ∀ (w : ι → ℝ) a, ∑ i, c a i * ((Real.sqrt (n : ℝ))⁻¹ • w) i = ∑ i, c a i * (w i / Real.sqrt n) := by
    intro w a; refine sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]; rw [div_eq_inv_mul]
  -- the coordinates e
  have hinj : Function.Injective (lin kd ref A pv) := by
    intro u u' hu; funext f; rw [← hfree u f, ← hfree u' f, hu]
  have hinj2 : Function.Injective (Real.sqrt (n : ℝ) • e) := by
    intro u u' hu
    exact he (smul_right_injective _ s0.ne' hu)
  have hr : Set.range (lin kd ref A pv) = Set.range (Real.sqrt (n : ℝ) • e) := by
    rw [lin_range h.good, ← her]
    ext w; constructor
    · rintro ⟨u, rfl⟩
      refine ⟨(Real.sqrt (n : ℝ))⁻¹ • u, ?_⟩
      rw [LinearMap.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ s0.ne', one_smul]
    · rintro ⟨u, rfl⟩
      exact ⟨Real.sqrt (n : ℝ) • u, by rw [LinearMap.smul_apply, map_smul]⟩
  have gg : ∀ E : (ι → ℝ) → Prop, MeasurableSet {w | E ((Real.sqrt (n : ℝ))⁻¹ • w)} →
      gaussian n (mean cl kd q) e E = gs (mean cl kd q) (lin kd ref A pv) {w | E ((Real.sqrt (n : ℝ))⁻¹ • w)} := by
    intro E hE; rw [gaussian_gs n0, gs_change _ hinj hinj2 hr hE]
  have pcn : ∀ U, 0 ≤ pc (mean cl kd q) (pts cl kd ref q A v pv) (nat cl kd ref q A v pv) U := fun U =>
    div_nonneg (sum_nonneg fun y _ => (wt_pos y).le) (sum_nonneg fun y _ => (wt_pos y).le)
  have gsn : ∀ U, 0 ≤ gs (mean cl kd q) (lin kd ref A pv) U := fun U => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  constructor
  · obtain ⟨U, hU⟩ : ∃ U : Set (ι → ℝ), U = {w | ∀ a, t a ≤ ∑ i, c a i * (w i / Real.sqrt n)} := ⟨_, rfl⟩
    obtain ⟨V, hV⟩ : ∃ V : Set (ι → ℝ), V = {w | ∀ a, t a - 13 * B ^ 2 * P ^ 3 / Real.sqrt n < ∑ i, c a i * (w i / Real.sqrt n)} := ⟨_, rfl⟩
    have mU : MeasurableSet U := by
      rw [hU, Set.ofPred_forall]; exact MeasurableSet.iInter fun a => measurableSet_le measurable_const (mS a)
    have mV : MeasurableSet V := by
      rw [hV, Set.ofPred_forall]; exact MeasurableSet.iInter fun a => measurableSet_lt measurable_const (mS a)
    have eV : {w : ι → ℝ | (fun w : ι → ℝ => ∀ a, t a - 13 * B ^ 2 * P ^ 3 / Real.sqrt n < ∑ i, c a i * w i) ((Real.sqrt (n : ℝ))⁻¹ • w)} = V := by
      rw [hV]; ext w; simp only [Set.mem_ofPred_eq, hinv]
    rw [gg _ (by rw [eV]; exact mV), eV]
    have eU : cond cl kd q A v (fun k => ∀ a, t a ≤ ∑ i, c a i * (((k i : ℝ) - mean cl kd q i) / Real.sqrt n)) =
        cond cl kd q A v (fun k => (fun i => (k i : ℝ) - mean cl kd q i) ∈ U) := by rw [hU]; rfl
    rw [eU, cond_eq h.good h.q_pos h.q_sum hcl]
    have r := (ratio hS hN hfree κ2 t1 t2 mU mV).1 (by
      intro w hw w' hw'
      rw [hU] at hw; rw [hV]
      intro a
      have := (abs_lt.1 (move w w' hw' a)).2
      have := hw a
      linarith)
    refine r.trans (add_le_add (mul_le_mul_of_nonneg_right hfac (gsn V)) hD)
  · obtain ⟨U, hU⟩ : ∃ U : Set (ι → ℝ), U = {w | ∀ a, t a < ∑ i, c a i * (w i / Real.sqrt n)} := ⟨_, rfl⟩
    obtain ⟨V, hV⟩ : ∃ V : Set (ι → ℝ), V = {w | ∀ a, t a + 13 * B ^ 2 * P ^ 3 / Real.sqrt n ≤ ∑ i, c a i * (w i / Real.sqrt n)} := ⟨_, rfl⟩
    have mU : MeasurableSet U := by
      rw [hU, Set.ofPred_forall]; exact MeasurableSet.iInter fun a => measurableSet_lt measurable_const (mS a)
    have mV : MeasurableSet V := by
      rw [hV, Set.ofPred_forall]; exact MeasurableSet.iInter fun a => measurableSet_le measurable_const (mS a)
    have eV : {w : ι → ℝ | (fun w : ι → ℝ => ∀ a, t a + 13 * B ^ 2 * P ^ 3 / Real.sqrt n ≤ ∑ i, c a i * w i) ((Real.sqrt (n : ℝ))⁻¹ • w)} = V := by
      rw [hV]; ext w; simp only [Set.mem_ofPred_eq, hinv]
    rw [gg _ (by rw [eV]; exact mV), eV]
    have eU : cond cl kd q A v (fun k => ∀ a, t a < ∑ i, c a i * (((k i : ℝ) - mean cl kd q i) / Real.sqrt n)) =
        cond cl kd q A v (fun k => (fun i => (k i : ℝ) - mean cl kd q i) ∈ U) := by rw [hU]; rfl
    rw [eU, cond_eq h.good h.q_pos h.q_sum hcl]
    have r := (ratio hS hN hfree κ2 t1 t2 mU mV).2 (by
      intro w hw w' hw'
      rw [hV] at hw; rw [hU]
      intro a
      have := (abs_lt.1 (move w' w hw' a)).1
      have := hw a
      linarith)
    refine r.trans (add_le_add (mul_le_mul_of_nonneg_right hfac (pcn U)) hD)

end BallsCell
