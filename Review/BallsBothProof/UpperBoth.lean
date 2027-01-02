module

public import Review.BallsBothProof.Upper

@[expose] public section

/-! The upper bound for both orientations: the mean of the column weight, and the row tests under it. -/

noncomputable section
namespace BallsRows
open Finset Filter Topology
open scoped Classical

variable {n d h : ℕ}

lemma penalty_nonneg {Λ w R a : ℝ} (hΛ : 0 ≤ Λ) (hw : 0 ≤ w) (S : Finset (Fin n) → ℝ) : 0 ≤ penalty h Λ w R a S := by
  have h1 := penalty_ge (h := h) (Λ := Λ) (R := R) (a := a) hw (S := S) (P := ∅) (mem_filter.2 ⟨mem_univ _, by simp, by simp⟩)
  rw [sum_empty, mul_zero, min_eq_right (by linarith)] at h1; exact h1

lemma penalty_zero {Λ w R a : ℝ} (hΛ : 0 ≤ Λ) (hR : 0 < R) {S : Finset (Fin n) → ℝ} (hS : ∀ I, #I = h → S I ≤ a) : penalty h Λ w R a S = 0 := by
  unfold penalty
  have : (families n h).sup' families_nonempty (fun P => ∑ I ∈ P, excess R a (S I)) = 0 := by
    rw [sup'_congr families_nonempty rfl (g := fun _ => (0 : ℝ))]
    · exact sup'_const _ _
    · intro P hP
      refine sum_eq_zero fun I hI => ?_
      have : (S I - a) / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hS I ((mem_filter.1 hP).2.1 I hI)]) hR.le
      unfold excess clip
      rw [max_eq_left this]; simp
  rw [this, mul_zero, min_eq_right (by linarith)]

/-- Below the cap few lines meet all sets with a score above a + R. -/
lemma cover {Λ w R a : ℝ} (hh : 1 ≤ h) (hw : 0 < w) (hR : 0 < R) {S : Finset (Fin n) → ℝ} (lt : penalty h Λ w R a S < 10 * Λ) :
    ∃ U : Finset (Fin n), (#U : ℝ) ≤ h * (10 * Λ / w) ∧ ∀ I, #I = h → Disjoint I U → S I ≤ a + R := by
  obtain ⟨P, hP, max⟩ := exists_max_image ((families n h).filter fun P => ∀ I ∈ P, a + R < S I) card ⟨∅, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, by simp, by simp⟩, by simp⟩⟩
  obtain ⟨hP1, hP2⟩ := mem_filter.1 hP
  obtain ⟨-, hP3, hP4⟩ := mem_filter.1 hP1
  refine ⟨P.biUnion id, ?_, fun I hI dis => ?_⟩
  · have h1 := penalty_ge (Λ := Λ) (R := R) (a := a) hw.le (S := S) hP1
    have h2 : ∑ I ∈ P, excess R a (S I) = #P := by
      rw [sum_congr rfl fun I hI => (show excess R a (S I) = 1 from ?_)]
      · simp
      · have : 1 ≤ (S I - a) / R := by rw [le_div_iff₀ hR]; linarith [hP2 I hI]
        unfold excess clip
        rw [max_eq_right (by linarith), min_eq_left this]; norm_num
    rw [h2] at h1
    have h3 : w * #P < 10 * Λ := by
      by_contra q; push Not at q
      rw [min_eq_left q] at h1; linarith
    have h4 : (#P : ℝ) ≤ 10 * Λ / w := by rw [le_div_iff₀' hw]; exact h3.le
    calc (#(P.biUnion id) : ℝ) ≤ ((∑ I ∈ P, #I : ℕ) : ℝ) := by exact_mod_cast card_biUnion_le
      _ = h * #P := by rw [sum_congr rfl hP3]; simp [mul_comm]
      _ ≤ _ := by gcongr
  · by_contra q; push Not at q
    have nI : I ∉ P := fun hI' => by
      have : I ⊆ P.biUnion id := fun i hi => mem_biUnion.2 ⟨I, hI', hi⟩
      have := disjoint_self_iff_empty I |>.1 (dis.mono_right this)
      rw [this] at hI; simp at hI; omega
    have dI : ∀ J ∈ P, Disjoint I J := fun J hJ => dis.mono_right fun i hi => mem_biUnion.2 ⟨J, hJ, hi⟩
    have := max (insert I P) (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, ?_⟩)
    · rw [card_insert_of_notMem nI] at this; omega
    · intro J hJ; rcases mem_insert.1 hJ with rfl | hJ
      · exact hI
      · exact hP3 J hJ
    · intro J hJ J' hJ' ne
      rcases mem_insert.1 hJ with q1 | q1 <;> rcases mem_insert.1 hJ' with q2 | q2
      · exact absurd (q1.trans q2.symm) ne
      · rw [q1]; exact dI _ q2
      · rw [q2]; exact (dI _ q1).symm
      · exact hP4 J q1 J' q2 ne
    · intro J hJ; rcases mem_insert.1 hJ with rfl | hJ
      · exact q
      · exact hP2 J hJ

/-- The threshold may be raised by C + R. -/
lemma raise {h : ℕ} (hh : 1 ≤ h) (C : ℝ) (hC : 0 ≤ C) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∃ s : ℝ, 0 ≤ s ∧ s ≤ δ ∧
    ∀ x, √n * level h n x + C + ramp n = √n * level h n (x + s) := by
  filter_upwards [BallsTilt.ev_log (2 * h * (C + 1) / δ) 1 (s := 1 / 8) (by norm_num), level_facts hh 0 1, eventually_ge_atTop 1] with n h1 h2 n1
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have h1' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  obtain ⟨l1, v1, -⟩ := h2
  have v2 := Real.sq_sqrt (show 0 ≤ (2 * h - 1) * Real.log n by nlinarith)
  obtain ⟨v, hv⟩ : ∃ v, v = √((2 * h - 1) * Real.log n) := ⟨_, rfl⟩
  rw [← hv] at v1 v2
  have s0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 n0
  have r0 : 0 < ramp n := by unfold ramp; positivity
  refine ⟨v * (C + ramp n) / √n, by positivity, ?_, fun x => ?_⟩
  · have r1 : 1 ≤ ramp n := Real.one_le_rpow (by exact_mod_cast n1) (by norm_num)
    have v3 : v ≤ 2 * h * Real.log n := by nlinarith
    have e : ramp n * (n : ℝ) ^ (1 / 8 : ℝ) = √n := by
      unfold ramp; rw [← Real.rpow_add n0, Real.sqrt_eq_rpow]; norm_num
    rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hδ] at h1
    rw [div_le_iff₀ s0]
    calc v * (C + ramp n) ≤ (2 * h * Real.log n) * ((C + 1) * ramp n) := by gcongr; nlinarith
      _ = (2 * h * (C + 1) * Real.log n) * ramp n := by ring
      _ ≤ ((n : ℝ) ^ (1 / 8 : ℝ) * δ) * ramp n := by gcongr
      _ = _ := by rw [← e]; ring
  · unfold level; rw [← hv]
    field_simp; ring

/-- The mean of the column weight. -/
theorem weight_mean (B : OneBound) {η : ℝ} (hη : 0 < η) {f : ℕ → ℝ} (hf : BallsNormal.Nonaffine h f) (x₁ C : ℝ) (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, η * n ≤ d → d ≤ (1 - η) * n → ∀ x, |x| ≤ x₁ →
      ∑ X ∈ tables n d, Real.exp (-penalty h (rate h n x) (weight n) (ramp n) (√n * level h n x + C) (colScore h (d / n) f X)) ≤
        Real.exp (-((1 - 4 * ε) * rate h n x)) * #(tables n d) := by
  have hh : 1 ≤ h := by have := BallsNormal.nonaffine_two hf; omega
  have h1' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  obtain ⟨δ, d0, H⟩ := one_sided B hη hf (x₁ + 1) hε
  obtain ⟨δ', d0', N⟩ := rate_near hh (x₁ + 1) hε
  have L := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [H, N, raise hh C hC (δ := min δ' 1) (by positivity), small_tail hh x₁ hε (Real.log 2), rate_le hh x₁, L.eventually_ge_atTop (40 * h / ε),
    L.eventually_ge_atTop (10 * h * Real.exp x₁ / δ), L.eventually_ge_atTop 1, eventually_ge_atTop 2] with n H N hr ht hle l1 l2 l3 n2 d d1 d2 x hx
  simp only [Function.comp] at l1 l2 l3
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨s, s0, s1, hs⟩ := hr
  have x' : |x + s| ≤ x₁ + 1 := by
    obtain ⟨a, b⟩ := abs_le.1 hx
    rw [abs_le]; constructor <;> linarith [min_le_right δ' 1]
  have w0 : 0 < weight n := by unfold weight; positivity
  have R0 : 0 < ramp n := by unfold ramp; positivity
  have Λ0 := rate_nonneg h n x
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = rate h n x := ⟨_, rfl⟩
  have near := N x (x + s) (hx.trans (by linarith)) (by linarith [min_le_left δ' 1]) x'
  have t1 := (ht x hx).1
  have t2 := hle x (abs_le.1 hx).1
  rw [← hΛ] at Λ0 near t1 t2 ⊢
  -- the exceptional sets
  obtain ⟨m, hm⟩ : ∃ m, m = ⌊h * (10 * Λ / weight n)⌋₊ := ⟨_, rfl⟩
  have m1 : (m : ℝ) ≤ h * (10 * Λ / weight n) := by rw [hm]; exact Nat.floor_le (by positivity)
  have mb : h * (10 * Λ / weight n) ≤ δ * √(n / Real.log n) := by
    rw [div_le_iff₀ d0] at l2
    have sl : √(Real.log n) ≤ Real.log n := Real.sqrt_le_self_iff.2 (Or.inr l3)
    have sl0 : 0 < √(Real.log n) := Real.sqrt_pos.2 (by linarith)
    rw [Real.sqrt_div n0.le, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ w0 sl0]
    unfold weight
    calc h * (10 * Λ) * √(Real.log n) ≤ h * (10 * (Real.exp x₁ * √n)) * Real.log n := by gcongr
      _ = (10 * h * Real.exp x₁) * (√n * Real.log n) := by ring
      _ ≤ (Real.log n * δ) * (√n * Real.log n) := by gcongr
      _ = _ := by ring
  let E : Finset (Fin n) → Table n → Prop := fun U X => ∀ I : Finset (Fin n), #I = h → Disjoint I U → BallsGroup.W h (d / n) f (flip X) I ≤ √n * level h n (x + s)
  have uni : BallsNormal.prob n d (fun X => ∃ U, #U ≤ m ∧ E U X) ≤ #{U : Finset (Fin n) | #U ≤ m} * Real.exp (-((1 - ε) * rate h n (x + s))) := by
    refine BallsGroup.prob_union _ E (fun U hU => ?_) fun X hX => ?_
    · refine (prob_flip fun X => ∀ I : Finset (Fin n), #I = h → Disjoint I U → BallsGroup.W h (d / n) f X I ≤ √n * level h n (x + s)).trans_le ?_
      refine H d d1 d2 U ?_ (x + s) x'
      have : (#U : ℝ) ≤ m := by exact_mod_cast (mem_filter.1 hU).2
      exact this.trans (m1.trans mb)
    · obtain ⟨U, h1, h2⟩ := hX
      exact ⟨U, mem_filter.2 ⟨mem_univ _, h1⟩, h2⟩
  have few : (#{U : Finset (Fin n) | #U ≤ m} : ℝ) ≤ Real.exp (ε * Λ) := by
    have a1 : #{U : Finset (Fin n) | #U ≤ m} ≤ (n + 1) ^ (2 * m) := by
      calc _ ≤ (m + 1) * (n + 1) ^ m := BallsGroup.few_sets (G := Fin n) m (by simp)
        _ ≤ (n + 1) ^ m * (n + 1) ^ m := by
          gcongr
          calc m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
            _ ≤ _ := Nat.pow_le_pow_left (by omega) m
        _ = _ := by rw [← pow_add]; congr 1; ring
    have a2 : Real.log (n + 1) ≤ 2 * Real.log n := by
      rw [← Real.log_rpow n0]
      refine Real.log_le_log (by linarith) ?_
      norm_cast; nlinarith
    rw [div_le_iff₀ hε] at l1
    have a3 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
    calc (#{U : Finset (Fin n) | #U ≤ m} : ℝ) ≤ ((n : ℝ) + 1) ^ (2 * m) := by exact_mod_cast a1
      _ = Real.exp ((2 * m) * Real.log (n + 1)) := by
        rw [← Real.exp_log (show (0 : ℝ) < n + 1 by linarith), ← Real.exp_natCast_mul, Real.log_exp]; push_cast; ring_nf
      _ ≤ Real.exp (ε * Λ) := by
        rw [Real.exp_le_exp]
        calc (2 * m) * Real.log (n + 1) ≤ (2 * (h * (10 * Λ / weight n))) * (2 * Real.log n) := by gcongr
          _ = 40 * h * Λ / Real.log n := by unfold weight; field_simp; ring
          _ ≤ (Real.log n * ε) * Λ / Real.log n := by gcongr
          _ = _ := by field_simp
  -- the weight of one table
  have one : ∀ X, Real.exp (-penalty h Λ (weight n) (ramp n) (√n * level h n x + C) (colScore h (d / n) f X)) ≤
      Real.exp (-(10 * Λ)) + if ∃ U, #U ≤ m ∧ E U X then 1 else 0 := by
    intro X
    have cap : penalty h Λ (weight n) (ramp n) (√n * level h n x + C) (colScore h (d / n) f X) ≤ 10 * Λ := min_le_left _ _
    rcases cap.eq_or_lt with e | lt
    · rw [e]; split_ifs <;> linarith
    · obtain ⟨U, u1, u2⟩ := cover hh w0 R0 lt
      rw [ite_eq_left ⟨U, by rw [hm]; exact Nat.le_floor u1, fun I hI dis => by rw [← hs]; exact u2 I hI dis⟩]
      have : Real.exp (-penalty h Λ (weight n) (ramp n) (√n * level h n x + C) (colScore h (d / n) f X)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; linarith [penalty_nonneg (h := h) (R := ramp n) (a := √n * level h n x + C) Λ0 w0.le (colScore h (d / n) f X)]
      linarith [Real.exp_pos (-(10 * Λ))]
  by_cases ne : (tables n d).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at ne; simp [ne]
  have tp : (0 : ℝ) < #(tables n d) := by exact_mod_cast card_pos.2 ne
  refine (sum_le_sum fun X _ => one X).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ind]
  have e1 : BallsNormal.prob n d (fun X => ∃ U, #U ≤ m ∧ E U X) = cnt (tables n d) (fun X => ∃ U, #U ≤ m ∧ E U X) / #(tables n d) := rfl
  rw [e1, div_le_iff₀ tp] at uni
  have u2 : (#{U : Finset (Fin n) | #U ≤ m} : ℝ) * Real.exp (-((1 - ε) * rate h n (x + s))) ≤ Real.exp (-((1 - 3 * ε) * Λ)) := by
    calc _ ≤ Real.exp (ε * Λ) * Real.exp (-((1 - ε) * ((1 - ε) * Λ))) := by
          gcongr
      _ = Real.exp (ε * Λ + -((1 - ε) * ((1 - ε) * Λ))) := (Real.exp_add _ _).symm
      _ ≤ _ := by rw [Real.exp_le_exp]; nlinarith [mul_nonneg (mul_nonneg hε.le hε.le) Λ0]
  have u3 : Real.exp (-(10 * Λ)) ≤ Real.exp (-((1 - 3 * ε) * Λ)) := by
    rw [Real.exp_le_exp]; nlinarith [mul_nonneg hε.le Λ0]
  have u4 : 2 * Real.exp (-((1 - 3 * ε) * Λ)) ≤ Real.exp (-((1 - 4 * ε) * Λ)) := by
    nth_rewrite 1 [← Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
    rw [← Real.exp_add, Real.exp_le_exp]; linarith
  nlinarith

/-- The upper bound for both orientations. -/
theorem upper_both (B : OneBound) {η : ℝ} (hη : 0 < η) {f : ℕ → ℝ} (hf : BallsNormal.Nonaffine h f) (x₁ C : ℝ) (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, η * n ≤ d → d ≤ (1 - η) * n → ∀ x, |x| ≤ x₁ → ∀ J : Finset (Fin n), #J ≤ h →
      BallsNormal.prob n d (fun X => (∀ I : Finset (Fin n), #I = h → Disjoint I J → BallsGroup.W h (d / n) f X I ≤ √n * level h n x) ∧
        ∀ I : Finset (Fin n), #I = h → BallsGroup.W h (d / n) f (flip X) I ≤ √n * level h n x + C) ≤ Real.exp (-((2 - ε) * rate h n x)) := by
  have hh : 1 ≤ h := by have := BallsNormal.nonaffine_two hf; omega
  obtain ⟨θ, t0, t1, t2⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 8 * θ ≤ ε := ⟨min 1 (ε / 8), by positivity, min_le_left _ _, by linarith [min_le_right (1 : ℝ) (ε / 8)]⟩
  obtain ⟨δ, d0, D, n₀, H⟩ := B hη hf x₁ t0
  obtain ⟨n₁, F⟩ := BallsGroup.frequency hη h (ε := 1 / 8) (by norm_num)
  obtain ⟨δ', d0', T⟩ := disjoint_tilt hη hf x₁ (2 * h) D d0
  have big : ∀ᶠ n : ℕ in atTop, (h : ℝ) ≤ δ * √(n / Real.log n) := by
    filter_upwards [BallsTilt.ev_log ((h / δ) ^ 2) 1 (s := 1) one_pos, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 : ℝ)] with n h1 h2
    simp only [Function.comp] at h2
    rw [pow_one, Real.rpow_one] at h1
    rw [← div_le_iff₀' d0]
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ (by linarith)]; exact h1
  filter_upwards [T, weight_mean B hη hf x₁ C hC t0 t1, eventually_ge_atTop n₀, eventually_ge_atTop n₁, small_tail hh x₁ t0 (Real.log 2), small_tail hh x₁ t0 2, width_pos, x_range x₁,
    big, eventually_ge_atTop 1, eventually_ge_atTop (2 * h), BallsGroup.width_facts, BallsTilt.ev_log 8 2 (s := 1) (by norm_num)] with
    n T wm hn0 hn1 ht ht' hw hxr hb n1 n2 hwf hl d d1 d2 x hx J hJ
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have Λ0 := rate_nonneg h n x
  let a : ℝ := √n * level h n x + C
  let Qf : Table n → ℝ := fun X => Real.exp (-penalty h (rate h n x) (weight n) (ramp n) a (colScore h (d / n) f X))
  have w0 : 0 ≤ weight n := sq_nonneg _
  have R0 : 0 < ramp n := by unfold ramp; positivity
  have Q0 : ∀ X, 0 < Qf X := fun X => Real.exp_pos _
  let Rw : Table n → Prop := fun X => ∀ I : Finset (Fin n), #I = h → Disjoint I J → BallsGroup.W h (d / n) f X I ≤ √n * level h n x
  let Cl : Table n → Prop := fun X => ∀ I : Finset (Fin n), #I = h → BallsGroup.W h (d / n) f (flip X) I ≤ a
  by_cases ne : (tables n d).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at ne
    unfold BallsNormal.prob
    rw [show BallsStrip.tables n d = ∅ from ne]; simp; exact (Real.exp_pos _).le
  have Jn : BallsGroup.width n * BallsGroup.width n + #J ≤ n := by
    have w := hwf.2.2
    rw [Real.rpow_one] at hl
    have a1 : (#J : ℝ) ≤ n / 2 := by
      rw [le_div_iff₀ two_pos]; exact_mod_cast (by omega : #J * 2 ≤ n)
    have w0 : (0 : ℝ) ≤ BallsGroup.width n := Nat.cast_nonneg _
    have : (BallsGroup.width n : ℝ) * BallsGroup.width n + #J ≤ n := by nlinarith
    exact_mod_cast this
  obtain ⟨q, ρ, hρ, hJρ⟩ := groups_exist hw.1 J Jn
  have grouped : BallsGroup.Grouped (BallsGroup.width n) ρ := hρ
  have cJ : (#{i | ρ i = none} : ℝ) ≤ δ * √(n / Real.log n) := by
    have : ({i | ρ i = none} : Finset (Fin n)) = J := by ext i; simp [hJρ]
    rw [this]; exact le_trans (by exact_mod_cast hJ) hb
  have hρ' : ∀ g, 1 ≤ size ρ g ∧ size ρ g ≤ BallsTilt.size n + 1 := fun g => by
    have e : BallsTilt.size n = BallsGroup.width n := rfl
    have := hw.1
    rw [e]; rcases hρ g with h | h <;> omega
  have av := average_le (d := d) ρ (F := fun X => if Rw X ∧ Cl X then (1 : ℝ) else 0) (H := Qf) (c := Real.exp (-((1 - θ) * rate h n x)))
    (fun X => by split_ifs <;> norm_num) (fun X => (Q0 X).le) (Real.exp_pos _).le (BallsGroup.Frequent h (d / n) ρ) (fun X₀ h₀ g => by
      have Z : 0 < ∑ Y ∈ env ρ d X₀, Qf Y := sum_pos (fun Y _ => Q0 Y) ⟨X₀, env_self h₀⟩
      have ad := T d d1 d2 (Fin q) ρ hρ' X₀ h₀ x a (abs_le.1 hx).1 (fun _ => 1) (fun _ _ => one_pos) (fun _ _ _ _ _ _ _ => by linarith)
      simp only [mul_one] at ad
      have := H n d hn0 d1 d2 (Fin q) ρ grouped cJ X₀ h₀ g x (hxr x hx) (abs_le.1 hx).2 _ ad
      rw [← sum_div, div_le_iff₀ Z] at this
      refine le_trans ?_ this
      rw [← sum_filter]
      have sub : (env ρ d X₀).filter (fun X => Rw X ∧ Cl X) ⊆ (env ρ d X₀).filter (fun X => ∀ I ∈ BallsGroup.places ρ h, BallsGroup.W h (d / n) f X I ≤ √n * level h n x) := by
        intro X hX
        obtain ⟨h1, h2, -⟩ := mem_f.1 hX
        refine mem_f.2 ⟨h1, fun I hI => h2 I (mem_filter.1 hI).2.1 ?_⟩
        rw [disjoint_left]; intro i hi hiJ
        exact (mem_filter.1 hI).2.2 i hi ((hJρ i).2 hiJ)
      refine le_trans (sum_le_sum fun X hX => ?_) (sum_le_sum_of_subset_of_nonneg sub fun X _ _ => (Q0 X).le)
      have : Qf X = 1 := by
        have z := penalty_zero (h := h) (Λ := rate h n x) (w := weight n) (R := ramp n) (a := a) Λ0 R0 (S := colScore h (d / n) f X) fun I hI => (mem_f.1 hX).2.2 I hI
        simp only [Qf]; rw [z]; simp
      exact this.ge)
  have fr := F n d hn1 d1 d2 (Fin q) ρ grouped
  have wm := wm d d1 d2 x hx
  have tp : (0 : ℝ) < #(tables n d) := by exact_mod_cast card_pos.2 ne
  rw [sum_ind] at av
  have e2 : BallsNormal.prob n d (fun X => ¬ BallsGroup.Frequent h (d / n) ρ X) = cnt (tables n d) (fun X => ¬ BallsGroup.Frequent h (d / n) ρ X) / #(tables n d) := rfl
  rw [e2, div_le_iff₀ tp] at fr
  have c0 := (Real.exp_pos (-((1 - θ) * rate h n x))).le
  have m1 : BallsNormal.prob n d (fun X => Rw X ∧ Cl X) ≤ Real.exp (-((1 - θ) * rate h n x)) * Real.exp (-((1 - 4 * θ) * rate h n x)) + Real.exp (-(n : ℝ) ^ (3 / 4 - 1 / 8 : ℝ)) := by
    have e1 : BallsNormal.prob n d (fun X => Rw X ∧ Cl X) = cnt (tables n d) (fun X => Rw X ∧ Cl X) / #(tables n d) := rfl
    rw [e1, div_le_iff₀ tp, add_mul]
    refine av.trans ?_
    have := mul_le_mul_of_nonneg_left wm c0
    linarith
  refine m1.trans ?_
  rw [← Real.exp_add]
  have s1 := (ht x hx).1
  have s2 := (ht' x hx).2
  have b1 : Real.exp (-((1 - θ) * rate h n x) + -((1 - 4 * θ) * rate h n x)) ≤ Real.exp (-((2 - ε) * rate h n x)) / 2 := by
    rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_sub, Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    nlinarith [mul_nonneg t0.le Λ0, mul_le_mul_of_nonneg_right t2 Λ0]
  have b2 : Real.exp (-(n : ℝ) ^ (3 / 4 - 1 / 8 : ℝ)) ≤ Real.exp (-((2 - ε) * rate h n x)) / 2 := by
    rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_sub, Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    nlinarith [mul_nonneg t0.le Λ0, mul_le_mul_of_nonneg_right t2 Λ0]
  linarith

end BallsRows
