module

public import Review.BallsGumbelProof.Uniform

@[expose] public section

/-! # One extra index costs nothing -/

noncomputable section
namespace BallsGumbel
open Finset Filter Topology MeasureTheory
open scoped Classical Nat

variable {sides : Finset Bool} {h k : ℕ} {f : ℕ → ℝ} {η : ℝ}

/-- The indices that overlap a tuple and do not belong to it. -/
def near (sides : Finset Bool) (h : ℕ) {n : ℕ} (L : Fin k → Idx sides h n) : Finset (Index n) :=
  {J ∈ indices sides n h | ∑ i, shared J (L i).1 ≠ 0 ∧ ∀ i, J ≠ (L i).1}

theorem extra_prob (h0 : 0 < h) (hs : sides.Nonempty) (hη : 0 < η) (hf : BallsNormal.Nonaffine h f) (x : ℝ) (k D : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ a : ℕ × ℕ in reg η, ∀ L ∈ apart sides h a.1 k, ∀ J ∈ near sides h L,
      prb (tab a) (fun X => (∀ i, level sides h x a.1 < root h f a X (L i).1) ∧ level sides h x a.1 < root h f a X J) ≤
        4 * small sides h x a.1 ^ ((k : ℝ) + 1 - (∑ i, shared J (L i).1 : ℕ) / h + 1 / (h : ℝ) ^ 2) + K / (a.1 : ℝ) ^ D := by
  obtain ⟨C, C0, H⟩ := BallsNormal.normal hη zero_le_one h (k + 1) 1 hf
  obtain ⟨K, H⟩ := H D
  obtain ⟨n₀, H⟩ := H 1 one_pos
  refine ⟨|K|, abs_nonneg _, ?_⟩
  have e : Tendsto (fun n : ℕ => level sides h x n * (C / Real.sqrt n)) atTop (𝓝 0) := by
    have t1 := scale_small (h := h) (sides := sides) h0 hs C
    have t2 : Tendsto (fun n : ℕ => x / scale (number sides h n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (scale_top (number_top h0 hs))
    have t3 : Tendsto (fun n : ℕ => C / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have := t1.add (t2.mul t3)
    rw [mul_zero, add_zero] at this
    exact this.congr fun n => by unfold level; ring
  have a1 := (reg_fst (η := η)).eventually (e.eventually_lt_const (Real.log_pos one_lt_two))
  have a2 := (reg_fst (η := η)).eventually ((level_top (h := h) (sides := sides) h0 hs x).eventually_ge_atTop 0)
  have a4 : ∀ᶠ a in reg η, 1 ≤ a.1 ∧ n₀ ≤ a.1 ∧ η * a.1 ≤ a.2 ∧ (a.2 : ℝ) ≤ (1 - η) * a.1 ∧ (tab a).Nonempty :=
    reg_iff.2 ⟨max 1 n₀, fun n d hn u v w => ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hn, u, v, w⟩⟩
  filter_upwards [a1, a2, a4] with a b1 b2 b4 L hL J hJ
  obtain ⟨n, d⟩ := a
  obtain ⟨n1, c1, c2, c3, c4⟩ := b4
  dsimp only at *
  have ap := (mem_filter.1 hL).2
  obtain ⟨j1, j2, j3⟩ := mem_filter.1 hJ
  have j1 := (mem_indices.1 j1).2
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have p0 : (0 : ℝ) < d / n := lt_of_lt_of_le hη (by rwa [le_div_iff₀ n0])
  have p1 : (d : ℝ) / n < 1 := lt_of_le_of_lt (by rwa [div_le_iff₀ n0] : (d : ℝ) / n ≤ 1 - η) (by linarith)
  obtain ⟨c, cb, cp, T⟩ := extra p0 p1 hf (fun i => (L i).1) (fun i => idx_card _) ap J j1
    (fun i => shared_lt j1 (idx_card _) h0 (j3 i)) (by
      by_contra q; push Not at q; exact j2 (sum_eq_zero fun i _ => q i))
  set u := level sides h x n
  set L' : Fin (k + 1) → Index n := Fin.cons J fun i => (L i).1 with hL'
  have card' : ∀ i, #(L' i).2 = h := Fin.cases (by simpa [hL'] using j1) fun i => by simpa [hL'] using idx_card (L i)
  obtain ⟨v, _⟩ := H n d c1 c2 c3 c4 L' card' (fun _ => c) (fun _ i => abs_le.2 ⟨by linarith [(cb i).1], (cb i).2⟩)
    (fun _ => u * ∑ i, c i)
  have T := T u (C / Real.sqrt n) b2
  simp only [Fin.forall_fin_one] at v
  have sub : prb (tab (n, d)) (fun X => (∀ i, u < root h f (n, d) X (L i).1) ∧ u < root h f (n, d) X J) ≤
      BallsNormal.prob n d (fun X => u * ∑ i, c i < ∑ i, c i * (BallsNormal.score h (d / n) f X (L' i) / Real.sqrt n)) := by
    refine prb_mono fun X _ hX => ?_
    have all : ∀ i, u < root h f (n, d) X (L' i) :=
      Fin.cases (by simpa [hL'] using hX.2) fun i => by simpa [hL'] using hX.1 i
    rw [mul_sum]
    obtain ⟨i, hi⟩ : ∃ i, 0 < c i := by
      by_contra q; push Not at q; exact absurd (sum_nonpos fun i _ => q i) (not_le.2 cp)
    refine sum_lt_sum (fun i _ => ?_) ⟨i, mem_univ _, ?_⟩
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (all i).le (cb i).1
    · rw [mul_comm]; exact mul_lt_mul_of_pos_left (all i) hi
  refine sub.trans (v.trans (add_le_add ?_ (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))))
  have e2 : Real.exp (u * (C / Real.sqrt n)) ≤ 2 := by
    refine (Real.exp_le_exp.2 b1.le).trans (le_of_eq (Real.exp_log two_pos))
  have s0 : 0 ≤ Real.exp (-(u ^ 2 / 2)) ^ ((k : ℝ) + 1 - (∑ i, shared J (L i).1 : ℕ) / h + 1 / (h : ℝ) ^ 2) :=
    Real.rpow_nonneg (Real.exp_pos _).le _
  have := mul_le_mul_of_nonneg_right e2 s0
  unfold small
  linarith

/-- The expected number of high apart tuples with one more high index that overlaps them. -/
def crowd (sides : Finset Bool) (h : ℕ) (f : ℕ → ℝ) (x : ℝ) (k : ℕ) (a : ℕ × ℕ) : ℝ :=
  ∑ L ∈ apart sides h a.1 k, ∑ J ∈ near sides h L,
    prb (tab a) fun X => (∀ i, level sides h x a.1 < root h f a X (L i).1) ∧ level sides h x a.1 < root h f a X J

theorem crowd_small (h0 : 0 < h) (hs : sides.Nonempty) (hη : 0 < η) (hf : BallsNormal.Nonaffine h f) (x : ℝ) (k : ℕ) :
    Tendsto (crowd sides h f x k) (reg η) (𝓝 0) := by
  obtain ⟨K, K0, H⟩ := extra_prob h0 hs hη hf x k (h * k + h + 1)
  set F : ℕ → ℕ → ℝ := fun n j => 4 * small sides h x n ^ ((k : ℝ) + 1 - (j : ℕ) / h + 1 / (h : ℝ) ^ 2) + K / (n : ℝ) ^ (h * k + h + 1) with hF
  have F0 : ∀ n j, 0 ≤ F n j := fun n j => add_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Real.exp_pos _).le _)) (by positivity)
  have t : Tendsto (fun n : ℕ => (number sides h n : ℝ) ^ k * ∑ j ∈ Icc 1 h, 2 * (2 ^ (k * h) * (n : ℝ) ^ (h - j)) * F n j) atTop (𝓝 0) := by
    simp only [mul_sum]
    have : (0 : ℝ) = ∑ j ∈ Icc 1 h, 0 := by simp
    rw [this]
    refine tendsto_finsetSum _ fun j hj => ?_
    have hj := (mem_Icc.1 hj).2
    have a := (extra_small (h := h) (sides := sides) h0 hs x k hj).const_mul (8 * 2 ^ (k * h))
    have b : Tendsto (fun n : ℕ => 2 * 2 ^ (k * h) * ((number sides h n : ℝ) ^ k * (n : ℝ) ^ (h - j) * (K / (n : ℝ) ^ (h * k + h + 1)))) atTop (𝓝 0) := by
      have c := (error_small (sides := sides) (h := h) K k h).const_mul (2 * 2 ^ (k * h))
      rw [mul_zero] at c
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds c (Eventually.of_forall fun n => by positivity) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (n : ℝ) ^ (h - j) ≤ (n : ℝ) ^ h := pow_le_pow_right₀ (by exact_mod_cast hn) (Nat.sub_le _ _)
      gcongr
    have := a.add b
    rw [mul_zero, add_zero] at this
    exact this.congr fun n => by simp only [hF]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (t.comp (reg_fst (η := η))) ?_ ?_
  · exact Eventually.of_forall fun a => sum_nonneg fun _ _ => sum_nonneg fun _ _ => prb_nonneg _ _
  · filter_upwards [H] with a H
    have S0 : 0 ≤ ∑ j ∈ Icc 1 h, 2 * (2 ^ (k * h) * (a.1 : ℝ) ^ (h - j)) * F a.1 j :=
      sum_nonneg fun j _ => mul_nonneg (by positivity) (F0 _ _)
    calc _ ≤ ∑ L ∈ apart sides h a.1 k, ∑ j ∈ Icc 1 h, 2 * (2 ^ (k * h) * (a.1 : ℝ) ^ (h - j)) * F a.1 j := by
          refine sum_le_sum fun L hL => (sum_le_sum fun J hJ => H L hL J hJ).trans ?_
          refine le_trans ?_ (overlap_sum (sides := sides) (fun i => (L i).1) (fun i => idx_card _) (mem_filter.1 hL).2 (F a.1) (F0 a.1))
          refine sum_le_sum_of_subset_of_nonneg (fun J hJ => ?_) fun J _ _ => F0 _ _
          obtain ⟨j1, j2, _⟩ := mem_filter.1 hJ
          exact mem_filter.2 ⟨j1, j2⟩
      _ = #(apart sides h a.1 k) * ∑ j ∈ Icc 1 h, 2 * (2 ^ (k * h) * (a.1 : ℝ) ^ (h - j)) * F a.1 j := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast apart_le) S0

end BallsGumbel
