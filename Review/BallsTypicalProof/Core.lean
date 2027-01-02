module

public import Review.BallsTypicalProof.Winner

@[expose] public section

/-! # The typical ball -/

noncomputable section
namespace BallsTypical
open Finset Filter Topology BallsGumbel
open scoped Classical

variable {η : ℝ} {r : ℕ}

def bal (r : ℕ) (a : ℕ × ℕ) (X : BallsStrip.Table a.1) : ℝ := #(BallsShape.ball r a.2 X)

def logN (h : ℕ) (a : ℕ × ℕ) : ℝ := Real.log (8 * number univ h a.1)

/-- The centering of the score: n mu + tau sqrt(n) b. -/
def mid (h : ℕ) (a : ℕ × ℕ) : ℝ := a.1 * BallsNormal.bern h (a.2 / a.1) (flog h) + BallsNormal.tau h (a.2 / a.1) (flog h) * Real.sqrt a.1 * scale (number univ h a.1)

/-- The event on which one index wins in score and size, and carries the ball. -/
def Core (r : ℕ) (ε : ℝ) (a : ℕ × ℕ) (X : BallsStrip.Table a.1) : Prop :=
  ∃ K : Idx univ (r + 1) a.1, (∀ I : Idx univ (r + 1) a.1, I ≠ K → scoreOf (r + 1) X I.1 < scoreOf (r + 1) X K.1 ∧ (fiber a.2 X I.1 : ℝ) < fiber a.2 X K.1) ∧
    |bal r a X / (factorC (r + 1) a * Real.exp (scoreOf (r + 1) X K.1)) - 1| ≤ ε ∧ 0 < bal r a X - fiber a.2 X K.1 ∧ 0 < (fiber a.2 X K.1 : ℝ) ∧
      |Real.log (fiber a.2 X K.1 / (bal r a X - fiber a.2 X K.1)) - an (r + 1) a * (tops univ (r + 1) (flog (r + 1)) 0 a X - tops univ (r + 1) (flog (r + 1)) 1 a X)| ≤ logN (r + 1) a ∧
        scoreOf (r + 1) X K.1 = mid (r + 1) a + an (r + 1) a * tops univ (r + 1) (flog (r + 1)) 0 a X

lemma sum_fibers {n : ℕ} (d : ℕ) (X : BallsStrip.Table n) : ∑ I : Idx univ (r + 1) n, (fiber d X I.1 : ℝ) =
    ∑ I ∈ powersetCard (r + 1) (univ : Finset (Fin n)), ((#(BallsFill.rowFiber d I X) : ℝ) + #(BallsFill.colFiber d I X)) := by
  rw [sum_coe_sort (indices univ n (r + 1)) fun I => (fiber d X I : ℝ)]
  unfold indices
  rw [sum_product, Fintype.sum_bool, ← sum_add_distrib]
  rfl

theorem core (hη : 0 < η) (hr : 1 ≤ r) {ε : ℝ} (e0 : 0 < ε) (e1 : ε ≤ 1 / 4) :
    Tendsto (fun a : ℕ × ℕ => prb (tab a) fun X => ¬ Core r (2 * ε) a X) (reg η) (𝓝 0) := by
  have h2 : 2 ≤ r + 1 := by omega
  have h0 : 0 < r + 1 := by omega
  have hs : (univ : Finset Bool).Nonempty := univ_nonempty
  obtain ⟨k, γ, c, C, N, γ0, c0, sh⟩ := BallsShape.shape r hr η hη
  have hf := nonaffine_log h2
  obtain ⟨sl, pos⟩ := small_log (h := r + 1) hη h2
  have t := ((patterns hη k γ0).add (two_sided hη hf (show 0 < c / 4 by positivity))).add ((fibers (h := r + 1) hη h2 e0).add (gap_whp hη h2 sl))
  rw [add_zero, add_zero] at t
  refine squeeze_zero' (Eventually.of_forall fun _ => prb_nonneg _ _) ?_ t
  have bigN : Tendsto (fun n : ℕ => 1 / (number univ (r + 1) n : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (number_top h0 hs)
  filter_upwards [facts hη, pos, err_small (h := r + 1) h2 hη (show 0 < c / 2 by positivity) e0, reg_fst.eventually (eventually_ge_atTop N), card_two (sides := univ) h0 hs,
    reg_fst.eventually (bigN.eventually_lt_const e0), reg_fst.eventually ((scale_top (number_top (h := r + 1) (sides := univ) h0 hs)).eventually_gt_atTop 0)] with a fa ap er hN c2 bN b0
  obtain ⟨n0, d0, dn, p0, p1, q0, q1, ne⟩ := fa
  have n0r : (0 : ℝ) < a.1 := by exact_mod_cast n0
  refine (prb_le_add (Q := fun X => ¬ (BallsShape.Pat k γ (a.2 / a.1) X ∧ BallsShape.Pat k γ (a.2 / a.1) (BallsFill.transpose X)) ∨
      ∃ I : Index a.1, #I.2 = r + 1 ∧ c / 4 * a.1 < |total (fun t => Real.log ((r + 1).choose t)) X I - a.1 * BallsNormal.bern (r + 1) (a.2 / a.1) (fun t => Real.log ((r + 1).choose t))|)
    (R := fun X => (∃ I : Index a.1, #I.2 = r + 1 ∧ ε < |fiber a.2 X I / (factorC (r + 1) a * Real.exp (scoreOf (r + 1) X I)) - 1|) ∨
      ¬ 2 * Real.log (8 * number univ (r + 1) a.1) / an (r + 1) a < tops univ (r + 1) (flog (r + 1)) 0 a X - tops univ (r + 1) (flog (r + 1)) 1 a X)
    fun X hX => ?_).trans (add_le_add (prb_le_add fun _ _ q => q) (prb_le_add fun _ _ q => q))
  intro hc
  by_contra q
  push Not at q
  obtain ⟨⟨⟨P1, P2⟩, Q⟩, F, G⟩ := q
  refine hc ?_
  have reg := (mem_filter.1 hX).2
  have ball := (sh a.1 hN a.2 X p0 p1 reg P1 P2).1
  rw [← sum_fibers] at ball
  set μ := BallsNormal.bern (r + 1) (a.2 / a.1) (fun t => Real.log ((r + 1).choose t)) with hμ
  have mm : BallsFill.mean (r + 1) (a.2 / a.1) = μ := rfl
  rw [mm] at ball
  -- the scores as affine functions of the rescaled scores
  have aff : ∀ I : Idx univ (r + 1) a.1, scoreOf (r + 1) X I.1 = mid (r + 1) a + an (r + 1) a * value univ (r + 1) (flog (r + 1)) a I X := fun I => by
    have L := BallsNormal.linear n0 d0 dn hf reg I.1 (idx_card I)
    have e : scoreOf (r + 1) X I.1 = ∑ j, Real.log ((r + 1).choose (BallsNormal.ones X I.1 j)) := rfl
    rw [e, L]
    unfold mid an value root flog
    have : 0 < Real.sqrt a.1 := Real.sqrt_pos.2 n0r
    field_simp; ring
  obtain ⟨K, k1, k2, ⟨J, j1, j2⟩, k3⟩ := top_split (Z := fun I => value univ (r + 1) (flog (r + 1)) a I X) c2
  change tops univ (r + 1) (flog (r + 1)) 0 a X = _ at k1
  change tops univ (r + 1) (flog (r + 1)) 1 a X = _ at j2
  change ∀ J, J ≠ K → _ ≤ tops univ (r + 1) (flog (r + 1)) 1 a X at k3
  rw [k1, j2] at G
  rw [j2] at k3
  have card : (Fintype.card (Idx univ (r + 1) a.1) : ℝ) = number univ (r + 1) a.1 := by rw [card_idx]
  have W := winner (S := fun I : Idx univ (r + 1) a.1 => scoreOf (r + 1) X I.1) (F := fun I => (fiber a.2 X I.1 : ℝ)) (B := bal r a X) er.1 e0 e1
    (fun I => F I.1 (idx_card I)) ball (fun I => by
      have q := (abs_le.1 (Q I.1 (idx_card I))).1
      have s : a.1 * μ - c / 4 * a.1 ≤ scoreOf (r + 1) X I.1 := by
        have : scoreOf (r + 1) X I.1 = total (fun t => Real.log ((r + 1).choose t)) X I.1 := rfl
        linarith
      calc Real.exp ((μ - c) * a.1) ≤ Real.exp (-(c / 2 * a.1) + scoreOf (r + 1) X I.1) := Real.exp_le_exp.2 (by nlinarith [mul_pos c0 n0r])
        _ = Real.exp (-(c / 2 * a.1)) * Real.exp (scoreOf (r + 1) X I.1) := Real.exp_add _ _
        _ ≤ ε * factorC (r + 1) a * Real.exp (scoreOf (r + 1) X I.1) := mul_le_mul_of_nonneg_right er.2 (Real.exp_pos _).le
        _ = _ := by ring)
    j1 (fun I hI => by
      rw [aff I, aff J]
      have := mul_le_mul_of_nonneg_left (k3 I hI) ap.le
      linarith)
    (by
      rw [aff K, aff J, card]
      rw [div_lt_iff₀ ap] at G
      linarith)
    (by rw [card]; exact bN.le)
  obtain ⟨w1, w2, w3, w4, w5⟩ := W
  refine ⟨K, w1, w2, w3, w4, ?_, ?_⟩
  · rw [card, aff K, aff J] at w5
    rw [k1, j2]
    unfold logN
    convert w5 using 3; ring
  · rw [k1]; exact aff K

/-- The two variables of the limit laws. -/
theorem share_limit (hη : 0 < η) (hr : 1 ≤ r) (M : ∀ a : ℕ × ℕ, BallsStrip.Table a.1 → ℝ)
    (hM : ∀ a X K, (∀ I : Idx univ (r + 1) a.1, I ≠ K → (fiber a.2 X I.1 : ℝ) < fiber a.2 X K.1) → M a X = fiber a.2 X K.1) {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun a : ℕ × ℕ => prb (tab a) fun X => bal r a X - M a X = 0 ∨ y < Real.log (M a X / (bal r a X - M a X)) / an (r + 1) a) (reg η) (𝓝 (Real.exp (-y))) := by
  have h2 : 2 ≤ r + 1 := by omega
  obtain ⟨sl, pos⟩ := small_log (h := r + 1) hη h2
  have co := core hη hr (show (0 : ℝ) < 1 / 4 by norm_num) le_rfl
  have con : Continuous fun y : ℝ => Real.exp (-y) := by fun_prop
  have hf := nonaffine_log h2
  have key : ∀ a, 0 < an (r + 1) a → ∀ X, Core r (2 * (1 / 4)) a X → bal r a X - M a X ≠ 0 ∧ |Real.log (M a X / (bal r a X - M a X)) / an (r + 1) a -
      (tops univ (r + 1) (flog (r + 1)) 0 a X - tops univ (r + 1) (flog (r + 1)) 1 a X)| ≤ 2 * Real.log (8 * number univ (r + 1) a.1) / an (r + 1) a := by
    rintro a ap X ⟨K, k1, _, k3, k4, k5, _⟩
    have m := hM a X K fun I hI => (k1 I hI).2
    rw [m]
    refine ⟨k3.ne', ?_⟩
    have e : ∀ u v : ℝ, u / an (r + 1) a - v = (u - an (r + 1) a * v) / an (r + 1) a := fun u v => by field_simp
    rw [e, abs_div, abs_of_pos ap]
    refine div_le_div_of_nonneg_right (k5.trans ?_) ap.le
    have := (abs_nonneg _).trans k5
    unfold logN at *; linarith
  rw [tendsto_order]
  constructor
  · intro c hc
    obtain ⟨δ, δ1, δ0⟩ := (((con.tendsto y).comp (show Tendsto (fun δ : ℝ => y + δ) (𝓝[>] 0) (𝓝 y) by
      have : Continuous fun δ : ℝ => y + δ := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))).eventually_const_lt hc).and self_mem_nhdsWithin |>.exists
    have δ0 : 0 < δ := δ0
    have g := ((gumbel_two (sides := univ) (by omega : 0 < r + 1) univ_nonempty hη hf (show 0 ≤ y + δ by linarith)).sub co).eventually_const_lt (show c < Real.exp (-(y + δ)) - 0 by simpa using δ1)
    filter_upwards [g, pos, sl.eventually_lt_const δ0] with a g ap s
    refine g.trans_le (sub_le_iff_le_add.2 (prb_le_add fun X _ q => ?_))
    by_cases w : Core r (2 * (1 / 4)) a X
    · left; right
      have := (abs_le.1 (key a ap X w).2).1
      have q : y + δ < tops univ (r + 1) (flog (r + 1)) 0 a X - tops univ (r + 1) (flog (r + 1)) 1 a X := q
      linarith
    · exact Or.inr w
  · intro c hc
    rcases hy.eq_or_lt with rfl | hy
    · exact Eventually.of_forall fun a => (prb_le_one _ _).trans_lt (by simpa using hc)
    obtain ⟨δ, δ1, δ0, δy⟩ := (((con.tendsto y).comp (show Tendsto (fun δ : ℝ => y - δ) (𝓝[>] 0) (𝓝 y) by
      have : Continuous fun δ : ℝ => y - δ := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))).eventually_lt_const hc).and (Ioc_mem_nhdsGT hy) |>.exists
    have g := ((gumbel_two (sides := univ) (by omega : 0 < r + 1) univ_nonempty hη hf (show 0 ≤ y - δ by linarith)).add co).eventually_lt_const (show Real.exp (-(y - δ)) + 0 < c by simpa using δ1)
    filter_upwards [g, pos, sl.eventually_lt_const δ0] with a g ap s
    refine (prb_le_add fun X _ q => ?_).trans_lt g
    by_cases w : Core r (2 * (1 / 4)) a X
    · left
      obtain ⟨z, t⟩ := key a ap X w
      have := (abs_le.1 t).2
      have q := q.resolve_left z
      change y - δ < tops univ (r + 1) (flog (r + 1)) 0 a X - tops univ (r + 1) (flog (r + 1)) 1 a X
      linarith
    · exact Or.inr w

theorem size_limit (hη : 0 < η) (hr : 1 ≤ r) (x : ℝ) :
    Tendsto (fun a : ℕ × ℕ => prb (tab a) fun X => (Real.log (bal r a X) - (mid (r + 1) a + Real.log (factorC (r + 1) a))) / an (r + 1) a ≤ x) (reg η) (𝓝 (Real.exp (-Real.exp (-x)))) := by
  have h2 : 2 ≤ r + 1 := by omega
  obtain ⟨sl, pos⟩ := small_log (h := r + 1) hη h2
  have co := core hη hr (show (0 : ℝ) < 1 / 4 by norm_num) le_rfl
  have con : Continuous G := by unfold G; fun_prop
  have hf := nonaffine_log h2
  have key : ∀ a, 0 < an (r + 1) a → 0 < factorC (r + 1) a → (1 : ℝ) < number univ (r + 1) a.1 → ∀ X, Core r (2 * (1 / 4)) a X →
      |(Real.log (bal r a X) - (mid (r + 1) a + Real.log (factorC (r + 1) a))) / an (r + 1) a - tops univ (r + 1) (flog (r + 1)) 0 a X| ≤ 2 * Real.log (8 * number univ (r + 1) a.1) / an (r + 1) a := by
    rintro a ap C0 N1 X ⟨K, _, k2, _, _, _, k6⟩
    have E0 : 0 < factorC (r + 1) a * Real.exp (scoreOf (r + 1) X K.1) := mul_pos C0 (Real.exp_pos _)
    set q := bal r a X / (factorC (r + 1) a * Real.exp (scoreOf (r + 1) X K.1)) with hq
    have k2 := abs_le.1 k2
    have q0 : 1 / 2 ≤ q := by linarith [k2.1]
    have q1 : q ≤ 2 := by linarith [k2.2]
    have qp : 0 < q := by linarith
    have B : bal r a X = q * (factorC (r + 1) a * Real.exp (scoreOf (r + 1) X K.1)) := by rw [hq]; field_simp
    have l : Real.log (bal r a X) = Real.log q + (Real.log (factorC (r + 1) a) + scoreOf (r + 1) X K.1) := by
      rw [B, Real.log_mul qp.ne' E0.ne', Real.log_mul C0.ne' (Real.exp_pos _).ne', Real.log_exp]
    have e : (Real.log (bal r a X) - (mid (r + 1) a + Real.log (factorC (r + 1) a))) / an (r + 1) a - tops univ (r + 1) (flog (r + 1)) 0 a X = Real.log q / an (r + 1) a := by
      rw [l, k6]; field_simp; ring
    rw [e, abs_div, abs_of_pos ap]
    refine div_le_div_of_nonneg_right ?_ ap.le
    have u := Real.log_le_log qp q1
    have v := Real.log_le_log (by norm_num) q0
    rw [one_div, Real.log_inv] at v
    have w : Real.log 2 ≤ Real.log (8 * number univ (r + 1) a.1) := Real.log_le_log two_pos (by linarith)
    have w0 := Real.log_pos one_lt_two
    rw [abs_le]; constructor <;> linarith
  have fin := (err_small (h := r + 1) h2 hη one_pos one_pos).mono fun _ q => q.1
  have N1 := (reg_fst (η := η)).eventually ((number_top (h := r + 1) (sides := univ) (by omega) univ_nonempty).eventually_gt_atTop 1)
  have near : ∀ s : ℝ, Tendsto (fun δ : ℝ => G (x + s * δ)) (𝓝[>] 0) (𝓝 (G x)) := fun s => by
    have : Continuous fun δ : ℝ => G (x + s * δ) := con.comp (by fun_prop)
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  change Tendsto _ _ (𝓝 (G x))
  rw [tendsto_order]
  constructor
  · intro c hc
    obtain ⟨δ, δ1, δ0⟩ := (((near (-1)).eventually_const_lt hc).and self_mem_nhdsWithin).exists
    have δ0 : 0 < δ := δ0
    have g := ((gumbel_one (sides := univ) (by omega : 0 < r + 1) univ_nonempty hη hf (x + -1 * δ)).sub co).eventually_const_lt (show c < G (x + -1 * δ) - 0 by simpa using δ1)
    filter_upwards [g, pos, sl.eventually_lt_const δ0, fin, N1] with a g ap s C0 N1
    refine g.trans_le (sub_le_iff_le_add.2 (prb_le_add fun X _ q => ?_))
    by_cases w : Core r (2 * (1 / 4)) a X
    · left
      have := (abs_le.1 (key a ap C0 N1 X w)).2
      have q : tops univ (r + 1) (flog (r + 1)) 0 a X ≤ x + -1 * δ := q
      linarith
    · exact Or.inr w
  · intro c hc
    obtain ⟨δ, δ1, δ0⟩ := (((near 1).eventually_lt_const hc).and self_mem_nhdsWithin).exists
    have δ0 : 0 < δ := δ0
    have g := ((gumbel_one (sides := univ) (by omega : 0 < r + 1) univ_nonempty hη hf (x + 1 * δ)).add co).eventually_lt_const (show G (x + 1 * δ) + 0 < c by simpa using δ1)
    filter_upwards [g, pos, sl.eventually_lt_const δ0, fin, N1] with a g ap s C0 N1
    refine (prb_le_add fun X _ q => ?_).trans_lt g
    by_cases w : Core r (2 * (1 / 4)) a X
    · left
      have := (abs_le.1 (key a ap C0 N1 X w)).1
      change tops univ (r + 1) (flog (r + 1)) 0 a X ≤ x + 1 * δ
      linarith
    · exact Or.inr w

end BallsTypical
