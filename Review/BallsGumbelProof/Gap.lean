module

public import Review.BallsGumbelProof.Process
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! # The gap of the two largest values from their joint law -/

noncomputable section
namespace BallsGumbel
open Finset Filter Topology
open scoped Classical Nat

/-- The limit law of the largest value, and of the second largest. -/
def G (t : ℝ) : ℝ := Real.exp (-Real.exp (-t))
def H (t : ℝ) : ℝ := (1 + Real.exp (-t)) * Real.exp (-Real.exp (-t))

lemma H_step {a b : ℝ} :
    Real.exp (-b) * (G b - G a) ≤ H b - H a ∧ H b - H a ≤ Real.exp (-a) * (G b - G a) := by
  unfold G H
  set u := Real.exp (-b)
  set v := Real.exp (-a)
  have h1 : (1 + v - u) * Real.exp (-v) ≤ Real.exp (-u) := by
    have := Real.add_one_le_exp (v - u)
    calc _ ≤ Real.exp (v - u) * Real.exp (-v) := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have h2 : (1 + u - v) * Real.exp (-u) ≤ Real.exp (-v) := by
    have := Real.add_one_le_exp (u - v)
    calc _ ≤ Real.exp (u - v) * Real.exp (-u) := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  constructor <;> nlinarith

lemma exp_neg_top : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero

lemma G_top : Tendsto G atTop (𝓝 1) := by
  change Tendsto (fun t => Real.exp (-Real.exp (-t))) _ _
  have := (Real.continuous_exp.tendsto _).comp exp_neg_top.neg
  simpa [G, Function.comp_def] using this

lemma H_top : Tendsto H atTop (𝓝 1) := by
  change Tendsto (fun t => (1 + Real.exp (-t)) * Real.exp (-Real.exp (-t))) _ _
  have := (exp_neg_top.const_add 1).mul G_top
  simpa [H, G] using this

lemma H_bot : Tendsto H atBot (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => Real.exp (-t)) atBot atTop := Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
  have h1 : Tendsto (fun v : ℝ => (1 + v) * Real.exp (-v)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero).add (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    rw [add_zero] at this
    exact this.congr fun v => by ring
  exact h1.comp h

variable {α : Type} {l : Filter α} {Ω : α → Type} {S : ∀ a, Finset (Ω a)} {z1 z2 : ∀ a, Ω a → ℝ}

lemma grid_index (t0 δ : ℝ) (m : ℕ) {z : ℝ} (h0 : t0 < z) (h1 : z ≤ t0 + m * δ) :
    ∃ i ∈ range m, t0 + (i : ℝ) * δ < z ∧ z ≤ t0 + ((i + 1 : ℕ) : ℝ) * δ := by
  induction m with
  | zero => simp at h1; linarith
  | succ m ih =>
    by_cases h : z ≤ t0 + m * δ
    · obtain ⟨i, i1, i2⟩ := ih h
      exact ⟨i, mem_range.2 ((mem_range.1 i1).trans (Nat.lt_succ_self _)), i2⟩
    · exact ⟨m, mem_range.2 (Nat.lt_succ_self _), not_le.1 h, h1⟩

lemma prb_le_add {Ω : Type} {S : Finset Ω} {P Q R : Ω → Prop} (h : ∀ ω ∈ S, P ω → Q ω ∨ R ω) :
    prb S P ≤ prb S Q + prb S R := by
  rw [prb_avg, prb_avg, prb_avg, ← avg_add]
  refine avg_mono fun ω hω => ?_
  have := h ω hω
  by_cases p : P ω <;> by_cases q : Q ω <;> by_cases r : R ω <;> simp_all

lemma prb_le_sum {Ω κ : Type} {S : Finset Ω} {P : Ω → Prop} (T : Finset κ) {Q : κ → Ω → Prop}
    (h : ∀ ω ∈ S, P ω → ∃ k ∈ T, Q k ω) : prb S P ≤ ∑ k ∈ T, prb S (Q k) := by
  simp only [prb_avg]; rw [← avg_sum]
  refine avg_mono fun ω hω => ?_
  split_ifs with p
  · obtain ⟨k, k1, k2⟩ := h ω hω p
    refine le_trans ?_ (single_le_sum (fun k _ => ?_) k1)
    · simp [k2]
    · split_ifs <;> simp
  · exact sum_nonneg fun k _ => by split_ifs <;> simp

lemma sum_le_prb {Ω κ : Type} {S : Finset Ω} {P : Ω → Prop} (T : Finset κ) {Q : κ → Ω → Prop}
    (h : ∀ ω ∈ S, ∀ k ∈ T, Q k ω → P ω) (d : ∀ ω ∈ S, ∀ k ∈ T, ∀ j ∈ T, Q k ω → Q j ω → k = j) :
    ∑ k ∈ T, prb S (Q k) ≤ prb S P := by
  simp only [prb_avg]; rw [← avg_sum]
  refine avg_mono fun ω hω => ?_
  by_cases e : ∃ k ∈ T, Q k ω
  · obtain ⟨k, k1, k2⟩ := e
    rw [sum_eq_single k (fun j j1 j2 => ?_) (fun q => absurd k1 q), ite_eq_left k2, ite_eq_left (h ω hω k k1 k2)]
    rw [ite_eq_right]; exact fun q => j2 (d ω hω j j1 k k1 q k2)
  · rw [sum_eq_zero fun k k1 => ite_eq_right fun q => e ⟨k, k1, q⟩]
    split_ifs <;> simp

lemma prb_diff {Ω : Type} {S : Finset Ω} {P Q : Ω → Prop} (h : ∀ ω ∈ S, Q ω → P ω) :
    prb S (fun ω => P ω ∧ ¬ Q ω) = prb S P - prb S Q := by
  simp only [prb_avg]; rw [← avg_sub]
  unfold avg; congr 1
  refine sum_congr rfl fun ω hω => ?_
  have := h ω hω
  by_cases p : P ω <;> by_cases q : Q ω <;> simp_all

def grid (t0 δ : ℝ) (i : ℕ) : ℝ := t0 + (i : ℝ) * δ

lemma grid_succ (t0 δ : ℝ) (i : ℕ) : grid t0 δ (i + 1) = grid t0 δ i + δ := by unfold grid; push_cast; ring
lemma grid_mono (t0 : ℝ) {δ : ℝ} (h : 0 < δ) {i j : ℕ} (hij : i ≤ j) : grid t0 δ i ≤ grid t0 δ j := by
  unfold grid
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  nlinarith

lemma grid_top (t0 : ℝ) {δ : ℝ} (h : 0 < δ) : Tendsto (grid t0 δ) atTop atTop :=
  tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const h)

lemma cell_unique (t0 : ℝ) {δ : ℝ} (h : 0 < δ) {i j : ℕ} {z : ℝ} (i1 : grid t0 δ i < z) (i2 : z ≤ grid t0 δ (i + 1))
    (j1 : grid t0 δ j < z) (j2 : z ≤ grid t0 δ (j + 1)) : i = j := by
  rcases lt_trichotomy i j with q | q | q
  · linarith [grid_mono t0 h (Nat.succ_le_of_lt q)]
  · exact q
  · linarith [grid_mono t0 h (Nat.succ_le_of_lt q)]

theorem gap_limit (hz : ∀ᶠ a in l, ∀ ω, z2 a ω ≤ z1 a ω) (hS : ∀ᶠ a in l, (S a).Nonempty)
    (h1 : ∀ t : ℝ, Tendsto (fun a => prb (S a) fun ω => z1 a ω ≤ t) l (𝓝 (G t)))
    (h2 : ∀ s t : ℝ, t ≤ s → Tendsto (fun a => prb (S a) fun ω => s < z1 a ω ∧ z2 a ω ≤ t) l (𝓝 (Real.exp (-s) * G t)))
    {y : ℝ} (hy : 0 ≤ y) : Tendsto (fun a => prb (S a) fun ω => y < z1 a ω - z2 a ω) l (𝓝 (Real.exp (-y))) := by
  rw [tendsto_order]
  constructor
  · intro c hc
    have q1 : Tendsto (fun δ : ℝ => Real.exp (-y - δ)) (𝓝[>] 0) (𝓝 (Real.exp (-y))) := by
      have : Continuous fun δ : ℝ => Real.exp (-y - δ) := by fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    obtain ⟨δ, d1, d0⟩ := ((q1.eventually_const_lt hc).and self_mem_nhdsWithin).exists
    have d0 : 0 < δ := d0
    have q2 : Tendsto (fun t0 : ℝ => Real.exp (-y - δ) * (1 - H t0)) atBot (𝓝 (Real.exp (-y - δ))) := by
      simpa using (H_bot.const_sub 1).const_mul (Real.exp (-y - δ))
    obtain ⟨t0, d2⟩ := (q2.eventually_const_lt d1).exists
    have q3 : Tendsto (fun m : ℕ => Real.exp (-y - δ) * (H (grid t0 δ m) - H t0)) atTop (𝓝 (Real.exp (-y - δ) * (1 - H t0))) :=
      ((H_top.comp (grid_top t0 d0)).sub_const _).const_mul _
    obtain ⟨m, d3⟩ := (q3.eventually_const_lt d2).exists
    have q4 := tendsto_finsetSum (range m) fun i _ => (h2 (grid t0 δ (i + 1) + y) (grid t0 δ (i + 1)) (by linarith)).sub
      (h2 (grid t0 δ (i + 1) + y) (grid t0 δ i) (by linarith [grid_mono t0 d0 (Nat.le_succ i)]))
    have q5 : Real.exp (-y - δ) * (H (grid t0 δ m) - H t0) ≤ ∑ i ∈ range m,
        (Real.exp (-(grid t0 δ (i + 1) + y)) * G (grid t0 δ (i + 1)) - Real.exp (-(grid t0 δ (i + 1) + y)) * G (grid t0 δ i)) := by
      have g0 : H t0 = H (grid t0 δ 0) := by simp [grid]
      rw [g0, ← sum_range_sub (fun i => H (grid t0 δ i)), mul_sum]
      refine sum_le_sum fun i _ => ?_
      have := (H_step (a := grid t0 δ i) (b := grid t0 δ (i + 1))).2
      calc _ ≤ Real.exp (-y - δ) * _ := mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
        _ = Real.exp (-(grid t0 δ (i + 1) + y)) * (G (grid t0 δ (i + 1)) - G (grid t0 δ i)) := by
          rw [← mul_assoc, ← Real.exp_add, grid_succ]; congr 2; ring
        _ = _ := by ring
    filter_upwards [q4.eventually_const_lt (d3.trans_le q5)] with a ha
    refine ha.trans_le ?_
    simp only [← prb_diff (S := S a) (P := fun ω => _ < z1 a ω ∧ z2 a ω ≤ _) (Q := fun ω => grid t0 δ (_ + 1) + y < z1 a ω ∧ z2 a ω ≤ grid t0 δ _)
      (fun ω _ h => ⟨h.1, h.2.trans (grid_mono t0 d0 (Nat.le_succ _))⟩)]
    refine sum_le_prb _ (fun ω _ i _ h => ?_) fun ω _ i _ j _ hi hj => ?_
    · linarith [h.1.1, h.1.2]
    · exact cell_unique t0 d0 (not_le.1 fun r => hi.2 ⟨hi.1.1, r⟩) hi.1.2 (not_le.1 fun r => hj.2 ⟨hj.1.1, r⟩) hj.1.2
  · intro c hc
    rcases hy.eq_or_lt with rfl | hy
    · refine Eventually.of_forall fun a => (prb_le_one _ _).trans_lt ?_
      simpa using hc
    have q1 : Tendsto (fun δ : ℝ => Real.exp (-y + δ)) (𝓝[>] 0) (𝓝 (Real.exp (-y))) := by
      have : Continuous fun δ : ℝ => Real.exp (-y + δ) := by fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    obtain ⟨δ, d1, d0, dy⟩ := ((q1.eventually_lt_const hc).and (Ioc_mem_nhdsGT hy)).exists
    have q2 : Tendsto (fun t0 : ℝ => Real.exp (-y + δ) + H t0) atBot (𝓝 (Real.exp (-y + δ))) := by
      simpa using H_bot.const_add (Real.exp (-y + δ))
    obtain ⟨t0, d2⟩ := (q2.eventually_lt_const d1).exists
    have q3 : Tendsto (fun m : ℕ => Real.exp (-y + δ) * H (grid t0 δ m) + H t0 + (1 - G (grid t0 δ m))) atTop
        (𝓝 (Real.exp (-y + δ) + H t0)) := by
      have := (((H_top.comp (grid_top t0 d0)).const_mul (Real.exp (-y + δ))).add_const (H t0)).add
        ((G_top.comp (grid_top t0 d0)).const_sub 1)
      simpa using this
    obtain ⟨m, d3⟩ := (q3.eventually_lt_const d2).exists
    have q4 := (tendsto_finsetSum (range m) fun i _ => (h2 (grid t0 δ i + y) (grid t0 δ (i + 1)) (by rw [grid_succ]; linarith)).sub
      (h2 (grid t0 δ i + y) (grid t0 δ i) (by linarith))).add
      (((h1 t0).add (h2 t0 t0 le_rfl)).add ((h1 (grid t0 δ m)).const_sub 1))
    have q5 : ∑ i ∈ range m,
        (Real.exp (-(grid t0 δ i + y)) * G (grid t0 δ (i + 1)) - Real.exp (-(grid t0 δ i + y)) * G (grid t0 δ i)) ≤
          Real.exp (-y + δ) * H (grid t0 δ m) := by
      have e1 : Real.exp (-y + δ) * (H (grid t0 δ m) - H (grid t0 δ 0)) ≤ Real.exp (-y + δ) * H (grid t0 δ m) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have : 0 ≤ H (grid t0 δ 0) := by unfold H; positivity
        linarith
      refine le_trans ?_ e1
      rw [← sum_range_sub (fun i => H (grid t0 δ i)), mul_sum]
      refine sum_le_sum fun i _ => ?_
      have := (H_step (a := grid t0 δ i) (b := grid t0 δ (i + 1))).1
      calc _ = Real.exp (-y + δ) * (Real.exp (-grid t0 δ (i + 1)) * (G (grid t0 δ (i + 1)) - G (grid t0 δ i))) := by
            rw [← mul_assoc, ← Real.exp_add, grid_succ, ← mul_sub]; congr 2; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
    have q6 : (∑ i ∈ range m,
        (Real.exp (-(grid t0 δ i + y)) * G (grid t0 δ (i + 1)) - Real.exp (-(grid t0 δ i + y)) * G (grid t0 δ i))) +
          (G t0 + Real.exp (-t0) * G t0 + (1 - G (grid t0 δ m))) < c := by
      have : G t0 + Real.exp (-t0) * G t0 = H t0 := by unfold G H; ring
      rw [this]; linarith
    filter_upwards [q4.eventually_lt_const q6, hS, hz] with a ha hS hz
    refine lt_of_le_of_lt ?_ ha
    simp only [← prb_diff (S := S a) (P := fun ω => _ < z1 a ω ∧ z2 a ω ≤ _) (Q := fun ω => grid t0 δ _ + y < z1 a ω ∧ z2 a ω ≤ grid t0 δ _)
      (fun ω _ h => ⟨h.1, h.2.trans (grid_mono t0 d0 (Nat.le_succ _))⟩)]
    have e2 : 1 - prb (S a) (fun ω => z1 a ω ≤ grid t0 δ m) = prb (S a) fun ω => True ∧ ¬ z1 a ω ≤ grid t0 δ m := by
      rw [prb_diff (P := fun _ => True) (Q := fun ω => z1 a ω ≤ grid t0 δ m) fun _ _ _ => trivial]
      congr 1; rw [prb_avg]; simp [avg_one hS]
    rw [e2]
    refine (prb_le_add (Q := fun ω => ∃ i ∈ range m, (grid t0 δ i + y < z1 a ω ∧ z2 a ω ≤ grid t0 δ (i + 1)) ∧
      ¬ (grid t0 δ i + y < z1 a ω ∧ z2 a ω ≤ grid t0 δ i)) (R := fun ω => (z1 a ω ≤ t0 ∨ (t0 < z1 a ω ∧ z2 a ω ≤ t0)) ∨ (True ∧ ¬ z1 a ω ≤ grid t0 δ m))
      fun ω _ h => ?_).trans (add_le_add (prb_le_sum _ fun ω _ h => h) ((prb_le_add fun ω _ h => h).trans
        (add_le_add (prb_le_add fun ω _ h => h) le_rfl)))
    by_cases r1 : z2 a ω ≤ t0
    · right; left
      rcases le_or_gt (z1 a ω) t0 with r | r
      · exact Or.inl r
      · exact Or.inr ⟨r, r1⟩
    by_cases r2 : z2 a ω ≤ grid t0 δ m
    · left
      obtain ⟨i, i1, i2, i3⟩ := grid_index t0 δ m (not_le.1 r1) r2
      exact ⟨i, i1, ⟨by unfold grid; linarith, i3⟩, fun r => not_lt.2 r.2 i2⟩
    · right; right
      exact ⟨trivial, fun r => r2 ((hz ω).trans r)⟩

end BallsGumbel
