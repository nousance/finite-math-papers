module

public import Review.ExpansionProof.CubeLimitPoisson

@[expose] public section

/-!
# From convergence of point masses to uniform convergence on events

Keep a finite set carrying most of the Poisson mass. The smaller of the two
point masses at each retained count gives a common lower bound, independent
of the event being tested.
-/

noncomputable section
namespace FiniteMath.Boundary

open Finset Filter Topology
open scoped Classical
open _root_.RareZero.Window _root_.NearFair.Profiles

variable {m l : ℕ} {r p b q : ℝ}

private theorem poisson_restrict (hq : 0 ≤ q) (E : ℕ → Prop) [DecidablePred E] :
    Summable (fun k => if E k then cubePoisson q k else 0) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (cubePoisson_hasSum q).summable
  · intro k
    exact ite_nonneg (cubePoisson_nonneg hq k) le_rfl
  · intro k
    split <;> simp [cubePoisson_nonneg hq]

private theorem poisson_complement (hq : 0 ≤ q) (E : ℕ → Prop) :
    (∑' k, if ¬E k then cubePoisson q k else 0) =
      1 - ∑' k, if E k then cubePoisson q k else 0 := by
  apply HasSum.tsum_eq
  refine ((cubePoisson_hasSum q).sub (poisson_restrict hq E).hasSum).congr_fun ?_
  intro k
  by_cases h : E k <;> simp [h]

private theorem prob_finite_values_le (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (X : Sample m l → ℕ) (I : Finset ℕ) (E : ℕ → Prop) :
    ∑ k ∈ I with E k, prob r p b (fun x => X x = k) ≤
      prob r p b (fun x => E (X x)) := by
  unfold prob
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  have he : (∑ k ∈ I with E k, if X x = k then weight r p b x else 0) =
      if X x ∈ I.filter E then weight r p b x else 0 :=
    sum_ite_eq (I.filter E) (X x) (fun _ => weight r p b x)
  refine Eq.trans_le (Eq.trans ?_ he) ?_
  · apply sum_congr rfl
    intro k _
    by_cases h : X x = k <;> simp [h]
  by_cases h : X x ∈ I.filter E
  · simp only [h, (mem_filter.mp h).2, ite_true, le_refl]
  · rw [ite_eq_right h]
    exact ite_nonneg (weight_nonneg hr hp hb x) le_rfl

private theorem poisson_overlap_le (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hq : 0 ≤ q) (X : Sample m l → ℕ) (I : Finset ℕ) (E : ℕ → Prop) :
    (∑ k ∈ I, min (prob r p b (fun x => X x = k)) (cubePoisson q k)) ≤
      prob r p b (fun x => E (X x)) + ∑' k, if ¬E k then cubePoisson q k else 0 := by
  rw [← sum_filter_add_sum_filter_not I E]
  apply add_le_add
  · exact (sum_le_sum fun k _ => min_le_left _ _).trans (prob_finite_values_le hr hp hb X I E)
  · have h := (poisson_restrict hq (fun k => ¬E k)).sum_le_tsum I
      (fun k _ => ite_nonneg (cubePoisson_nonneg hq k) le_rfl)
    rw [← sum_filter] at h
    exact (sum_le_sum fun k _ => min_le_right _ _).trans h

private theorem poisson_distance_le (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (ht : r + p + b = 1) (hq : 0 ≤ q) (X : Sample m l → ℕ) (I : Finset ℕ) (E : ℕ → Prop) :
    |prob r p b (fun x => E (X x)) - ∑' k, if E k then cubePoisson q k else 0| ≤
      1 - ∑ k ∈ I, min (prob r p b (fun x => X x = k)) (cubePoisson q k) := by
  rw [abs_sub_le_iff]
  constructor
  · have h := poisson_overlap_le hr hp hb hq X I (fun k => ¬E k)
    rw [prob_not ht (fun x => E (X x))] at h
    simp only [not_not] at h
    linarith
  · have h := poisson_overlap_le hr hp hb hq X I E
    rw [poisson_complement hq E] at h
    linarith

variable {ρ δ : ℕ → ℝ} {y s : ℝ}

theorem cube_law_eventually
    (hw : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log n) atTop (𝓝 y))
    (hs : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 0 ≤ ρ n ∧ 0 ≤ pos (ρ n) (δ n) ∧ 0 ≤ neg (ρ n) (δ n) := by
  filter_upwards [density_eventually_in_window hw zero_lt_one,
    eventually_abs_delta_le hs (show (0 : ℝ) < 1 / 2 by norm_num)] with n hr hd
  exact ⟨hr.1, pos_nonneg hr.2 hd, neg_nonneg hr.2 hd⟩

/-- Total variation convergence for the count of zero-free rows. -/
theorem cube_zeroFree_variation
    (hw : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - Real.log n) atTop (𝓝 y))
    (hs : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 s)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ E : ℕ → Prop,
      |prob (ρ n) (pos (ρ n) (δ n)) (neg (ρ n) (δ n))
        (fun x : Sample (n - 1) n => E (zeroFreeRows x)) -
        ∑' k, if E k then cubePoisson (Real.exp (-y)) k else 0| < ε := by
  intro ε hε
  let q := Real.exp (-y)
  obtain ⟨K, hK⟩ := ((cubePoisson_hasSum q).tendsto_sum_nat.eventually
    (lt_mem_nhds (show 1 - ε < 1 by linarith))).exists
  let w := fun (n k : ℕ) =>
    prob (ρ n) (pos (ρ n) (δ n)) (neg (ρ n) (δ n))
      (fun x : Sample (n - 1) n => zeroFreeRows x = k)
  have h : Tendsto (fun n => ∑ k ∈ range K, min (w n k) (cubePoisson q k))
      atTop (𝓝 (∑ k ∈ range K, cubePoisson q k)) := by
    apply tendsto_finsetSum
    intro k _
    simpa only [min_self] using (cube_binomial_poisson hw δ k).min
      (tendsto_const_nhds (x := cubePoisson (Real.exp (-y)) k))
  filter_upwards [h.eventually (lt_mem_nhds hK), cube_law_eventually hw hs]
    with n hn hl
  intro E
  refine (poisson_distance_le hl.1 hl.2.1 hl.2.2 (pos_neg_sum _ _)
    (Real.exp_pos (-y)).le zeroFreeRows (range K) E).trans_lt ?_
  change 1 - (∑ k ∈ range K, min (w n k) (cubePoisson q k)) < ε
  linarith

end FiniteMath.Boundary
end
