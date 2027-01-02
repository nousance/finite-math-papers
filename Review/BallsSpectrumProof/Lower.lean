module

public import Review.BallsSpectrumProof.Upper
public import Review.BallsConcentrateProof.Shapes

@[expose] public section

/-! # Realizing the marked probabilities -/

noncomputable section
namespace BallsSpec
open Finset BallsRect BallsConc Filter Topology
open scoped Classical
open BallsSigns (Table signs errors Minimizing)
open BallsWeights (ball center Half)

variable {r a b n : ℕ}

/-- Pad a list of signs to a balanced one: the list, its negative, then alternating signs. -/
def pad (σ : Fin a → ℝ) (i : ℕ) : ℝ :=
  if h : i < a then σ ⟨i, h⟩ else if h : i < a + a then -σ ⟨i - a, by omega⟩ else (-1) ^ i

lemma pad_sum (σ : Fin a → ℝ) (m : ℕ) : ∑ i : Fin (a + a + 2 * m), pad σ i = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => pad σ i), sum_range_add, sum_range_add]
  have e1 : ∑ i ∈ range a, pad σ i = ∑ i, σ i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => pad σ i)]
    exact sum_congr rfl fun i _ => by simp [pad]
  have e2 : ∑ i ∈ range a, pad σ (a + i) = -∑ i, σ i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => pad σ (a + i)), ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by simp [pad]
  have e3 : ∑ i ∈ range (2 * m), pad σ (a + a + i) = 0 := by
    have : ∀ i, pad σ (a + a + i) = (-1) ^ i := fun i => by
      unfold pad
      rw [dif_neg (by omega), dif_neg (by omega), pow_add, ← two_mul, pow_mul]; norm_num
    simp_rw [this]
    induction m with
    | zero => simp
    | succ m ih => rw [mul_add, mul_one, sum_range_succ, sum_range_succ, ih, pow_succ, pow_mul]; norm_num
  rw [e1, e2, e3]; ring

lemma pad_signs {σ : Fin a → ℝ} (h : Signs σ) (i : ℕ) : pad σ i = 1 ∨ pad σ i = -1 := by
  unfold pad; split_ifs with h1 h2
  · exact h _
  · rcases h ⟨i - a, by omega⟩ with h | h <;> rw [h] <;> simp
  · exact neg_one_pow_eq_or ℝ i

/-- The table with the errors G at the signs σ, τ. -/
def tab (G : Finset (Fin n × Fin n)) (σ τ : Fin n → ℝ) : Table n := fun i j =>
  if (i, j) ∈ G then decide (σ i * τ j = 1) else decide (σ i * τ j = -1)

lemma tab_errors (G : Finset (Fin n × Fin n)) {σ τ : Fin n → ℝ} (h1 : Signs σ) (h2 : Signs τ) :
    errors (tab G σ τ) σ τ = G := by
  ext ⟨i, j⟩
  unfold errors; rw [mem_filter]
  simp only [mem_univ, true_and, signs, Matrix.of_apply, tab]
  by_cases h : (i, j) ∈ G <;> rcases h1 i with h3 | h3 <;> rcases h2 j with h4 | h4 <;>
    simp [h, h3, h4] <;> norm_num

lemma flip_tab (G : Finset (Fin n × Fin n)) (σ τ : Fin n → ℝ) : flipT (tab G σ τ) = tab (swp G) τ σ := by
  funext i j; unfold flipT tab; simp only [mem_swp, mul_comm]

lemma tab_col {G : Finset (Fin n × Fin n)} {σ τ : Fin n → ℝ} (h1 : Signs σ) (h2 : Signs τ) (s : ∑ i, σ i = 0) (j : Fin n)
    (z : ∑ i with (i, j) ∈ G, σ i = 0) : 2 * #{i | tab G σ τ i j = true} = n := by
  have e : ∀ i, (if tab G σ τ i j = true then (1 : ℝ) else 0) =
      (1 - τ j * (σ i - 2 * if (i, j) ∈ G then σ i else 0)) / 2 := by
    intro i; unfold tab
    by_cases h : (i, j) ∈ G <;> rcases h1 i with h3 | h3 <;> rcases h2 j with h4 | h4 <;>
      simp [h, h3, h4] <;> norm_num
  have : (#{i | tab G σ τ i j = true} : ℝ) = n / 2 := by
    rw [← sum_boole]; simp_rw [e]
    rw [← sum_div, sum_sub_distrib, ← mul_sum, sum_sub_distrib, ← mul_sum, s, ← sum_filter, z]; simp
  have : (2 : ℝ) * #{i | tab G σ τ i j = true} = n := by rw [this]; ring
  exact_mod_cast this

lemma tab_half {G : Finset (Fin n × Fin n)} {σ τ : Fin n → ℝ} (h1 : Signs σ) (h2 : Signs τ) (s : ∑ i, σ i = 0)
    (t : ∑ i, τ i = 0) (z : Zero G σ τ) : Half (tab G σ τ) := by
  refine ⟨fun i => ?_, fun j => tab_col h1 h2 s j (z.2 j)⟩
  have := tab_col h2 h1 t i ((zero_swp z).2 i)
  rw [← flip_tab] at this; exact this

/-- Few errors determine the best signs up to a common change. -/
lemma unique {X : Table n} {σ τ σ' τ' : Fin n → ℝ} (h1 : Signs σ) (h2 : Signs τ) (few : 2 * #(errors X σ τ) < n)
    (m : Minimizing X σ' τ') : errors X σ' τ' = errors X σ τ := by
  let bit (σ : Fin n → ℝ) (i : Fin n) : Bool := decide (σ i = -1)
  have er {σ τ : Fin n → ℝ} (h1 : Signs σ) (h2 : Signs τ) : errs X (bit σ) (bit τ) = errors X σ τ := by
    ext ⟨i, k⟩
    rw [mem_errs]; unfold errors; rw [mem_filter]
    simp only [mem_univ, true_and, signs, Matrix.of_apply, bit]
    rcases Bool.eq_false_or_eq_true (X i k) with h3 | h3 <;> rcases h1 i with h4 | h4 <;> rcases h2 k with h5 | h5 <;>
      simp [h3, h4, h5] <;> norm_num
  have := unique_errs (X := X) (s := bit σ) (t := bit τ) (by rw [er h1 h2]; exact few) (bit σ') (bit τ')
  rw [er h1 h2, er m.1 m.2.1] at this
  exact this.resolve_right (not_lt.mpr (m.2.2 σ τ h1 h2))

/-- An unmarked graph. -/
theorem realize (hr : 1 ≤ r) {G : Finset (Fin a × Fin b)} {σ : Fin a → ℝ} {τ : Fin b → ℝ} (h1 : Signs σ) (h2 : Signs τ)
    (z : Zero G σ τ) : Lim r (P r G) := by
  let N m := 2 * (a + b + m)
  let e m (i : Fin a) : Fin (N m) := ⟨i, by have := i.2; simp only [N]; omega⟩
  let f m (i : Fin b) : Fin (N m) := ⟨i, by have := i.2; simp only [N]; omega⟩
  let s m : Fin (N m) → ℝ := fun i => pad σ i
  let t m : Fin (N m) → ℝ := fun i => pad τ i
  have he m : Function.Injective (e m) := fun i j h => Fin.ext (by simpa [e] using h)
  have hf m : Function.Injective (f m) := fun i j h => Fin.ext (by simpa [f] using h)
  have ss m : Signs (s m) := fun i => pad_signs h1 i
  have st m : Signs (t m) := fun i => pad_signs h2 i
  have s0 m : ∑ i, s m i = 0 := by
    have := pad_sum σ (b + m)
    rw [Fin.sum_univ_eq_sum_range (fun i => pad σ i)] at this ⊢
    rw [← this]; congr 2; simp only [N]; ring
  have t0 m : ∑ i, t m i = 0 := by
    have := pad_sum τ (a + m)
    rw [Fin.sum_univ_eq_sum_range (fun i => pad τ i)] at this ⊢
    rw [← this]; congr 2; simp only [N]; ring
  have zz m : Zero (place G (e m) (f m)) (s m) (t m) := by
    constructor
    · intro i
      by_cases h : ∃ i', e m i' = i
      · obtain ⟨i', rfl⟩ := h
        rw [← z.1 i']
        symm
        refine sum_bij (fun j _ => f m j) (fun j hj => ?_) (fun _ _ _ _ h => hf m h) (fun j hj => ?_) fun j _ => ?_
        · exact mem_filter.mpr ⟨mem_univ _, mem_image.mpr ⟨(i', j), (mem_filter.mp hj).2, rfl⟩⟩
        · obtain ⟨p, hp, hp'⟩ := mem_image.mp (mem_filter.mp hj).2
          simp only [Prod.mk.injEq] at hp'
          exact ⟨p.2, mem_filter.mpr ⟨mem_univ _, by rw [← he m hp'.1]; exact hp⟩, hp'.2⟩
        · simp [t, f, pad]
      · refine sum_eq_zero fun j hj => absurd ?_ h
        obtain ⟨p, hp, hp'⟩ := mem_image.mp (mem_filter.mp hj).2
        exact ⟨p.1, congrArg Prod.fst hp'⟩
    · intro i
      by_cases h : ∃ i', f m i' = i
      · obtain ⟨i', rfl⟩ := h
        rw [← z.2 i']
        symm
        refine sum_bij (fun j _ => e m j) (fun j hj => ?_) (fun _ _ _ _ h => he m h) (fun j hj => ?_) fun j _ => ?_
        · exact mem_filter.mpr ⟨mem_univ _, mem_image.mpr ⟨(j, i'), (mem_filter.mp hj).2, rfl⟩⟩
        · obtain ⟨p, hp, hp'⟩ := mem_image.mp (mem_filter.mp hj).2
          simp only [Prod.mk.injEq] at hp'
          exact ⟨p.1, mem_filter.mpr ⟨mem_univ _, by rw [← hf m hp'.2]; exact hp⟩, hp'.1⟩
        · simp [s, e, pad]
      · refine sum_eq_zero fun j hj => absurd ?_ h
        obtain ⟨p, hp, hp'⟩ := mem_image.mp (mem_filter.mp hj).2
        exact ⟨p.2, congrArg Prod.snd hp'⟩
  let X m : Table (N m) := tab (place G (e m) (f m)) (s m) (t m)
  have hX m : Half (X m) := tab_half (ss m) (st m) (s0 m) (t0 m) (zz m)
  have Nt : Tendsto N atTop atTop := tendsto_atTop_mono (fun m => (by omega : m ≤ 2 * (a + b + m))) tendsto_id
  refine ⟨N, X, Nt, fun m => even_two_mul _, hX, ?_⟩
  obtain ⟨C, C0, hC⟩ := close hr
  have d0 : Tendsto (fun k => quot r (X k) - P r G) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_div_atTop_nhds_zero_nat C).comp Nt)
    filter_upwards [eventually_ge_atTop (#G + 1)] with m hm
    obtain ⟨σ', τ', mi⟩ := minimizer (X m)
    have c := hC (N m) (by simp only [N]; omega) (even_two_mul _) _ (hX m) _ _ mi
    have ee := tab_errors (place G (e m) (f m)) (ss m) (st m)
    have cG : #(place G (e m) (f m)) ≤ #G := card_image_le
    rw [unique (ss m) (st m) (by rw [ee]; simp only [N]; omega) mi, ee, P_place hr G (he m) (hf m)] at c
    exact c
  simpa using d0.add_const (P r G)

lemma lim_iff {x : ℝ} : Lim r x ↔ ∀ ε > 0, ∀ N : ℕ, ∃ n, N ≤ n ∧ Even n ∧ ∃ X : Table n, Half X ∧ |quot r X - x| < ε := by
  constructor
  · rintro ⟨n, X, h1, h2, h3, h4⟩ ε hε N
    obtain ⟨k, k1, k2⟩ := ((h1.eventually_ge_atTop N).and (Metric.tendsto_nhds.mp h4 ε hε)).exists
    exact ⟨n k, k1, h2 k, X k, h3 k, k2⟩
  · intro h
    choose n h1 h2 X h3 h4 using fun k : ℕ => h (1 / (k + 1)) (by positivity) k
    refine ⟨n, X, tendsto_atTop_mono h1 tendsto_id, h2, h3, ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (h4 k).le) tendsto_one_div_add_atTop_nhds_zero_nat

/-- Limits of limits are limits. -/
lemma lim_closed {x : ℝ} {u : ℕ → ℝ} (hu : ∀ k, Lim r (u k)) (ht : Tendsto u atTop (𝓝 x)) : Lim r x := by
  rw [lim_iff]; intro ε hε N
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp ht (ε / 2) (by linarith)).exists
  obtain ⟨n, h1, h2, X, h3, h4⟩ := lim_iff.mp (hu k) (ε / 2) (by linarith) N
  refine ⟨n, h1, h2, X, h3, ?_⟩
  rw [Real.dist_eq] at hk
  calc _ ≤ |quot r X - u k| + |u k - x| := abs_sub_le _ _ _
    _ < _ := by linarith

end BallsSpec
