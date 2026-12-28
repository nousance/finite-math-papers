module

public import Review.LawExtraProof.HistDraw
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

/-! Zero rows and proportional rows under prescribed letter counts. -/

noncomputable section
namespace FiniteMath.LawHistogram
open Finset Filter
open scoped Classical Nat Topology

variable {ι : Type} [Fintype ι]

/-! ## A sum of independent letters is close to its mean -/

theorem sum_words_succ (n : ℕ) (F : (Fin (n + 1) → ι) → ℝ) :
    ∑ y, F y = ∑ x, ∑ y : Fin n → ι, F (Fin.cons x y) := by
  refine ((Fin.consEquiv fun _ : Fin (n + 1) => ι).sum_comp F).symm.trans ?_
  rw [Fintype.sum_prod_type]
  rfl

theorem moments {v g : ι → ℝ} (hs : ∑ x, v x = 1) (hg : ∑ x, v x * g x = 0) (n : ℕ) :
    (∑ y : Fin n → ι, ∏ j, v (y j)) = 1 ∧
    (∑ y : Fin n → ι, (∏ j, v (y j)) * ∑ j, g (y j)) = 0 ∧
    (∑ y : Fin n → ι, (∏ j, v (y j)) * (∑ j, g (y j)) ^ 2) = n * ∑ x, v x * g x ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [sum_words_succ]
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← mul_sum, h0, mul_one, hs]
    · rw [sum_words_succ]
      have (x : ι) (y : Fin n → ι) : (v x * ∏ j, v (y j)) * (g x + ∑ j, g (y j)) =
          v x * g x * ∏ j, v (y j) + v x * ((∏ j, v (y j)) * ∑ j, g (y j)) := by ring
      simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, this,
        sum_add_distrib, ← mul_sum, h0, h1, mul_one, mul_zero, hg, add_zero]
    · rw [sum_words_succ]
      have (x : ι) (y : Fin n → ι) : (v x * ∏ j, v (y j)) * (g x + ∑ j, g (y j)) ^ 2 =
          v x * g x ^ 2 * ∏ j, v (y j) + 2 * (v x * g x) * ((∏ j, v (y j)) * ∑ j, g (y j)) +
            v x * ((∏ j, v (y j)) * (∑ j, g (y j)) ^ 2) := by ring
      simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, this,
        sum_add_distrib, ← mul_sum, h0, h1, h2, mul_one, mul_zero, add_zero,
        ← sum_mul, hs, one_mul]
      push_cast
      ring

theorem mean_deviation {v g : ι → ℝ} (hv : ∀ x, 0 ≤ v x) (hs : ∑ x, v x = 1)
    (hg : ∑ x, v x * g x = 0) {s : ℝ} (hgs : ∀ x, |g x| ≤ s) {η : ℝ} (hη : 0 < η) {n : ℕ} (hn : 0 < n) :
    ∑ y : Fin n → ι, (∏ j, v (y j)) * |(∑ j, g (y j)) / n| ≤ η / 2 + s ^ 2 / (2 * η * n) := by
  obtain ⟨h0, -, h2⟩ := moments hs hg n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpt (t : ℝ) : |t| ≤ η / 2 + t ^ 2 / (2 * η) := by
    have : η / 2 + t ^ 2 / (2 * η) - |t| = (|t| - η) ^ 2 / (2 * η) := by
      rw [← sq_abs t]
      field_simp
      ring
    have h : 0 ≤ (|t| - η) ^ 2 / (2 * η) := by positivity
    linarith
  have hvar : ∑ x, v x * g x ^ 2 ≤ s ^ 2 := by
    calc _ ≤ ∑ x, v x * s ^ 2 := by
          refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hv x)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hgs x) 2
      _ = s ^ 2 := by rw [← sum_mul, hs, one_mul]
  calc _ ≤ ∑ y : Fin n → ι, (∏ j, v (y j)) * (η / 2 + ((∑ j, g (y j)) / n) ^ 2 / (2 * η)) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpt _) (prod_nonneg fun j _ => hv _)
    _ = (∑ y : Fin n → ι, ∏ j, v (y j)) * (η / 2) +
        (∑ y : Fin n → ι, (∏ j, v (y j)) * (∑ j, g (y j)) ^ 2) * (1 / (2 * η * n ^ 2)) := by
        rw [sum_mul, sum_mul, ← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        field_simp
    _ = η / 2 + (∑ x, v x * g x ^ 2) * (1 / (2 * η * n)) := by
        rw [h0, h2]; field_simp
    _ ≤ η / 2 + s ^ 2 * (1 / (2 * η * n)) := by gcongr
    _ = _ := by ring

/-! ## Events on a set of rows -/

abbrev Cells (n : ℕ) := Fin n × Fin n

/-- The proportion of an event among the arrays with letter counts `N`. -/
def share {n : ℕ} (N : ι → ℕ) (E : (Cells n → ι) → Prop) : ℝ :=
  (#{f : Cells n → ι | hist f = N ∧ E f} : ℝ) / #(words (Cells n) N)

theorem card_cells (n : ℕ) : Fintype.card (Cells n) = n ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_fin, sq]

theorem share_rows {n : ℕ} (S : Finset (Fin n)) (ev : ({q : Cells n // q.1 ∈ S} → ι) → Prop)
    {N : ι → ℕ} (hN : ∑ x, N x = n ^ 2) (T : Finset ({q : Cells n // q.1 ∈ S} → ι))
    (hT : ∀ Y, Y ∈ T ↔ ev Y) :
    share N (fun f : Cells n → ι => ev fun q => f q) = ∑ Y ∈ T, draw N (hist Y) := by
  have h := card_event (fun q : Cells n => q.1 ∈ S) ev (N := N) (by rw [hN, card_cells])
  rw [share, h, ← sum_filter]
  refine sum_congr (Finset.ext fun Y => ?_) fun _ _ => rfl
  rw [hT, mem_filter]
  exact and_iff_right (mem_univ _)

omit [Fintype ι] in
theorem prod_rows {n : ℕ} (S : Finset (Fin n)) (h : Cells n → ℝ) :
    ∏ q : {q : Cells n // q.1 ∈ S}, h q = ∏ i ∈ S, ∏ j, h (i, j) := by
  rw [← prod_product' S univ fun i j => h (i, j)]
  exact (prod_subtype (S ×ˢ univ) (fun q => by simp) h).symm

theorem sum_rows {n : ℕ} (S : Finset (Fin n)) (h : Cells n → ℕ) :
    ∑ q : {q : Cells n // q.1 ∈ S}, h q = ∑ i ∈ S, ∑ j, h (i, j) := by
  rw [← sum_product' S univ fun i j => h (i, j)]
  exact (sum_subtype (S ×ˢ univ) (fun q => by simp) h).symm

theorem card_rows {n : ℕ} (S : Finset (Fin n)) :
    Fintype.card {q : Cells n // q.1 ∈ S} = #S * n := by
  have := sum_rows S fun _ => 1
  simpa using this

theorem prod_hist {α : Type} [Fintype α] (w : ι → ℝ) (Y : α → ι) :
    ∏ x, w x ^ hist Y x = ∏ q, w (Y q) := by
  have := prod_fiberwise_of_maps_to (s := univ) (t := univ) (g := Y) (fun _ _ => mem_univ _)
    fun q => w (Y q)
  rw [← this]
  refine prod_congr rfl fun x _ => ?_
  rw [prod_congr rfl fun q hq => by rw [(mem_filter.1 hq).2], prod_const]
  rfl

/-- The error of a factor `exp e` with `e → 0`. -/
theorem exp_error {E e δ : ℝ} (he : |e| ≤ δ) (hδ : δ ≤ 1) :
    |Real.exp (E + e) - Real.exp E| ≤ 2 * δ * Real.exp E := by
  have h : Real.exp (E + e) - Real.exp E = Real.exp E * (Real.exp e - 1) := by
    rw [Real.exp_add]; ring
  rw [h, abs_mul, abs_of_pos (Real.exp_pos E), mul_comm]
  have := Real.abs_exp_sub_one_le (he.trans hδ)
  gcongr
  linarith

theorem eventually_div_le (C : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, C / n ≤ δ := by
  have h : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat C
  exact (h.eventually (gt_mem_nhds hδ)).mono fun n hn => hn.le

/-- All entries of the rows `S` are the letter `i₀`. -/
theorem constant_block {w : ι → ℝ} (hw : ∀ x, 0 < w x) {B : ℝ} (hB : 0 ≤ B) (k : ℕ) (i₀ : ι)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N, Near w B n N → ∀ S : Finset (Fin n), #S = k →
      |share N (fun f : Cells n → ι => ∀ i ∈ S, ∀ j, f (i, j) = i₀) - w i₀ ^ (k * n) *
        Real.exp (expo w k (dev w n N) fun x => if x = i₀ then (k : ℝ) else 0)| ≤
      ε * (w i₀ ^ (k * n) *
        Real.exp (expo w k (dev w n N) fun x => if x = i₀ then (k : ℝ) else 0)) := by
  obtain ⟨C, hC, h⟩ := draw_estimate hw hB k
  filter_upwards [h, eventually_div_le C (by positivity : 0 < min 1 (ε / 2)), eventually_gt_atTop 0]
    with n h hsmall hn
  intro N hN S hS
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h1 : share N (fun f : Cells n → ι => ∀ i ∈ S, ∀ j, f (i, j) = i₀) =
      draw N (hist fun _ : {q : Cells n // q.1 ∈ S} => i₀) := by
    have := share_rows (n := n) S (fun Y => Y = fun _ => i₀) hN.1 {fun _ => i₀}
      fun Y => mem_singleton
    rw [sum_singleton] at this
    rw [← this]
    congr 1
    funext f
    refine propext ⟨fun h => funext fun q => h q.1.1 q.2 q.1.2, fun h i hi j => ?_⟩
    exact congrFun h ⟨(i, j), hi⟩
  have hh : (hist fun _ : {q : Cells n // q.1 ∈ S} => i₀) = fun x => if x = i₀ then k * n else 0 := by
    funext x
    by_cases hx : x = i₀
    · rw [ite_eq_left hx, hist, filter_true_of_mem fun _ _ => hx.symm, card_univ, card_rows, hS]
    · rw [ite_eq_right hx, hist, filter_false_of_mem fun _ _ => Ne.symm hx, card_empty]
  obtain ⟨e, he, hd⟩ := h N hN _ (show ∑ x, (hist fun _ : {q : Cells n // q.1 ∈ S} => i₀) x = k * n by
    rw [sum_hist, card_rows, hS])
  have hβ : (fun x => ((hist fun _ : {q : Cells n // q.1 ∈ S} => i₀) x : ℝ) / n) =
      fun x => if x = i₀ then (k : ℝ) else 0 := by
    funext x
    rw [hh]
    by_cases hx : x = i₀
    · simp only [hx, ite_true]
      push_cast
      field_simp
    · simp [hx]
  rw [hβ] at hd
  have hp : ∏ x, w x ^ (hist fun _ : {q : Cells n // q.1 ∈ S} => i₀) x = w i₀ ^ (k * n) := by
    rw [prod_hist, prod_const, card_univ, card_rows, hS]
  rw [hp] at hd
  rw [h1, hd, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg (hw i₀).le _)]
  have h2 := exp_error (E := expo w k (dev w n N) fun x => if x = i₀ then (k : ℝ) else 0)
    (he.trans hsmall) (min_le_left _ _)
  have h3 : 2 * min 1 (ε / 2) ≤ ε := by linarith [min_le_right 1 (ε / 2)]
  have h4 := pow_pos (hw i₀) (k * n)
  calc _ ≤ w i₀ ^ (k * n) * (2 * min 1 (ε / 2) *
        Real.exp (expo w k (dev w n N) fun x => if x = i₀ then (k : ℝ) else 0)) := by gcongr
    _ ≤ w i₀ ^ (k * n) * (ε *
        Real.exp (expo w k (dev w n N) fun x => if x = i₀ then (k : ℝ) else 0)) := by gcongr
    _ = _ := by ring

def tilt (w : ι → ℝ) (s : ℕ) (x : ι) : ℝ := w x ^ s / ∑ y, w y ^ s

/-- The rows `S` are images of the row `r` under permutations of the letters that preserve the law. -/
theorem proportional_block {w : ι → ℝ} (hw : ∀ x, 0 < w x) (hne : Nonempty ι) {B : ℝ} (hB : 0 ≤ B)
    (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N, Near w B n N → ∀ S : Finset (Fin n), #S = s → ∀ r ∈ S,
      ∀ σ : Fin n → Equiv.Perm ι, σ r = 1 → (∀ i ∈ S, ∀ x, w (σ i x) = w x) →
      |share N (fun f : Cells n → ι => ∀ i ∈ S, ∀ j, f (i, j) = σ i (f (r, j))) -
        (∑ x, w x ^ s) ^ n * Real.exp (expo w s (dev w n N) fun x => s * tilt w s x)| ≤
      ε * ((∑ x, w x ^ s) ^ n * Real.exp (expo w s (dev w n N) fun x => s * tilt w s x)) := by
  set c := ∑ x, w x ^ s with hc
  have hc0 : 0 < c := sum_pos (fun x _ => pow_pos (hw x) _) univ_nonempty
  set K := expoBound w s B with hK
  set Λ := ∑ x, (B + s) / w x with hΛ
  have hΛ0 : 0 ≤ Λ := sum_nonneg fun x _ => by have := hw x; positivity
  have htpos (x : ι) : 0 < tilt w s x := div_pos (pow_pos (hw x) _) hc0
  have htsum : ∑ x, tilt w s x = 1 := by
    unfold tilt
    rw [← sum_div, div_self hc0.ne']
  have htle (x : ι) : tilt w s x ≤ 1 := by
    rw [← htsum]
    exact single_le_sum (fun y _ => (htpos y).le) (mem_univ x)
  -- the size of the errors
  set A := Real.exp (K + 1) with hA
  have hA0 : 0 < A := Real.exp_pos _
  set ε' := ε * Real.exp (-K) with hε'
  have hε0 : 0 < ε' := by positivity
  set D : ℝ := A * (Λ * Fintype.card ι) + 1 with hD
  have hD0 : 0 < D := by positivity
  set η := ε' / D with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨C, hC, h⟩ := draw_estimate hw hB s
  filter_upwards [h, eventually_div_le C one_pos,
    eventually_div_le (A * C + A * (Λ * Fintype.card ι) * (s ^ 2 / (2 * η))) (half_pos hε0),
    eventually_gt_atTop 0] with n h hone hsmall hn
  intro N hN S hS r hr σ hσr hσ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  let fill : (Fin n → ι) → {q : Cells n // q.1 ∈ S} → ι := fun y q => σ q.1.1 (y q.1.2)
  have h1 : share N (fun f : Cells n → ι => ∀ i ∈ S, ∀ j, f (i, j) = σ i (f (r, j))) =
      ∑ y : Fin n → ι, draw N (hist (fill y)) := by
    let T : Finset ({q : Cells n // q.1 ∈ S} → ι) :=
      {Y | ∀ q : {q : Cells n // q.1 ∈ S}, Y q = σ q.1.1 (Y ⟨(r, q.1.2), hr⟩)}
    have hT (Y : {q : Cells n // q.1 ∈ S} → ι) : Y ∈ T ↔
        ∀ q : {q : Cells n // q.1 ∈ S}, Y q = σ q.1.1 (Y ⟨(r, q.1.2), hr⟩) := by
      rw [mem_filter]
      exact and_iff_right (mem_univ _)
    have := share_rows (n := n) S
      (fun Y => ∀ q : {q : Cells n // q.1 ∈ S}, Y q = σ q.1.1 (Y ⟨(r, q.1.2), hr⟩)) hN.1 T hT
    have he : (fun f : Cells n → ι => ∀ i ∈ S, ∀ j, f (i, j) = σ i (f (r, j))) = fun f : Cells n → ι =>
        ∀ q : {q : Cells n // q.1 ∈ S}, f q = σ q.1.1 (f (r, q.1.2)) := by
      funext f
      exact propext ⟨fun h q => h q.1.1 q.2 q.1.2, fun h i hi j => h ⟨(i, j), hi⟩⟩
    rw [he, this]
    refine sum_nbij' (fun Y j => Y ⟨(r, j), hr⟩) fill (fun _ _ => mem_univ _) ?_ ?_ ?_ ?_
    · intro y _
      refine (hT _).2 fun q => ?_
      simp [fill, hσr]
    · intro Y hY
      funext q
      exact ((hT Y).1 hY q).symm
    · intro y _
      funext j
      simp [fill, hσr]
    · intro Y hY
      refine congrArg _ (congrArg _ (funext fun q => ?_))
      exact (hT Y).1 hY q
  -- letter counts of a block
  let m : ι → ι → ℕ := fun x u => #{i ∈ S | σ i u = x}
  have hcount (y : Fin n → ι) (x : ι) : hist (fill y) x = ∑ j, m x (y j) := by
    simp only [hist, m, card_filter]
    rw [sum_rows S fun q => if σ q.1 (y q.2) = x then 1 else 0, sum_comm]
  have hms (x u : ι) : m x u ≤ s := by
    rw [← hS]
    exact card_le_card (filter_subset _ _)
  have hmean (x : ι) : ∑ u, tilt w s u * (m x u - s * tilt w s x) = 0 := by
    have h2 : ∑ u, tilt w s u * (m x u : ℝ) = s * tilt w s x := by
      simp only [m, card_filter]
      push_cast
      simp only [mul_sum]
      rw [sum_comm]
      have h3 : ∀ i ∈ S, ∑ u, tilt w s u * (if σ i u = x then (1 : ℝ) else 0) = tilt w s x := by
        intro i hi
        rw [sum_eq_single ((σ i).symm x)]
        · simp only [Equiv.apply_symm_apply, ite_true, mul_one, tilt]
          have := hσ i hi ((σ i).symm x)
          rw [Equiv.apply_symm_apply] at this
          rw [this]
        · intro u _ hu
          rw [ite_eq_right fun h => hu ((σ i).eq_symm_apply.2 h), mul_zero]
        · simp
      rw [sum_congr rfl h3, sum_const, hS, nsmul_eq_mul]
    simp only [mul_sub]
    rw [sum_sub_distrib, h2, ← sum_mul, htsum, one_mul, sub_self]
  -- one anchor word
  let β : (Fin n → ι) → ι → ℝ := fun y x => (hist (fill y) x : ℝ) / n
  set E₀ := expo w s (dev w n N) (fun x => s * tilt w s x) with hE₀
  have hβ (y : Fin n → ι) (x : ι) : 0 ≤ β y x ∧ β y x ≤ s := by
    refine ⟨by positivity, ?_⟩
    simp only [β]
    rw [div_le_iff₀ hn0, hcount]
    have : ∑ j, m x (y j) ≤ s * n := by
      calc _ ≤ ∑ _j : Fin n, s := sum_le_sum fun j _ => hms x (y j)
        _ = _ := by simp [mul_comm]
    exact_mod_cast this
  have hγ (x : ι) : 0 ≤ (s : ℝ) * tilt w s x ∧ (s : ℝ) * tilt w s x ≤ s :=
    ⟨mul_nonneg (by positivity) (htpos x).le, mul_le_of_le_one_right (by positivity) (htle x)⟩
  have hword (y : Fin n → ι) : ∃ e : ℝ, |e| ≤ C / n ∧ draw N (hist (fill y)) =
      c ^ n * (∏ j, tilt w s (y j)) * Real.exp (expo w s (dev w n N) (β y) + e) := by
    obtain ⟨e, he, hd⟩ := h N hN (hist (fill y)) (by rw [sum_hist, card_rows, hS])
    refine ⟨e, he, ?_⟩
    rw [hd]
    congr 1
    rw [prod_hist]
    have : ∏ q, w (fill y q) = ∏ i ∈ S, ∏ j, w (σ i (y j)) :=
      prod_rows S fun q => w (σ q.1 (y q.2))
    rw [this, prod_congr rfl fun i hi => prod_congr rfl fun j _ => hσ i hi (y j), prod_const, hS,
      ← prod_pow]
    simp only [tilt]
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, ← hc]
    field_simp
  have herr (y : Fin n → ι) :
      |draw N (hist (fill y)) - c ^ n * (∏ j, tilt w s (y j)) * Real.exp E₀| ≤
        c ^ n * (∏ j, tilt w s (y j)) * (A * (C / n + Λ * ∑ x, |β y x - s * tilt w s x|)) := by
    obtain ⟨e, he, hd⟩ := hword y
    have hp : 0 ≤ c ^ n * ∏ j, tilt w s (y j) :=
      mul_nonneg (pow_nonneg hc0.le _) (prod_nonneg fun j _ => (htpos _).le)
    rw [hd, ← mul_sub, abs_mul, abs_of_nonneg hp]
    refine mul_le_mul_of_nonneg_left ?_ hp
    have h2 := abs_expo_le hw hN.2 (hβ y)
    have h3 := abs_expo_le hw hN.2 hγ
    have h4 := expo_lipschitz hw hB hN.2 (hβ y) hγ
    have h5 := he.trans hone
    refine (abs_exp_sub_exp_le (K := K + 1) ?_ ?_).trans ?_
    · linarith [(abs_le.1 h2).2, (abs_le.1 h5).2]
    · linarith [(abs_le.1 h3).2]
    · refine mul_le_mul_of_nonneg_left ?_ hA0.le
      rw [add_sub_right_comm]
      refine (abs_add_le _ _).trans ?_
      linarith
  -- the average deviation
  have hdev (x : ι) : ∑ y : Fin n → ι, (∏ j, tilt w s (y j)) * |β y x - s * tilt w s x| ≤
      η / 2 + s ^ 2 / (2 * η * n) := by
    have h2 := mean_deviation (v := tilt w s) (g := fun u => (m x u : ℝ) - s * tilt w s x) (s := s)
      (fun u => (htpos u).le) htsum (hmean x) (fun u => by
        have h3 : (m x u : ℝ) ≤ s := by exact_mod_cast hms x u
        have h4 : (0 : ℝ) ≤ m x u := by positivity
        rw [abs_le]
        constructor <;> linarith [(hγ x).1, (hγ x).2]) hη0 hn
    refine le_trans (le_of_eq (sum_congr rfl fun y _ => ?_)) h2
    congr 2
    simp only [β]
    rw [hcount, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have hone' : ∑ y : Fin n → ι, ∏ j, tilt w s (y j) = 1 := (moments htsum (hmean (Classical.choice hne)) n).1
  have htotal : |share N (fun f : Cells n → ι => ∀ i ∈ S, ∀ j, f (i, j) = σ i (f (r, j))) -
      c ^ n * Real.exp E₀| ≤ c ^ n * ε' := by
    have h2 : c ^ n * Real.exp E₀ = ∑ y : Fin n → ι, c ^ n * (∏ j, tilt w s (y j)) * Real.exp E₀ := by
      rw [← sum_mul, ← mul_sum, hone', mul_one]
    rw [h1, h2, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => herr y).trans ?_)
    have h3 : ∑ y : Fin n → ι, c ^ n * (∏ j, tilt w s (y j)) *
          (A * (C / n + Λ * ∑ x, |β y x - s * tilt w s x|)) =
        c ^ n * (A * (C / n) * (∑ y : Fin n → ι, ∏ j, tilt w s (y j)) +
          A * Λ * ∑ x, ∑ y : Fin n → ι, (∏ j, tilt w s (y j)) * |β y x - s * tilt w s x|) := by
      rw [sum_comm (s := univ) (t := univ) (f := fun x (y : Fin n → ι) =>
        (∏ j, tilt w s (y j)) * |β y x - s * tilt w s x|)]
      simp only [← mul_sum]
      rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      ring
    rw [h3, hone', mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc0.le _)
    have h4 : ∑ x, ∑ y : Fin n → ι, (∏ j, tilt w s (y j)) * |β y x - s * tilt w s x| ≤
        Fintype.card ι * (η / 2 + s ^ 2 / (2 * η * n)) := by
      calc _ ≤ ∑ _x : ι, (η / 2 + (s : ℝ) ^ 2 / (2 * η * n)) := sum_le_sum fun x _ => hdev x
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
    calc _ ≤ A * (C / n) + A * Λ * (Fintype.card ι * (η / 2 + s ^ 2 / (2 * η * n))) := by gcongr
      _ = (A * C + A * (Λ * Fintype.card ι) * (s ^ 2 / (2 * η))) / n +
          A * (Λ * Fintype.card ι) * η / 2 := by field_simp; ring
      _ ≤ ε' / 2 + D * η / 2 := by
          gcongr
          rw [hD]
          linarith
      _ = ε' := by rw [hη]; field_simp; ring
  refine htotal.trans ?_
  rw [hε']
  have h5 : Real.exp (-K) ≤ Real.exp E₀ :=
    Real.exp_le_exp.2 (abs_le.1 (abs_expo_le hw hN.2 hγ)).1
  have h6 : 0 ≤ c ^ n * ε := by positivity
  nlinarith

end FiniteMath.LawHistogram
