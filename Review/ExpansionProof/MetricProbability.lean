module

public import Review.ExpansionProof.MetricCount
public import Review.ExpansionSparse.Solution

@[expose] public section

/-!
# Costs of fixed moderate-order modular tests

The list for each modulus is deterministic. Both a small energy and
an upper bound on the original one-column atom are required before
the independent column tests are used.
-/

noncomputable section
namespace FiniteMath.Boundary.Metric

open Finset
open scoped Classical
open FiniteMath.Review.ExpansionIndex

variable {m l q : ℕ} {r p b c₂ c₃ : ℝ}

private theorem prob_mono (hw : ∀ x : Sample m l, 0 ≤ weight r p b x)
    {E F : Sample m l → Prop} (h : ∀ x, E x → F x) :
    prob r p b E ≤ prob r p b F := by
  refine sum_le_sum fun x _ => ?_
  by_cases hx : E x
  · simp [hx, h x hx]
  · rw [ite_eq_right hx]
    exact ite_nonneg (hw x) le_rfl

private theorem prob_cover {T : Type*} (hw : ∀ x : Sample m l, 0 ≤ weight r p b x)
    (s : Finset T) (E : T → Sample m l → Prop) :
    prob r p b (fun x => ∃ t ∈ s, E t x) ≤ ∑ t ∈ s, prob r p b (E t) := by
  unfold prob
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have hn (t : T) (_ : t ∈ s) : 0 ≤ if E t x then weight r p b x else 0 :=
    ite_nonneg (hw x) le_rfl
  by_cases he : ∃ t ∈ s, E t x
  · rw [ite_eq_left he]
    obtain ⟨t, ht, hx⟩ := he
    simpa only [ite_eq_left hx] using single_le_sum hn ht
  · rw [ite_eq_right he]
    exact sum_nonneg hn

theorem prob_union (hw : ∀ x : Sample m l, 0 ≤ weight r p b x)
    {E F G : Sample m l → Prop} (h : ∀ x, E x → F x ∨ G x) :
    prob r p b E ≤ prob r p b F + prob r p b G := by
  unfold prob
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : E x
  · rw [ite_eq_left hx]
    rcases h x hx with hf | hg
    · rw [ite_eq_left hf]
      exact le_add_of_nonneg_right (ite_nonneg (hw x) le_rfl)
    · rw [ite_eq_left hg]
      exact le_add_of_nonneg_left (ite_nonneg (hw x) le_rfl)
  · rw [ite_eq_right hx]
    exact add_nonneg (ite_nonneg (hw x) le_rfl) (ite_nonneg (hw x) le_rfl)

private lemma mass_columnTest (r p b : ℝ) (q : ℕ) (v : Fin m → ℤ) :
    Exposure.mass (colMass r p b) (Sparse.columnTest q v) = atom r p b q v := by
  unfold Exposure.mass atom
  refine sum_congr rfl fun y _ => ?_
  congr 1

/-- Only the deterministic atom bound and energy cutoff restrict the
rows tested in this event. -/
def fixedEvent (r p b c₃ : ℝ) (q : ℕ) (x : Sample m l) : Prop :=
  ∃ (_ : NeZero q) (v : Fin m → ℤ), energy q v < c₃ * m ∧
    atom r p b q v ≤ 16 / (q : ℝ) ∧ kills q v (mat x)

/-- List the residue representatives whose raw probabilities are small. -/
private def trials (m q : ℕ) [NeZero q] (r p b c₃ : ℝ) : Finset (Fin m → ZMod q) :=
  (univ.filter fun z : Fin m → ZMod q => energy q (rep z) < c₃ * m).filter
    fun z => atom r p b q (rep z) ≤ 16 / (q : ℝ)

private theorem trial_cover [NeZero q] (x : Sample m l) (hx : fixedEvent r p b c₃ q x) :
    ∃ z ∈ trials m q r p b c₃, kills q (rep z) (mat x) := by
  obtain ⟨_, v, he, ha, hk⟩ := hx
  let z (i : Fin m) := (v i : ZMod q)
  have htest : Sparse.columnTest q (rep z) = Sparse.columnTest q v :=
    funext fun y => propext (Sparse.columnTest_congr _ _ (cast_rep z) y)
  have ha' : atom r p b q (rep z) = atom r p b q v := by
    rw [← mass_columnTest, ← mass_columnTest, htest]
  refine ⟨z, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ha'.trans_le ha⟩, ?_⟩
  · simpa only [energy, cast_rep] using he
  · intro j
    change Sparse.columnTest q (rep z) (x j)
    rw [htest]
    exact hk j

/-- At each large order, testing the entire deterministic list costs
at most one fourth to the power m when there are at least m columns. -/
theorem fixed_order_bound (m l : ℕ) (hml : m ≤ l) (hq : 1024 ≤ q)
    (hc : c₃ ≤ 1 / 536870912) (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hsum : r + p + b = 1) :
    prob (m := m) (l := l) r p b (fixedEvent r p b c₃ q) ≤ (1 / 4 : ℝ) ^ m := by
  let _ : NeZero q := ⟨by omega⟩
  have hq' : (1024 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq']
  let T := trials m q r p b c₃
  let finish (z : Fin m → ZMod q) (x : Sample m l) := kills q (rep z) (mat x)
  have hcol : Exposure.IsLaw (colMass (m := m) r p b) :=
    Sparse.iid_law ![r, p, b] (Sparse.symbol_law hr hp hb hsum)
  have hw (x : Sample m l) : 0 ≤ weight r p b x := prod_nonneg fun j _ => hcol.1 (x j)
  have htest : ∀ z ∈ T, ∃ test : Fin l → Word m → Prop,
      (∀ j, Exposure.mass (colMass r p b) (test j) ≤ 16 / (q : ℝ)) ∧
      ∀ x, finish z x → ∀ j, test j (x j) := by
    intro z hz
    refine ⟨fun _ => Sparse.columnTest q (rep z), fun j => ?_, fun _ h => h⟩
    rw [mass_columnTest]
    exact (mem_filter.mp hz).2
  have hh := Exposure.trials_bound _ hcol T finish T.card (16 / (q : ℝ)) le_rfl
    (by positivity) htest
  rw [Fintype.card_fin] at hh
  have hsize : (T.card : ℝ) ≤ ((q : ℝ) / 64) ^ m :=
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (small_energy_count m hq hc)
  have hpow : (16 / (q : ℝ)) ^ l ≤ (16 / (q : ℝ)) ^ m :=
    pow_le_pow_of_le_one (by positivity) ((div_le_iff₀ hq0).mpr (by linarith only [hq'])) hml
  calc
    _ ≤ prob r p b (fun x => ∃ z ∈ T, finish z x) := prob_mono hw (fun x hx => trial_cover x hx)
    _ ≤ (T.card : ℝ) * (16 / (q : ℝ)) ^ l := hh
    _ ≤ ((q : ℝ) / 64) ^ m * (16 / (q : ℝ)) ^ m :=
      mul_le_mul hsize hpow (by positivity) (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; field_simp; ring

/-- Only the large moduli at most the moderate-order threshold are tested. -/
def largeEvent (r p b c₂ c₃ : ℝ) (x : Sample m l) : Prop :=
  ∃ q ∈ Icc 1024 ⌊Real.exp (c₂ * m)⌋₊, fixedEvent r p b c₃ q x

/-- The saving in the candidate count permits an ordinary finite union
even over exponentially many moduli. -/
theorem large_order_bound (m l : ℕ) (hml : m ≤ l)
    (hc₂ : c₂ ≤ 1 / 4) (hc₃ : c₃ ≤ 1 / 536870912) (hr : 0 ≤ r)
    (hp : 0 ≤ p) (hb : 0 ≤ b) (hsum : r + p + b = 1) :
    prob (m := m) (l := l) r p b (largeEvent r p b c₂ c₃) ≤
      Real.exp (-(1 / 4 * m)) := by
  let S := Icc 1024 ⌊Real.exp (c₂ * m)⌋₊
  have hw (x : Sample m l) : 0 ≤ weight r p b x :=
    prod_nonneg fun j _ => prod_nonneg fun i _ => (Sparse.symbol_law hr hp hb hsum).1 (x j i)
  have hcard : (S.card : ℝ) ≤ Real.exp (c₂ * m) := by
    have h : S.card ≤ ⌊Real.exp (c₂ * m)⌋₊ := by
      rw [show S = Icc 1024 ⌊Real.exp (c₂ * m)⌋₊ from rfl, Nat.card_Icc]
      omega
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (Real.exp_pos _).le)
  have hpow : (1 / 4 : ℝ) ^ m ≤ Real.exp (-(1 / 2 * m)) := by
    rw [← neg_mul, mul_comm, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num)
      (by linarith only [Real.add_one_le_exp (-(1 / 2 : ℝ))]) _
  calc
    _ ≤ ∑ q ∈ S, prob (m := m) (l := l) r p b (fixedEvent r p b c₃ q) :=
      prob_cover hw S (fixedEvent r p b c₃)
    _ ≤ ∑ _q ∈ S, (1 / 4 : ℝ) ^ m := sum_le_sum fun q hq =>
      fixed_order_bound m l hml (mem_Icc.mp hq).1 hc₃ hr hp hb hsum
    _ = (S.card : ℝ) * (1 / 4 : ℝ) ^ m := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (c₂ * m) * Real.exp (-(1 / 2 * m)) :=
      mul_le_mul hcard hpow (by positivity) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right hc₂ (Nat.cast_nonneg (α := ℝ) m)]

private theorem metric_cover {c₀ α : ℝ} (hc : c₂ ≤ c₀) (hα : 1048576 * c₃ ≤ α)
    (x : Sample m l) (hx : metricBad c₂ c₃ x) :
    modularBad r p b c₀ x ∨
      Sparse.boundedEvent ⌊α * m⌋₊ 1024 x ∨ largeEvent r p b c₂ c₃ x := by
  obtain ⟨hfull, q, hne, hq, hq', v, hprim, hkill, he⟩ := (metricBad_iff _ _ x).mp hx
  by_cases hsmall : q ≤ 1024
  · refine Or.inr (Or.inl ⟨q, hq, hsmall, v, hprim, hkill, Nat.le_floor ?_⟩)
    refine (support_le_energy hsmall v).trans ?_
    linarith only [he, mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg (α := ℝ) m)]
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hmax : Real.exp (-(c₀ * m)) ≤ 16 / (q : ℝ) := by
    rw [Real.exp_neg, ← one_div]
    have hqe := hq'.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg m)))
    exact (one_div_le_one_div_of_le hqpos hqe).trans
      (div_le_div_of_nonneg_right (by norm_num) hqpos.le)
  by_cases ha : 16 / (q : ℝ) < atom r p b q v
  · exact Or.inl ⟨hfull, q, by omega, v, hprim, hkill, max_lt ha (hmax.trans_lt ha)⟩
  · exact Or.inr (Or.inr ⟨q, mem_Icc.mpr ⟨by omega, Nat.le_floor hq'⟩,
      hne, v, he, le_of_not_gt ha, hkill⟩)

/-- The modular exception is charged once. No column is tested
conditionally on that exception or on the full-rank event. -/
theorem finite_metric_bound {c₀ α : ℝ} (m l : ℕ) (hml : m ≤ l)
    (hc : c₂ ≤ c₀) (hα : 1048576 * c₃ ≤ α)
    (hc₂ : c₂ ≤ 1 / 4) (hc₃ : c₃ ≤ 1 / 536870912)
    (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b) (hsum : r + p + b = 1) :
    prob (m := m) (l := l) r p b (metricBad c₂ c₃) ≤
    prob (m := m) (l := l) r p b (modularBad r p b c₀) +
    (prob (m := m) (l := l) r p b (Sparse.boundedEvent ⌊α * m⌋₊ 1024) +
      Real.exp (-(1 / 4 * m))) := by
  have hw (x : Sample m l) : 0 ≤ weight r p b x :=
    prod_nonneg fun j _ => prod_nonneg fun i _ => (Sparse.symbol_law hr hp hb hsum).1 (x j i)
  let rest (x : Sample m l) :=
    Sparse.boundedEvent ⌊α * m⌋₊ 1024 x ∨ largeEvent r p b c₂ c₃ x
  refine (prob_union hw (F := modularBad r p b c₀) (G := rest) (metric_cover hc hα)).trans ?_
  refine add_le_add le_rfl ?_
  refine (prob_union hw (E := rest) (F := Sparse.boundedEvent ⌊α * m⌋₊ 1024)
    (G := largeEvent r p b c₂ c₃) (fun _ h => h)).trans ?_
  exact add_le_add le_rfl (large_order_bound m l hml hc₂ hc₃ hr hp hb hsum)

end FiniteMath.Boundary.Metric
end
