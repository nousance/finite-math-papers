module

public import Review.ExpansionProof.Slice
public import Review.ExpansionProof.MetricProbability
public import Review.ExpansionMinimal.Solution
public import Review.ExpansionLayers.Solution
public import Review.ExpansionEntropy.Solution
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! # Lemma 4 and the separation (5.1) at named constants

The argument is the one for the existence statement, with the auxiliary density
2^(-24) and the modular exponent 2^(-36) in place of unnamed constants. -/

noncomputable section
namespace FiniteMath.Boundary.Explicit

open Finset Filter FiniteMath.Review.ExpansionIndex
open scoped Classical Real

variable {m l : ℕ}

/-- The modular exponent of Lemma 4. -/
def c₀ : ℝ := 1 / 2 ^ 36

/-- The bound on the logarithm of the order in (5.1). -/
def c₂ : ℝ := 1 / 2 ^ 40

/-- The separation constant in (5.1). -/
def c₃ : ℝ := 1 / 2 ^ 30

def β : ℝ := 1 / 2 ^ 24

private def L₀ : ℕ := ⌈2 * π ^ 2 * ((96 : ℝ) ^ 2 * 16)⌉₊

private def levelEvent (r p b β c : ℝ) (d k : ℕ) (F : Finset (Fin m)) (x : Sample m l) : Prop :=
  ∃ w, sliceWitness r p b β (Minimal.level (Real.exp (-(c*m))) k) d F x w

private theorem level_cover {r p b β c : ℝ}
    (hr : 0 ≤ r) (hp : 1 / 4 ≤ p) (hb : 1 / 4 ≤ b) (hsum : r + p + b = 1)
    (hβ : 0 < β) (hβ' : β ≤ 1 / 2) (hcsmall : 2 * β * π ^ 2 ≤ 1 / 4)
    (hclog : 2 * β * π ^ 2 * ((96 : ℝ) ^ 2 * 16) ≤ Real.log 2)
    (x : Sample m l) (hx : modularBad r p b c x ∧ ¬Sparse.sparseEvent L₀ x) :
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) < 16 / Real.exp (-(c*m)) ∧
      ∃ k ∈ range (⌊(c * m) / Real.log (3 / 2)⌋₊ + 1),
      ∃ F : Finset (Fin m), (F.card : ℝ) * (-Real.log (1 - β / 4)) ≤ c * m ∧
        levelEvent r p b β c d k F x := by
  obtain ⟨⟨hrank, q, hq, v, hv, hkill, hbad⟩, hns⟩ := hx
  have hμ := Sparse.iid_law (α := Fin m) _
    (Sparse.symbol_law hr (by linarith : 0 ≤ p) (by linarith : 0 ≤ b) hsum)
  obtain ⟨d, t, k, hk, hd, ht, hcop, ho, hpr, hann, hcomp, hdb, hlo, hhi⟩ :=
    Minimal.exists_reduced_witness (μ := colMass r p b) (x := vector) (v := v)
      (q := q) (A := mat x) (α := Real.exp (-(c*m))) hμ.1 hμ.2.le
      (by omega) hv hkill (Real.exp_pos _) hbad
  have : NeZero (d * t) := ⟨(lt_trans Nat.zero_lt_one ho.1).ne'⟩
  obtain ⟨hm, he⟩ := max_lt_iff.mp ho.2.2.1
  obtain ⟨F, hF, hfit⟩ := Auxiliary.choose_positions (q := d*t) (mat x) v hpr hann
    (Sparse.support_gt_of_not_sparse x hrank hns (d*t)) hr hp hb hsum hβ hβ'
    hcsmall hclog hm he.le
  refine ⟨d, hd, hdb, k, ?_, F, hF, ⟨t,v⟩, hrank, hcop, ht, hpr, hann, hcomp, hhi.le, ?_⟩
  · simpa only [Minimal.levelIndices, one_div, ← Real.exp_neg, neg_neg, Real.log_exp] using hk
  · have hnonneg : 0 ≤ Minimal.level (Real.exp (-(c*m))) k := by
      unfold Minimal.level
      positivity
    exact le_trans (pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hnonneg)
      (mul_le_mul_of_nonneg_left hlo (by norm_num)) _) hfit

private theorem split_exception (r p b : ℝ)
    (E F : Sample m l → Prop) (hμ : ∀ x : Sample m l, 0 ≤ weight r p b x) :
    prob r p b E ≤ prob r p b (fun x => E x ∧ ¬ F x) + prob r p b F := by
  unfold prob
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : F x
  · by_cases he : E x <;> simp [hx, he, hμ x]
  · simp [hx]

/-- The two restrictions on the auxiliary density at the value 2^(-24). -/
theorem density_bounds : 2 * β * π ^ 2 ≤ 1 / 4 ∧
    2 * β * π ^ 2 * ((96 : ℝ) ^ 2 * 16) ≤ Real.log 2 := by
  have hπ := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
  have hlog := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  unfold β
  constructor
  · linarith only [hπ]
  · linarith only [hπ, hlog]

/-- The proportion of free indices is at most 1/1024. -/
theorem free_proportion : c₀ ≤ -Real.log (1 - β / 4) / 1024 := by
  have h := Real.log_le_sub_one_of_pos (by unfold β; norm_num : (0 : ℝ) < 1 - β / 4)
  unfold c₀
  unfold β at *
  linarith only [h]

/-- Lemma 4 with exponent 2^(-36). -/
theorem modular_bound :
    ∀ᶠ m : ℕ in atTop, ∀ l : ℕ, m ≤ l → l ≤ m+1 →
      ∀ r p b : ℝ, 0 ≤ r → 1/4 ≤ p → 1/4 ≤ b → r ≤ 3/5 → p ≤ 3/5 → b ≤ 3/5 →
        r+p+b = 1 →
        prob (m := m) (l := l) r p b (modularBad r p b c₀) ≤ Real.exp (-((1/16 : ℝ)*m)) := by
  obtain ⟨hs, hg⟩ := density_bounds
  have hβ : 0 < β := by unfold β; norm_num
  have hβ' : β ≤ 1/2 := by unfold β; norm_num
  let δ := -Real.log (1 - β / 4)
  have hc : 0 < c₀ := by unfold c₀; norm_num
  let D := (L₀.factorial : ℝ) ^ (L₀ + 1)
  filter_upwards [Entropy.eventually_trial_cost_add_le β c₀ hβ hβ' hc
    (by unfold c₀; norm_num) free_proportion D L₀] with m htrial
  intro l hml hlm r p b hr hp hb hr' hp' hb' hsum
  have hp₀ : 0 ≤ p := by linarith
  have hb₀ : 0 ≤ b := by linarith
  have hμ : ∀ x : Sample m l, 0 ≤ weight r p b x := by
    intro x
    exact prod_nonneg fun j _ =>
      (Sparse.iid_law (α := Fin m) _ (Sparse.symbol_law hr hp₀ hb₀ hsum)).1 (x j)
  rw [← neg_mul]
  refine (split_exception r p b (modularBad r p b c₀) (Sparse.sparseEvent L₀) hμ).trans ?_
  refine le_trans (add_le_add ?_ (Sparse.sparse_bound_polynomial m l L₀
    hr hp₀ hb₀ hr' hp' hb' hsum)) (htrial l hml hlm)
  refine Layers.layers_bound δ c₀ m l hc hml hlm (weight r p b)
    (fun x => modularBad r p b c₀ x ∧ ¬ Sparse.sparseEvent L₀ x) (levelEvent r p b β c₀) hμ
    (level_cover hr hp hb hsum hβ hβ' hs hg) ?_
  intro d hd _ k _ F _ u _
  exact slice_bound (u := u) l F hr hp₀ hb₀ hsum hβ.le (by linarith : β ≤ 1)
    (by unfold u; positivity) hd

/-- A support fraction of 2^(-10) for the orders at most 1024. -/
private theorem bounded_order :
    ∀ᶠ m : ℕ in atTop, ∀ r p b : ℝ,
      0 ≤ r → 0 ≤ p → 0 ≤ b → r ≤ 3 / 5 → p ≤ 3 / 5 → b ≤ 3 / 5 → r + p + b = 1 →
      prob (m := m) (l := m+1) r p b (Sparse.boundedEvent ⌊(1/1024 : ℝ) * m⌋₊ 1024) ≤
        Real.exp (-(1 / 8 : ℝ) * m) := by
  have h2 : Real.log 2 < 7/10 := Real.log_two_lt_d9.trans (by norm_num)
  have h₁ : Real.log 1024 = 10 * Real.log 2 := by
    rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; norm_num
  have h₂ : Real.log (4 * (1024 : ℕ)) = 12 * Real.log 2 := by
    rw [show (4 * (1024 : ℕ) : ℝ) = 2 ^ 12 by norm_num, Real.log_pow]; norm_num
  have h₃ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop 1024] with m hm r p b hr hp hb hr' hp' hb' hsum
  have hm' : (1024 : ℝ) ≤ m := by exact_mod_cast hm
  have hf : (⌊(1/1024 : ℝ) * m⌋₊ : ℝ) ≤ (1/1024 : ℝ) * m := Nat.floor_le (by positivity)
  refine Sparse.bounded_order_exp m (m+1) _ 1024 (Nat.le_succ m) ?_ (by norm_num) ?_
    hr hp hb hr' hp' hb' hsum
  · exact Nat.floor_le_of_le (by linarith)
  · rw [h₂]
    push_cast
    rw [h₁]
    nlinarith [mul_le_mul_of_nonneg_right hf h₃.le]

/-- The separation (5.1) with c₂ = 2^(-40) and c₃ = 2^(-30). -/
theorem metric_bound :
    ∀ᶠ m : ℕ in atTop, ∀ r p b : ℝ,
      0 ≤ r → 1 / 4 ≤ p → 1 / 4 ≤ b → r ≤ 3 / 5 → p ≤ 3 / 5 → b ≤ 3 / 5 → r + p + b = 1 →
      prob (m := m) (l := m + 1) r p b (metricBad c₂ c₃) ≤ Real.exp (-((1/32 : ℝ) * m)) := by
  filter_upwards [modular_bound, bounded_order, eventually_ge_atTop 64] with m hbad hs hm
  intro r p b hr hp hb hr' hp' hb' hsum
  have hp₀ : 0 ≤ p := le_trans (by norm_num) hp
  have hb₀ : 0 ≤ b := le_trans (by norm_num) hb
  refine (Metric.finite_metric_bound (c₀ := c₀) (α := 1/1024) m (m + 1) (Nat.le_succ m)
    (by unfold c₂ c₀; norm_num) (by unfold c₃; norm_num) (by unfold c₂; norm_num)
    (by unfold c₃; norm_num) hr hp₀ hb₀ hsum).trans ?_
  have h₁ := hbad (m+1) (Nat.le_succ m) le_rfl r p b hr hp hb hr' hp' hb' hsum
  have h₂ := hs r p b hr hp₀ hb₀ hr' hp' hb' hsum
  have hm' : (64 : ℝ) ≤ m := by exact_mod_cast hm
  have h₃ : Real.exp (-(1 / 8 : ℝ) * m) ≤ Real.exp (-((1/16 : ℝ) * m)) :=
    Real.exp_le_exp.mpr (by linarith)
  have h₄ : Real.exp (-(1 / 4 * (m : ℝ))) ≤ Real.exp (-((1/16 : ℝ) * m)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hfac : 3 ≤ Real.exp ((1/32 : ℝ) * m) := by
    linarith only [hm', Real.add_one_le_exp ((1/32 : ℝ) * m)]
  calc
    _ ≤ 3 * Real.exp (-((1/16 : ℝ) * m)) := by linarith only [h₁, h₂, h₃, h₄]
    _ ≤ Real.exp ((1/32 : ℝ) * m) * Real.exp (-((1/16 : ℝ) * m)) :=
      mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end FiniteMath.Boundary.Explicit
end
