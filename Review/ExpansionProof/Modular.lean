module

public import Review.ExpansionProof.Slice
public import Review.ExpansionMinimal.Solution
public import Review.ExpansionLayers.Solution
public import Review.ExpansionEntropy.Solution

@[expose] public section

/-! # Simultaneous modular concentration for a full-rank random matrix

There is one event for the existence of an offending row at *any* modulus.
Only the complementary divisor is counted directly. The other factor is
recovered in the trial bound, after exposure of a predetermined column set.
-/

noncomputable section
namespace FiniteMath.Boundary

open Finset Filter FiniteMath.Review.ExpansionIndex
open scoped Classical Real

variable {m l : ℕ}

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
  apply sum_le_sum
  intro x _
  by_cases hx : F x
  · by_cases he : E x <;> simp [hx, he, hμ x]
  · simp [hx]

private theorem parameter_bound :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 2 ∧ 2 * β * π ^ 2 ≤ 1 / 4 ∧
      2 * β * π ^ 2 * ((96 : ℝ) ^ 2 * 16) ≤ Real.log 2 := by
  have hπ := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
  have hlog := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  refine ⟨1 / 100000000, by norm_num, by norm_num, ?_, ?_⟩
  · linarith only [hπ]
  · linarith only [hπ, hlog]

/-- Uniform bound with one cutoff for the square and one-extra-column cases.
The event is the intersection with full row rank, under the original law. -/
theorem modular_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ l : ℕ, m ≤ l → l ≤ m+1 →
      ∀ r p b : ℝ, 0 ≤ r → 1/4 ≤ p → 1/4 ≤ b → r ≤ 3/5 → p ≤ 3/5 → b ≤ 3/5 →
        r+p+b = 1 →
        prob (m := m) (l := l) r p b (modularBad r p b c) ≤ Real.exp (-((1/16 : ℝ)*m)) := by
  obtain ⟨β, hβ, hβ', hs, hg⟩ := parameter_bound
  let δ := -Real.log (1 - β / 4)
  have hδ : 0 < δ := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  let c := min (1 / 64 : ℝ) (δ / 1024)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  let D := (L₀.factorial : ℝ) ^ (L₀ + 1)
  refine ⟨c, hc, ?_⟩
  filter_upwards [Entropy.eventually_trial_cost_add_le β c hβ hβ' hc (min_le_left _ _)
    (min_le_right _ _) D L₀] with m htrial
  intro l hml hlm r p b hr hp hb hr' hp' hb' hsum
  have hp₀ : 0 ≤ p := by linarith
  have hb₀ : 0 ≤ b := by linarith
  have hμ : ∀ x : Sample m l, 0 ≤ weight r p b x := by
    intro x
    exact prod_nonneg fun j _ =>
      (Sparse.iid_law (α := Fin m) _ (Sparse.symbol_law hr hp₀ hb₀ hsum)).1 (x j)
  rw [← neg_mul]
  refine (split_exception r p b (modularBad r p b c) (Sparse.sparseEvent L₀) hμ).trans ?_
  refine le_trans (add_le_add ?_ (Sparse.sparse_bound_polynomial m l L₀
    hr hp₀ hb₀ hr' hp' hb' hsum)) (htrial l hml hlm)
  refine Layers.layers_bound δ c m l hc hml hlm (weight r p b)
    (fun x => modularBad r p b c x ∧ ¬ Sparse.sparseEvent L₀ x) (levelEvent r p b β c) hμ
    (level_cover hr hp hb hsum hβ hβ' hs hg) ?_
  intro d hd _ k _ F _ u _
  exact slice_bound (u := u) l F hr hp₀ hb₀ hsum hβ.le (by linarith : β ≤ 1)
    (by unfold u; positivity) hd

#print axioms modular_bound

end FiniteMath.Boundary
end
