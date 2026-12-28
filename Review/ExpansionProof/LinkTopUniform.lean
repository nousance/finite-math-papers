module

public import Review.ExpansionProof.LinkTop

@[expose] public section

/-! # Uniformity for the proportion of lazy equality cases

Within the positive parameter interval the actual set of maximizers
giving equality stays fixed. Thus the first correction is uniform down
to arbitrarily small positive parameters. At zero every space attains
the lazy bound.
-/

noncomputable section
namespace FiniteMath.Boundary.Links

open Finset Filter Topology Expansion
open scoped Classical

variable {m k : ℕ} {p q : ℝ}

theorem lazyTop_same (m k : ℕ) (hp : 0 < p) (hp' : p ≤ 1/32)
    (hq : 0 < q) (hq' : q ≤ 1/32) : lazyTop m k p = lazyTop m k q := by
  rw [lazyTop_eq m k hp hp', lazyTop_eq m k hq hq']

theorem lazyRest_same (m k : ℕ) (hp : 0 < p) (hp' : p ≤ 1/32)
    (hq : 0 < q) (hq' : q ≤ 1/32) : lazyRest m k p = lazyRest m k q := by
  rw [lazyRest_eq m k hp hp', lazyRest_eq m k hq hq']

theorem lazyTop_ratio_error (k : ℕ) (hp : 0 < p) (hp' : p ≤ 1/32) :
    Tendsto (fun m : ℕ => (m : ℝ) *
      (1 - ((lazyTop m k p).card : ℝ) / (Partition.family m k).card))
      atTop (𝓝 (2 * k * ((k : ℝ)-1) / 3)) := by
  refine (lazyRest_sharp_ratio k hp hp').congr' ?_
  have hn : 1 / (k.factorial : ℝ) ≠ 0 := by positivity
  filter_upwards [(family_limit k).eventually_ne hn] with m hm
  have hd : ((Partition.family m k).card : ℝ) ≠ 0 := fun h => hm (by rw [h, zero_div])
  have hc : ((lazyTop m k p).card : ℝ) + (lazyRest m k p).card =
      (Partition.family m k).card := by exact_mod_cast card_lazyTop_add_lazyRest m k p
  rw [← div_self hd, ← sub_div, ← eq_sub_iff_add_eq'.mpr hc, mul_div_assoc]

theorem lazyTop_ratio_uniform (k : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ p : ℝ, 0 < p → p ≤ 1/32 →
      |(m : ℝ) * (1 - ((lazyTop m k p).card : ℝ) / (Partition.family m k).card) -
        2 * k * ((k : ℝ)-1) / 3| < ε := by
  intro ε hε
  have h := lazyTop_ratio_error k (by norm_num : (0 : ℝ) < 1/32) le_rfl
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with m hm p hp hp'
  rw [lazyTop_same m k hp hp' (by norm_num : (0 : ℝ) < 1/32) le_rfl]
  simpa only [Real.dist_eq] using hm

theorem lazyRest_sharp_limit_vary (hk : 2 ≤ k) {P : ℕ → ℝ}
    (hp : ∀ᶠ m in atTop, 0 < P m ∧ P m ≤ 1/32) :
    Tendsto (fun m : ℕ => ((lazyRest m k (P m)).card : ℝ) / (m : ℝ)^(2*k-1))
      atTop (𝓝 (2 / (3 * ((k-2).factorial : ℝ)))) := by
  refine (lazyRest_sharp_limit hk (by norm_num : (0 : ℝ) < 1/32) le_rfl).congr' ?_
  filter_upwards [hp] with m hm
  rw [lazyRest_same m k hm.1 hm.2 (by norm_num : (0 : ℝ) < 1/32) le_rfl]

theorem lazyTop_limit_vary (k : ℕ) {P : ℕ → ℝ}
    (hp : ∀ᶠ m in atTop, 0 < P m ∧ P m ≤ 1/32) :
    Tendsto (fun m : ℕ => ((lazyTop m k (P m)).card : ℝ) / (m : ℝ)^(2*k))
      atTop (𝓝 (1 / (k.factorial : ℝ))) := by
  refine (lazyTop_limit k (by norm_num : (0 : ℝ) < 1/32) le_rfl).congr' ?_
  filter_upwards [hp] with m hm
  rw [lazyTop_same m k hm.1 hm.2 (by norm_num : (0 : ℝ) < 1/32) le_rfl]

theorem lazy_zero_mass (V : Core.Space m) : actual 1 0 0 V = 1 := by
  rw [actual, Fintype.sum_eq_single (0 : Word m)]
  · have hz : wordVec (0 : Word m) = 0 := by ext; simp [wordVec, vector, letter]
    simp [hz, colMass]
  · intro y hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    have hm : colMass 1 0 0 y = 0 := by
      refine prod_eq_zero (mem_univ i) ?_
      change y i ≠ 0 at hi
      generalize y i = a at hi ⊢
      fin_cases a <;> simp_all
    simp [hm]

theorem lazyTop_zero (m k : ℕ) : lazyTop m k 0 = Partition.family m k := by
  simp [lazyTop, lazy_zero_mass]

theorem lazyRest_zero (m k : ℕ) : lazyRest m k 0 = ∅ := by
  simp [lazyRest, lazy_zero_mass]

end FiniteMath.Boundary.Links
end
