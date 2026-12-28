module

public import FiniteMath.LazyWalk.LazyRational
public import FiniteMath.LazyWalk.LazyPairs

@[expose] public section

/-!
# The optimal relative concentration factor

The cutoff k₀ can be fixed arbitrarily. The error bound for the linear
approximation is independent of that cutoff, which may even vary with p.
-/

noncomputable section
namespace LazyWalk

open Set Filter
open scoped Topology

variable {p : ℝ}

/-- Infimum of nonnegative comparison bases over all finite rational matrices
of rank at least k₀. The least-element assertion below is on [0,1/32]. -/
def optimal (p : ℝ) (k₀ : ℕ) : ℝ := sInf {γ : ℝ | Admits p γ k₀}

theorem optimal_isLeast (hp : 0 ≤ p) (hle : p ≤ 1 / 32) (k₀ : ℕ) :
    IsLeast {γ : ℝ | Admits p γ k₀} (optimal p k₀) := by
  let S := {γ : ℝ | Admits p γ k₀}
  have hne : S.Nonempty := ⟨upper p, upper_admits hp hle k₀⟩
  have hbd : BddBelow S := ⟨0, fun _ h => h.1⟩
  have hcl : optimal p k₀ ∈ closure S := csInf_mem_closure hne hbd
  refine ⟨⟨le_csInf hne (fun _ h => h.1), ?_⟩, fun _ h => csInf_le hbd h⟩
  intro I N _ _ A b hk
  have hs : S ⊆ {γ : ℝ | signMass A b ≤ γ ^ A.rank * lazyMass p A} :=
    fun _ h => h.2 A b hk
  exact closure_minimal hs
    (isClosed_le continuous_const ((continuous_pow A.rank).mul continuous_const)) hcl

/-- Two-sided bounds including the repeated-pair obstruction. -/
theorem optimal_bounds (hp : 0 ≤ p) (hle : p ≤ 1 / 32) (k₀ : ℕ) :
    1 / (2 * (1 - 4*p + 6*p^2)) ≤ optimal p k₀ ∧
    optimal p k₀ ≤ 1 / (2 * (1 - 2*p)^2) := by
  have h := optimal_isLeast hp hle k₀
  exact ⟨pair_lower h.1, h.2 (upper_admits hp hle k₀)⟩

/-- An explicit bound on the entire quadratic remainder. -/
theorem optimal_error (hp : 0 ≤ p) (hle : p ≤ 1 / 32) (k₀ : ℕ) :
    0 ≤ optimal p k₀ - (1/2 + 2*p) ∧ optimal p k₀ - (1/2 + 2*p) ≤ 8*p^2 := by
  obtain ⟨hl, hu⟩ := optimal_bounds hp hle k₀
  constructor
  · apply sub_nonneg.mpr
    refine le_trans ?_ hl
    rw [le_div_iff₀ (by nlinarith : 0 < 2 * (1 - 4*p + 6*p^2))]
    nlinarith [mul_nonneg (sq_nonneg p) (show 0 ≤ 10 - 24*p by linarith)]
  · apply sub_le_iff_le_add.mpr
    refine hu.trans ?_
    have h : 0 < 1 - 2*p := by linarith
    rw [div_le_iff₀ (by positivity : 0 < 2 * (1 - 2*p)^2)]
    nlinarith [mul_nonneg (sq_nonneg p)
      (show 0 ≤ 4 - 48*p + 64*p^2 by nlinarith [sq_nonneg p])]

@[simp] theorem optimal_zero (k₀ : ℕ) : optimal 0 k₀ = 1 / 2 := by
  obtain ⟨hl, hu⟩ := optimal_error (p := 0) le_rfl (by norm_num) k₀
  linarith

/-- Right difference quotient, even for a varying rank cutoff. -/
theorem optimal_slope (cutoff : ℝ → ℕ) :
    Tendsto (fun p => (optimal p (cutoff p) - 1 / 2) / p) (𝓝[>] 0) (𝓝 2) := by
  have hI : Ioc (0 : ℝ) (1 / 32) ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT (by norm_num)
  have htop : Tendsto (fun p : ℝ => 2 + 8*p) (𝓝[>] 0) (𝓝 2) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have hcont : Continuous (fun p : ℝ => 2 + 8*p) :=
      continuous_const.add (continuous_const.mul continuous_id)
    simpa only [mul_zero, add_zero] using hcont.tendsto 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [hI] with x hx
    rw [le_div_iff₀ hx.1]
    linarith [(optimal_error hx.1.le hx.2 (cutoff x)).1]
  · filter_upwards [hI] with x hx
    rw [div_le_iff₀ hx.1]
    linarith [(optimal_error hx.1.le hx.2 (cutoff x)).2]

end LazyWalk
