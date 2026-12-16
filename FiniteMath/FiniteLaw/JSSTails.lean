module

public import FiniteMath.FiniteLaw.JSSWeighted

@[expose] public section

/-!
# Two tails around the Fourier step

The first and final maps enter through their respective one-target-set
tail bounds. The middle graph is tested only through its spectrum.
-/

noncomputable section
namespace JSS.Weighted
open Finset
open scoped BigOperators Classical

variable {X Y Z H A B C : Type*}
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype H]
  [Fintype A] [Fintype B] [Fintype C]
  {μ : X → ℝ} {ν : Y → ℝ} {ξ : Z → ℝ}
  {V : A → X → H} {T : C → Z → H}
  {U ε ρ M : ℝ} {j : ℕ}

/-- The estimate from counting independent masks, at the threshold τ. -/
def Tail (j : ℕ) (τ : ℝ) (μ : X → ℝ) (V : A → X → H) : Prop :=
  ∀ D : H → Prop, pr (fun a => τ < hitMass μ (fun x => D (V a x))) ≤
    (2 * pr D / τ) ^ j

variable [AddCommGroup H]

/-- Bound the first density at all group elements. -/
theorem initial_tail (hU : 0 < U) (hV : Tail j (U / Fintype.card H) μ V) :
    pr (fun a => ∃ z, U < density μ (V a) z) ≤ Fintype.card H * (2 / U)^j := by
  apply Smooth.pr_union (fun a z => U < density μ (V a) z)
  intro z
  have hH : 0 < (Fintype.card H : ℝ) := by positivity
  refine le_trans ?_ (le_trans (hV (fun y => y = z)) ?_)
  · apply Smooth.pr_mono
    intro a he
    exact (div_lt_iff₀' hH).mpr he
  · rw [Smooth.pr_singleton]
    exact le_of_eq (congrArg (· ^ j) (by field_simp))

/-- Condition on a fixed density f from the first two blocks. -/
theorem final_tail (hξ : ∀ z, 0 ≤ ξ z) (hsum : ∑ z, ξ z = 1)
    (hU : 0 < U) (hε : 0 < ε) (hT : Tail j (ε / U) ξ T) (hM : M ≤ 1)
    {f : H → ℝ} (hsup : ∀ z, f z ≤ U) (hmoment : 𝔼 z, (f z - M) ^ 2 ≤ ρ ^ 2 * U) :
    pr (fun c => ∃ z, 1 + 2 * ε < smear ξ (T c) f z) ≤
      Fintype.card H * (2 * ρ ^ 2 * U ^ 2 / ε ^ 3) ^ j := by
  apply Smooth.pr_union (fun c z => 1 + 2 * ε < smear ξ (T c) f z)
  intro z
  let D := fun y => 1 + ε < f (z - y)
  have hτ := div_pos hε hU
  refine le_trans ?_ (le_trans (hT D) ?_)
  · exact Smooth.pr_mono fun c => many_hits hξ hsum hsup hU hε (T c) z
  · apply pow_le_pow_left₀
      (div_nonneg (mul_nonneg (by norm_num) (Smooth.pr_nonneg _)) hτ.le)
    calc
      _ ≤ 2 * (ρ ^ 2 * U / ε ^ 2) / (ε / U) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (few_targets hM hε z hmoment) (by norm_num)) hτ.le
      _ = _ := by field_simp

/-- The first law μ is a subprobability. The two subsequent mask laws
are probabilities and need not agree. The quiet event involves B alone. -/
theorem three_block [Nonempty A] [Nonempty B] [Nonempty C]
    (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x ≤ 1)
    (hν : ∀ y, 0 ≤ ν y) (hsumν : ∑ y, ν y = 1)
    (hξ : ∀ z, 0 ≤ ξ z) (hsumξ : ∑ z, ξ z = 1)
    (hU : 0 < U) (hε : 0 < ε) (hV : Tail j (U / Fintype.card H) μ V)
    (hT : Tail j (ε / U) ξ T) (W : B → Y → H) (quiet : B → Prop)
    (hq : ∀ b, quiet b → ∀ ψ : AddChar H ℂ, ψ ≠ 0 → ‖∑ y, (ν y : ℂ) * ψ (W b y)‖ ≤ ρ) :
    pr (fun t : A × B × C => quiet t.2.1 ∧
      ∃ z, 1 + 2 * ε < smear ξ (T t.2.2) (smear ν (W t.2.1) (density μ (V t.1))) z) ≤
      Fintype.card H * ((2 / U) ^ j + (2 * ρ ^ 2 * U ^ 2 / ε ^ 3) ^ j) := by
  let big := fun a => ∃ z, U < density μ (V a) z
  let R := (Fintype.card H : ℝ) * (2 * ρ ^ 2 * U ^ 2 / ε ^ 3) ^ j
  have hR : 0 ≤ R := by unfold R; positivity
  rw [Smooth.pr_prod, mul_add]
  refine le_trans (b := pr big + R) ?_ (add_le_add_left (initial_tail hU hV) R)
  rw [pr, ← Fintype.expect_const (ι := A) R, ← expect_add_distrib]
  apply expect_le_expect
  intro a _
  by_cases ha : big a
  · rw [flag, ite_eq_left ha]
    exact (Smooth.pr_le_one _).trans (le_add_of_nonneg_right hR)
  rw [flag, ite_eq_right ha, zero_add, Smooth.pr_prod]
  apply expect_le univ_nonempty
  intro b _
  by_cases hb : quiet b
  · have hsup : ∀ z, density μ (V a) z ≤ U :=
      fun z => le_of_not_gt fun hz => ha ⟨z, hz⟩
    have hm := middle_moment hsumν (hq b hb) (density_mean μ (V a))
      (density_moment hμ hmass hU (V a) hsup)
    refine le_trans ?_ (final_tail hξ hsumξ hU hε hT hmass
      (smear_le hν hsumν (W b) hsup) hm)
    exact Smooth.pr_mono fun _ h => h.2
  · simp only [pr, hb, false_and, flag, ite_false, expect_const_zero]
    exact hR

end JSS.Weighted
