module

public import Review.ExpansionProof.TwoSideBridge
public import Review.ExpansionProof.TwoSideRates
public import Review.ExpansionProof.CompressDefs
public import Review.ExpansionProof.LawExposure

@[expose] public section

/-!
# A common atom threshold throughout the exposure of bounded sets of rows

A relation with a large atom either violates the simultaneous estimate on
incompressible vectors or has the bounded-row event supplied by localization.
The target and the dimension gap can grow between exposures.
-/

noncomputable section
namespace FiniteMath.Boundary.TwoSide

open Finset Filter FiniteMath.Review
open scoped Classical

variable {m n : ℕ} {T β ξ ρ δ d : ℝ}

/-- Scaling a normal does not change the fresh atom at zero. -/
private theorem atom_zero_smul (ρ δ : ℝ) (u : Fin n → ℝ) {c : ℝ} (hc : c ≠ 0) :
    ExpansionInput.freshAtom ρ δ (c • u) 0 = ExpansionInput.freshAtom ρ δ u 0 := by
  rw [← Input_atom, ← Input_atom]
  refine sum_congr rfl fun y _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_sum, mul_eq_zero, hc,
    false_or]

/-- The square test is a special case of the unit-vector formulation. -/
theorem bad_projected {x : Sample n n} {s : ℕ} (h : twoBad ρ δ d s x) :
    twoProjected ρ δ d s ⊥ x := by
  obtain ⟨u, hn, hs, ha⟩ := h
  have hu : u ≠ 0 := by
    intro e
    simp [twoSupport, e] at hs
  have hp : 0 < ∑ i, u i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ i, sq_pos_of_ne_zero hi⟩
  let c := (Real.sqrt (∑ i, u i ^ 2))⁻¹
  have hc : c ≠ 0 := (inv_pos.mpr (Real.sqrt_pos.mpr hp)).ne'
  refine ⟨c • u, ?_, ?_, ?_, 0, ?_⟩
  · simp only [c, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hp.le,
      ← mul_sum, inv_mul_cancel₀ hp.ne']
  · simpa [twoSupport, hc] using hs
  · have hcn : normal x (c • u) := by
      rw [normal_iff_vecMul_eq_zero, Matrix.smul_vecMul, (normal_iff_vecMul_eq_zero x u).mp hn,
        smul_zero]
    rw [Submodule.mem_bot]
    ext j
    exact hcn j
  · rwa [atom_zero_smul ρ δ u hc]

/-- Outside a small exception a large atom implies a necessary event on
at most H rows. Its predicate is invariant under changing all other entries. -/
def HeadBound (T β ξ w : ℝ) (H : ℕ) : Prop :=
  ∀ J k : ℕ, ∀ᶠ n : ℕ in atTop,
  ∀ m : ℕ, m ≤ n → n ≤ m+J →
  ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ 1/2 → (n : ℝ) * δ^2 ≤ T →
  ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ V ≤ k →
  ∃ E : Finset (Fin m) → Sample m n → Prop,
    (∀ I, I.card ≤ H → prob ρ (pos ρ δ) (neg ρ δ) (E I) ≤ (3/4 : ℝ)^m ∧
      ∀ x y : Sample m n, (∀ j i, i ∈ I → x j i = y j i) → E I x → E I y) ∧
    ∀ s : ℕ, prob ρ (pos ρ δ) (neg ρ δ)
      (fun x => twoProjected ρ δ (β^n) s V x ∧ ¬∃ I, I.card ≤ H ∧ E I x) ≤ 2 * ξ^m

/-- The head size can be fixed before choosing any atom base β above
one half. This order of quantifiers keeps the projected support cutoff
uniform when taking the limit of the exponential bases. -/
theorem exists_uniform_head_bound (hLoc : LocalizationTarget) (hT : 0 ≤ T)
    (hξ : 0 < ξ) :
    ∃ H : ℕ, ∀ β : ℝ, 1/2 < β → β < 1 →
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ HeadBound T β ξ w H := by
  obtain ⟨α, ν, H, hα, hα', hν, hν', hL⟩ := hLoc T (3/4) ξ hT (by norm_num) hξ
  refine ⟨H, ?_⟩
  intro β hβ hβ'
  obtain ⟨θ, hθ, hθβ⟩ := exists_between hβ
  have hθ₀ : 0 < θ := by linarith
  obtain ⟨w, hw, hw', hP⟩ :=
    two_projected_atoms hα hα' hν hν' (sub_pos.mpr hθ)
  refine ⟨min w (1/4), lt_min hw (by norm_num), (min_le_right _ _).trans (by norm_num), ?_⟩
  intro J k
  obtain ⟨N, hN⟩ := hL J k
  obtain ⟨M, _, hM⟩ := hP T hT J k ξ hξ
  filter_upwards [eventually_ge_atTop (N+J), eventually_ge_atTop (M+J),
    eventually_threshold hθ₀ (hθβ.trans hβ').le hθβ J] with n hn hm hth m hmn hnm
    ρ δ hρ hρ' hδ hb V hV
  have hρw := hρ'.trans (min_le_left _ _)
  have hρ₄ := hρ'.trans (min_le_right _ _)
  have hρ₁ : ρ ≤ 1 := by linarith
  have hmb : (m : ℝ) * δ^2 ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) (sq_nonneg _)).trans hb
  obtain ⟨E, hE, hC⟩ :=
    hN m n (by omega) (by omega) hnm ρ δ hρ hρ₄ hδ hmb V hV
  have hA := hM m n (by omega) (by omega) ρ δ hρ hρw hδ hmb V hV
  refine ⟨E, hE, fun s => ?_⟩
  let C := fun x : Sample m n => Compressible α ν V x ∧ ¬∃ I, I.card ≤ H ∧ E I x
  let A := fun x : Sample m n =>
    ExpansionProjection.bad ρ δ α ν (θ - 1/2) V (optBlock n m (transpose x))
  have hp := pos_nonneg hρ₁ hδ
  have hq := neg_nonneg hρ₁ hδ
  refine (prob_mono hρ hp hq (F := fun x => C x ∨ A x) ?_).trans
    ((prob_or_le hρ hp hq C A).trans ((add_le_add hC hA).trans_eq (two_mul _).symm))
  rintro x ⟨⟨u, hu, _, hfit, z, hz⟩, hzero⟩
  by_cases hi : ExpansionProjection.incompressible α ν u
  · right
    refine ⟨u, hi, ?_, z, ?_⟩
    · change WithLp.toLp 2 (fun j => ExpansionProjection.linear u (optWord m (x j))) ∈ V
      simpa only [Projection_linear] using hfit
    · rw [ExpansionProjection.atom_eq, show 1/2 + (θ - 1/2) = θ by ring]
      exact (hth m hnm).trans_lt hz
  · exact Or.inl ⟨⟨u, hu, hi, hfit⟩, hzero⟩

/-- The strict slack between θ and β leaves the common threshold βⁿ
valid at every bounded shift of the input length. -/
theorem exists_head_bound (hLoc : LocalizationTarget) (hT : 0 ≤ T)
    (hβ : 1/2 < β) (hβ' : β < 1) (hξ : 0 < ξ) :
    ∃ w : ℝ, ∃ H : ℕ, 0 < w ∧ w ≤ 1 ∧ HeadBound T β ξ w H := by
  obtain ⟨H, hH⟩ := exists_uniform_head_bound hLoc hT hξ
  obtain ⟨w, hw⟩ := hH β hβ hβ'
  exact ⟨w, H, hw⟩

end FiniteMath.Boundary.TwoSide
end
