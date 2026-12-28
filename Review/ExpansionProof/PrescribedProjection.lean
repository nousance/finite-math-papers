module

public import Review.ExpansionProof.PrescribedDefs
public import Review.ExpansionProof.TwoSideInduction

@[expose] public section

/-!
# All-center atom bounds with a common cutoff for all exponential slacks

Pad the output with additional random columns. The prescribed target is
pulled back by projection, so the added columns impose no constraints.
Only the target dimension increases. This works also for more input than
output coordinates, without spending any of the support cutoff.
-/

noncomputable section
namespace FiniteMath.Boundary.Prescribed

open Filter Module
open scoped Classical

variable {m l n k K s s' : ℕ} {ρ δ d d' e e' T z : ℝ}

private theorem project_surjective (hl : l ≤ n) :
    Function.Surjective (projectOutput (Fin.castLE hl)) := by
  intro u
  refine ⟨WithLp.toLp 2 (Function.extend (Fin.castLE hl) (fun i => u i) 0), ?_⟩
  ext i
  exact (Fin.castLE_injective hl).extend_apply _ _ i

private theorem target_dimension (hl : l ≤ n)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin l))) :
    finrank ℝ (LinearMap.ker (V.mkQ.comp (projectOutput (Fin.castLE hl)))) + l =
      finrank ℝ V + n := by
  let f := V.mkQ.comp (projectOutput (Fin.castLE hl))
  have hsurj : Function.Surjective f := V.mkQ_surjective.comp (project_surjective hl)
  have h := f.finrank_range_add_finrank_ker
  have hV := V.finrank_quotient_add_finrank
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_euclideanSpace,
    Fintype.card_fin] at h
  rw [finrank_euclideanSpace, Fintype.card_fin] at hV
  change finrank ℝ (LinearMap.ker f) + l = _
  omega

/-- Marginalize the added columns, simultaneously weakening the threshold,
the support exclusion, the exceptional error and the target dimension. -/
theorem AtomBound.pad (h : AtomBound ρ δ d e s m n K)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    (hl : l ≤ n) (hk : k + n ≤ K + l) (hs : s ≤ s') (hd : d ≤ d') (he : e ≤ e') :
    AtomBound ρ δ d' e' s' m l k := by
  intro V hV
  let f := V.mkQ.comp (projectOutput (Fin.castLE hl))
  have hf : finrank ℝ (LinearMap.ker f) ≤ K := by
    have heq : finrank ℝ (LinearMap.ker f) + l = finrank ℝ V + n := target_dimension hl V
    omega
  rw [← prob_subSample (pos_neg_sum ρ δ) (Function.injective_id (α := Fin m))
    (Fin.castLE_injective hl) (twoProjected ρ δ d' s' V)]
  refine le_trans ?_ ((h _ hf).trans he)
  apply prob_mono hρ (pos_nonneg hρ' hδ) (neg_nonneg hρ' hδ)
  rintro x ⟨u, hu, hsupport, hfit, y, hy⟩
  refine ⟨u, hu, hs.trans_lt hsupport, ?_, y, hd.trans_lt hy⟩
  exact Submodule.Quotient.mk_eq_zero V |>.mpr hfit

/-- The support cutoff is uniform in the atom base and all bounded shifts.
Choose the head parameters before β and then pad both output lengths to
n = t+J. The number of added unconstrained coordinates is at most 2J. -/
theorem uniform_atoms (hT : 0 ≤ T) (hz : 0 < z) (hz' : z ≤ 1) :
    ∃ s : ℕ, 2 ≤ s ∧ ∀ β : ℝ, 1/2 < β → β < 1 →
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ ∀ J : ℕ, ∀ᶠ t : ℕ in atTop,
    ∀ m l k : ℕ, m ≤ t+J → t ≤ m+J → l ≤ t+J → t ≤ l+J → k ≤ J →
    ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ 1/2 → (t : ℝ)*δ^2 ≤ T →
      AtomBound ρ δ (β^t) (z^t) s m l k := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hz (by norm_num : (7/8 : ℝ) < 1)
  obtain ⟨ξ, hξ, hξ'⟩ := exists_between (by positivity : 0 < (7/8 : ℝ)^j)
  obtain ⟨H, hH⟩ :=
    TwoSide.exists_uniform_head_bound localization_target (by positivity : 0 ≤ 2*T) hξ
  refine ⟨max 2 (j*H), le_max_left _ _, ?_⟩
  intro β hβ hβ'
  obtain ⟨w, hw, hw', hhead⟩ := hH β hβ hβ'
  refine ⟨w, hw, hw', fun J => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (TwoSide.projected_depth hw' hhead hξ j hξ' (2*J) (3*J))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop J]
    with t ht hJ m l k hm hm' hl hl' hk ρ δ hρ hρ' hδ hb
  have hb' : ((t+J : ℕ) : ℝ) * δ^2 ≤ 2*T := by
    have hg : ((t+J : ℕ) : ℝ) ≤ 2*t := by exact_mod_cast (show t+J ≤ 2*t by omega)
    exact (mul_le_mul_of_nonneg_right hg (sq_nonneg δ)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb (by norm_num))
  have h : AtomBound ρ δ (β^(t+J)) (((7/8 : ℝ)^j)^(t+J)) (j*H) m (t+J) (3*J) :=
    hN (t+J) (by omega) m hm (by omega) ρ δ hρ hρ' hδ hb'
  exact h.pad hρ (hρ'.trans hw') hδ hl (by omega) (le_max_right _ _)
    (pow_le_pow_of_le_one (by linarith) hβ'.le (by omega))
    ((pow_le_pow_left₀ (by positivity) hj.le _).trans
      (pow_le_pow_of_le_one hz.le hz' (by omega)))

end FiniteMath.Boundary.Prescribed
end
