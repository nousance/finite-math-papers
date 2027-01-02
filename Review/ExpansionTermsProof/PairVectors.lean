module

public import Review.ExpansionSuppProof.CoreShapes

@[expose] public section

/-! # The vectors (u+v, u+v, -u, -u, -v, -v) -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Terms

open Module Finset Supp Core
open scoped Classical

abbrev Pattern (K : Submodule ℝ (Fin 6 → ℝ)) (σ : Equiv.Perm (Fin 6)) (b : Fin 6 → Bool) : Prop :=
  ∀ w : Fin 6 → ℝ, w ∈ K ↔
    ∃ u v : ℝ, ∀ i, w (σ i) = sign (b i) * ![u + v, u + v, -u, -u, -v, -v] i

def partner : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]

theorem partner_spec : Matching partner := by unfold Matching partner; decide

theorem perp_pattern {K : Submodule ℝ (Fin 6 → ℝ)} {σ : Equiv.Perm (Fin 6)} {b : Fin 6 → Bool}
    (h : Pattern K σ b) {f : Fin 6 → Fin 6} {c : Fin 6 → Bool} (hf : ∀ i, f (σ i) = σ (partner i))
    (hc : ∀ i, c (σ i) = b i) : perp K = pairSpace f c := by
  ext x
  rw [mem_perp, mem_pairSpace]
  have key (u v : ℝ) (w : Fin 6 → ℝ)
      (hw : ∀ i, w (σ i) = sign (b i) * ![u + v, u + v, -u, -u, -v, -v] i) :
      ∑ i, w i * x i = (u + v) * (sign (b 0) * x (σ 0) + sign (b 1) * x (σ 1)) -
        u * (sign (b 2) * x (σ 2) + sign (b 3) * x (σ 3)) -
        v * (sign (b 4) * x (σ 4) + sign (b 5) * x (σ 5)) := by
    rw [← Equiv.sum_comp σ, Fin.sum_univ_six]
    simp only [hw]
    simp
    ring
  constructor
  · intro hx
    have h' (u v : ℝ) := by
      let w : Fin 6 → ℝ := fun i => sign (b (σ.symm i)) * ![u + v, u + v, -u, -u, -v, -v] (σ.symm i)
      have hw : ∀ i, w (σ i) = sign (b i) * ![u + v, u + v, -u, -u, -v, -v] i := fun i => by
        simp only [w, Equiv.symm_apply_apply]
      exact (key u v w hw).symm.trans (hx w ((h w).mpr ⟨u, v, hw⟩))
    have h1 := h' 1 0
    have h2 := h' 0 1
    intro i j
    obtain ⟨i, rfl⟩ := σ.surjective i
    obtain ⟨j, rfl⟩ := σ.surjective j
    rw [hf, hf, hc, hc, hc, hc]
    fin_cases i <;> fin_cases j <;> simp [partner] <;> linarith
  · intro hx w hw
    obtain ⟨u, v, hw⟩ := (h w).mp hw
    have h1 := hx (σ 0) (σ 2)
    have h2 := hx (σ 0) (σ 4)
    rw [hf, hf, hc, hc, hc, hc] at h1 h2
    simp only [partner, Matrix.cons_val] at h1 h2
    rw [key u v w hw]
    linear_combination u * h1 + v * h2

theorem exists_pattern (σ : Equiv.Perm (Fin 6)) (b : Fin 6 → Bool) :
    ∃ K : Submodule ℝ (Fin 6 → ℝ), Pattern K σ b := by
  refine ⟨Submodule.span ℝ {fun i => sign (b (σ.symm i)) * ![1, 1, -1, -1, 0, 0] (σ.symm i),
    fun i => sign (b (σ.symm i)) * ![1, 1, 0, 0, -1, -1] (σ.symm i)}, fun w => ?_⟩
  rw [Submodule.mem_span_pair]
  refine exists₂_congr fun u v => ⟨?_, fun h => ?_⟩
  · rintro rfl i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply]
    fin_cases i <;> simp <;> ring
  · funext i
    obtain ⟨i, rfl⟩ := σ.surjective i
    rw [h]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply]
    fin_cases i <;> simp <;> ring

theorem pattern_iff (K : Submodule ℝ (Fin 6 → ℝ)) :
    (∃ σ b, Pattern K σ b) ↔ perp K ∈ cores 6 2 := by
  constructor
  · rintro ⟨σ, b, h⟩
    rw [perp_pattern h (f := fun i => σ (partner (σ.symm i))) (c := fun i => b (σ.symm i))
      (fun i => by simp only [Equiv.symm_apply_apply]) (fun i => by simp only [Equiv.symm_apply_apply])]
    refine pairs_core (fun i => ?_) 0 rfl
    simp only [Equiv.symm_apply_apply, (partner_spec _).1, Equiv.apply_symm_apply, true_and]
    intro he
    exact (partner_spec (σ.symm i)).2 (σ.injective (by rw [he, Equiv.apply_symm_apply]))
  · intro hK
    obtain ⟨f, c, hf, he⟩ := core_pairs hK le_rfl (fun _ => rfl)
    obtain ⟨l, hl, e, hs⟩ := matching_list hf
    obtain rfl : l = 3 := by omega
    let g : Fin 6 → Fin 3 × Bool := ![(0, true), (0, false), (1, true), (1, false), (2, true), (2, false)]
    have hg : Function.Bijective g := by unfold g; decide
    let σ : Equiv.Perm (Fin 6) := (Equiv.ofBijective g hg).trans e
    have hσ (i) : σ i = e (g i) := rfl
    obtain ⟨L, hL⟩ := exists_pattern σ (fun i => c (σ i))
    have hp : perp L = pairSpace f c := by
      refine perp_pattern hL (fun i => ?_) (fun i => rfl)
      rw [hσ, hσ]
      fin_cases i <;> exact hs _ _
    rw [perp_injective (he.trans hp.symm)]
    exact ⟨σ, _, hL⟩

theorem pattern_support {K : Submodule ℝ (Fin 6 → ℝ)} {σ : Equiv.Perm (Fin 6)} {b : Fin 6 → Bool}
    (h : Pattern K σ b) {w : Fin 6 → ℝ} (hw : w ∈ K) (h0 : w ≠ 0) :
    4 ≤ (univ.filter fun i => w i ≠ 0).card := by
  obtain ⟨u, v, hw⟩ := (h w).mp hw
  have hs (b) : (Core.sign b : ℝ) ≠ 0 := by cases b <;> norm_num [Core.sign]
  have hz (i) : w (σ i) ≠ 0 ↔ ![u + v, u + v, -u, -u, -v, -v] i ≠ 0 := by
    rw [hw, mul_ne_zero_iff]
    exact and_iff_right (hs _)
  have key (T : Finset (Fin 6)) (hT : 4 ≤ T.card) (hn : ∀ i ∈ T, ![u + v, u + v, -u, -u, -v, -v] i ≠ 0) :
      4 ≤ (univ.filter fun i => w i ≠ 0).card := by
    refine hT.trans ?_
    rw [← card_image_of_injective T σ.injective]
    refine card_le_card fun j hj => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_univ _, (hz i).mpr (hn i hi)⟩
  by_cases hu : u = 0
  · by_cases hv : v = 0
    · refine absurd (funext fun j => ?_) h0
      obtain ⟨i, rfl⟩ := σ.surjective j
      rw [hw, hu, hv]
      fin_cases i <;> simp
    · exact key {0, 1, 4, 5} (by decide) (by simp [hu, hv])
  · by_cases hv : v = 0
    · exact key {0, 1, 2, 3} (by decide) (by simp [hu, hv])
    · exact key {2, 3, 4, 5} (by decide) (by simp [hu, hv])

end FiniteMath.Boundary.Expansion.Terms
end
