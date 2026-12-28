module

public import Review.ExpansionProof.ConverseAtomDefs
public import Review.ExpansionProof.ConverseHSWThreshold
public import Review.ExpansionProof.LawExposure

@[expose] public section

/-! # From the external covering lemma to (15.1) for all centers -/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Filter FiniteMath.Review _root_.RareZero _root_.RareZero.Projection

variable {m l u : ℕ} {α ν L : ℝ}

theorem HSW.polyBad_high (hL : 1 ≤ L) (V : Target l) (x : Sample m l)
    (h : polyBad α ν (L*((m:ℝ)+1)^2*(1/2)^m) V x) :
    high V α ν L (optBlock l m (transpose x)) := by
  obtain ⟨v, ⟨hv, htail⟩, hfit, z, hz⟩ := h
  refine ⟨v, ⟨hv, ?_⟩, ?_, ?_⟩
  · rintro ⟨_, y, hy, hdist⟩
    exact (htail y hy).not_ge hdist
  · rw [ternaryRealMat_optBlock]
    exact hfit
  · by_contra! hsmall
    have hatom := ternary_atom_le_of_threshold_le (ρ := 0) le_rfl zero_le_one hL v hsmall z
    have hrow := ExpansionInput.row_bound (ρ := 0) le_rfl zero_le_one
      (show |(0:ℝ)| ≤ 1/2 by norm_num) v z
    simp only [abs_zero, mul_zero, add_zero, one_pow, one_mul] at hrow
    rw [mul_assoc L] at hz
    exact hz.not_ge (hrow.trans hatom)

theorem HSW.polyBad_le (hL : 1 ≤ L) (V : Target l) :
    prob 0 (1/2) (1/2) (polyBad (m := m) α ν (L*((m:ℝ)+1)^2*(1/2)^m) V) ≤
      Tikhomirov.prob (ternaryMat 0 l m) (high V α ν L) := by
  rw [← prob_ternaryMat, ← prob_transpose (fun y => high V α ν L (optBlock l m y))]
  rw [show pos 0 0 = 1/2 by simp [pos], show neg 0 0 = 1/2 by simp [neg]]
  exact prob_mono le_rfl (by norm_num) (by norm_num) (polyBad_high hL V)

theorem polyBad_project (s : Fin u → Fin l) {d : ℝ} (V : Target l)
    (x : Sample m l) (h : polyBad α ν d V x) :
    polyBad α ν d (V.map (projectOutput s)) (subSample id s x) := by
  obtain ⟨v, hv, hfit, ha⟩ := h
  exact ⟨v, hv, ⟨_, hfit, rfl⟩, ha⟩

/-- Estimate (15.1) follows with D = 2. The exposed block may have
more output coordinates than input coordinates, in which case restricting
the output to the first m coordinates enlarges the exceptional event. -/
theorem polyAtoms_of_HSW (h : HSWCover) : PolyAtoms := by
  intro α ν hα hα' hν hν'
  obtain ⟨L, hL, hthr⟩ := HSW.threshold h hα hα' hν hν'
  refine ⟨L, 2, zero_lt_one.trans_le hL, ?_⟩
  intro J k ξ hξ
  filter_upwards [hthr J k ξ hξ] with m hm l hgap V hV
  by_cases hl : l ≤ m
  · exact (HSW.polyBad_le hL V).trans (hm l hl hgap V hV)
  let s := Fin.castLE (le_of_not_ge hl)
  let W := V.map (projectOutput s)
  have hW : Module.finrank ℝ W ≤ k := (Submodule.finrank_map_le _ _).trans hV
  let P := polyBad (m := m) α ν (L*((m:ℝ)+1)^2*(1/2)^m) W
  refine (prob_mono le_rfl (by norm_num) (by norm_num)
    (F := fun x => P (subSample id s x)) (polyBad_project s V)).trans ?_
  rw [prob_subSample (by norm_num : (0:ℝ)+1/2+1/2 = 1)
    Function.injective_id (Fin.castLE_injective _) P]
  exact (HSW.polyBad_le hL W).trans (hm m le_rfl (by omega) W hW)

end FiniteMath.Boundary.Converse
end
