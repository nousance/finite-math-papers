module

public import Review.ExpansionProof.PrescribedProjection
public import Review.ExpansionProof.PrescribedStrip
public import Review.ExpansionProof.PrescribedRates

@[expose] public section

/-!
# The two-sided upper base with arbitrary prescribed borders

The projected atom estimate fixes one support cutoff before the atom base
and both border sizes. Only the dimension threshold needs the size cap.
The proof uses two successive spanning strips and no square singularity
estimate.
-/

noncomputable section
namespace FiniteMath.Boundary

open Filter Prescribed

/-- The prescribed-border part of Lemma 8, with arbitrary real entries
and both prescribed families independent as part of the event. -/
theorem prescribed_tail : PrescribedTail := by
  intro a b ha hb T hT
  let z := (1/2 : ℝ)^(a+b-1)
  have hz : 0 < z := by unfold z; positivity
  have hz' : z ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨s, hs, h⟩ := uniform_atoms hT hz hz'
  refine ⟨s, hs, ?_⟩
  intro c hc
  obtain ⟨β, hβ, hβ', hβc⟩ := exists_atom_base hc
  obtain ⟨w, hw, hw', hatom⟩ := h β hβ hβ'
  refine ⟨w, hw, fun K => ?_⟩
  filter_upwards [eventually_ge_atTop K, hatom (K+a+b), Square.eventually_bias_small T,
    eventually_strips ha hβ hβ' hβc] with t ht hat hd hr p q m l hp hq hm hl ρ δ hρ hρ' hδ C F G
  have hsmall := hd δ hδ
  have hR := hat l (t+1-p) q (by omega) (by omega) (by omega) (by omega) (by omega)
    ρ δ hρ hρ' hsmall hδ
  have hL := hat (t+1-p) (t-q) p (by omega) (by omega) (by omega) (by omega) (by omega)
    ρ δ hρ hρ' hsmall hδ
  have hβ₀ : 0 < β := by linarith
  exact (both_strips_le ha hb (hp.trans ht) (hq.trans ht) hm hl hρ (hρ'.trans hw') hsmall
    (by positivity) C F G hR hL).trans (hr m l (by omega) (by omega))

end FiniteMath.Boundary
end
