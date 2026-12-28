module

public import Review.ExpansionProof.HexadCount
public import Review.ExpansionProof.HexadPair
public import Review.ExpansionProof.Reduced

@[expose] public section

/-!
# The reduced core on six free inputs

A chart with the saturating pair has no further pivot. The fully
active eight-coordinate boundary calculation therefore classifies and
counts the resulting cores, including all their orientations.
-/

noncomputable section
namespace FiniteMath.Boundary

open Module Finset Classes
open scoped Classical

variable {s r : ℕ} {V : Core.Space s}

namespace Core

theorem Reduced.six_labels (hr : Reduced V) (hs : signSpan V = V)
    (hc : 2 * (accepted V).card = 2 ^ finrank ℝ V) (hd : finrank ℝ V = 6) :
    s = 8 := by
  have hex := exists_chart V
  rw [hd] at hc hex
  obtain ⟨P⟩ := hex
  obtain ⟨Q,p,q,hp,hq,hpq,ha,hb,hab,he⟩ := hr.six_chart P hs hc
  have h := Q.card_pivots
  rw [Q.no_more_pivots hr hs hc hp hq ha hb hab he,card_pair hpq] at h
  omega

end Core

namespace Expansion.Lift

open Core

theorem classify_six (h : s = 6 + r) (hV : V ∈ cores s r) :
    s = 8 ∧ r = 2 ∧ Equal224 V := by
  obtain ⟨hr,hd,hs,hc⟩ := mem_cores.mp hV
  have he := hr.six_labels hs hc (by omega)
  have hr' : r = 2 := by omega
  subst s r
  exact ⟨rfl,rfl,mem_cores_eight.mp hV⟩

theorem card_cores_six (s r : ℕ) (h : s = 6 + r) :
    (cores s r).card = if r = 2 then 26880 else 0 := by
  split
  · rename_i hr
    subst r s
    exact card_cores_eight
  · rename_i hr
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    exact fun _ hV => hr (classify_six h hV).2.1

theorem gain_six (h : s = 6 + r) (hV : V ∈ cores s r) : gain V = 0 := by
  obtain ⟨hr,hd,hs,hc⟩ := mem_cores.mp hV
  exact hr.gain_zero hs hc (by omega)

end Expansion.Lift

end FiniteMath.Boundary
end
