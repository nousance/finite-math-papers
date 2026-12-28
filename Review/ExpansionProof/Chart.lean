module

public import Review.ExpansionProof.ChartClasses
public import Review.ExpansionProof.CoreExpansion
public import Review.ExpansionProof.TableSupport

@[expose] public section

/-!
# Fully active sign sections of codimension two at mass one eighth

Above the threshold every input direction has a successful edge. At
the threshold a nonternary coefficient forces at most seven active
coordinates by the saturation bound. In both cases where all charts
are ternary the real allowed space has a signed-class presentation.
-/

noncomputable section
namespace FiniteMath.Boundary

open Module Finset Function
open scoped Classical

variable {s k : ℕ}

namespace Core

variable {V : Space s}

/-- A strict majority contains a successful edge in every direction. -/
theorem Chart.ternary_of_strict (P : Chart V k) (hm : 2 ^ k < 2 * (accepted V).card)
    (i : Fin s) (j : Fin k) : ternary (coeff (P.form i) j) := by
  by_contra h
  have hd : Disjoint P.inputs (P.inputs.image (flipAt j)) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx'
    exact no_edge h (P.subset_valid i hy) (P.subset_valid i hx)
  have hcard := card_le_univ (P.inputs ∪ P.inputs.image (flipAt j))
  rw [card_union_of_disjoint hd,card_image_of_injective _
    (FiniteMath.Review.ExpansionGeometry.switch_injective j),P.card_inputs,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at hcard
  omega

private theorem signs_complement (x : Fin s → Bool) :
    signs (fun i => !x i) = -signs x := by
  funext i
  simp only [signs,comp_apply,Pi.neg_apply]
  cases x i <;> norm_num [sign,FiniteMath.Review.ExpansionGeometry.sign]

private theorem complement_mem {x : Fin s → Bool} (hx : x ∈ accepted V) :
    (fun i => !x i) ∈ accepted V := by
  rw [mem_accepted,signs_complement]
  exact V.neg_mem (mem_accepted.mp hx)

/-- Fixing one sign retains a spanning set for the sign span and chooses
at most one word from each antipodal pair. -/
theorem antipodal_bound (V : Space s) (i : Fin s) :
    2 * finrank ℝ (signSpan V) ≤ (accepted V).card := by
  let A := (accepted V).filter (fun x => x i = true)
  let B := (accepted V).filter (fun x => ¬ x i = true)
  have hab : A.card ≤ B.card := by
    apply card_le_card_of_injOn (fun x j => !x j)
    · intro x hx
      obtain ⟨hx,hxi⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨complement_mem hx,by simp [hxi]⟩
    · intro x _ y _ he
      funext j
      simpa using congrArg Bool.not (congrFun he j)
  have hcard : A.card + B.card = (accepted V).card :=
    card_filter_add_card_filter_not (fun x : Fin s → Bool => x i = true)
  let Y := A.image signs
  have hspan : signSpan V ≤ Submodule.span ℝ (Y : Set (Fin s → ℝ)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    have pos (y) (hy : y ∈ accepted V) (hi : y i = true) :
        signs y ∈ Submodule.span ℝ (Y : Set (Fin s → ℝ)) :=
      Submodule.subset_span (mem_image_of_mem signs (show y ∈ A from mem_filter.mpr ⟨hy,hi⟩))
    by_cases hi : x i = true
    · exact pos x hx hi
    have hn := pos _ (complement_mem hx) (by simp [hi])
    rw [signs_complement] at hn
    exact (Submodule.neg_mem_iff _).mp hn
  have hdim : finrank ℝ (signSpan V) ≤ A.card :=
    (Submodule.finrank_mono hspan).trans ((finrank_span_finset_le_card Y).trans card_image_le)
  omega

end Core

namespace Classes

open Core Expansion

variable {V : Space s}

/-- At the threshold only the small supports might need a nonternary chart. -/
theorem charts_ternary (hc : closed false V) (hd : finrank ℝ V + 2 = s)
    (hm : 1/8 ≤ fair V) (hx : 1/8 < fair V ∨ 7 < (active V).card)
    (P : Chart V k) (i : Fin s) (j : Fin k) : ternary (coeff (P.form i) j) := by
  rw [P.dim] at hd
  rcases hx with h|h
  · apply P.ternary_of_strict _ i j
    rw [fair,lt_div_iff₀ (by positivity),← congrArg (fun n : ℕ => (2 : ℝ) ^ n) hd,pow_add] at h
    have h' : (2 : ℝ) ^ k < 2 * ((accepted V).card : ℝ) := by linarith
    exact_mod_cast h'
  · by_contra hbad
    rw [closed,gridSpan_sign] at hc
    rw [fair,le_div_iff₀ (by positivity),← congrArg (fun n : ℕ => (2 : ℝ) ^ n) hd,pow_add] at hm
    have h' : (2 : ℝ) ^ k ≤ 2 * ((accepted V).card : ℝ) := by linarith
    have hbound := P.support_bound_of_bad hbad (by exact_mod_cast h') hc
    omega

/-- The signed-class reduction for strict planes and all boundary planes
with at least eight active coordinates, after removing inactive labels. -/
theorem coverage (hc : closed false V) (hd : finrank ℝ V + 2 = s)
    (ha : active V = univ) (hm : 1/8 ≤ fair V) (hx : 1/8 < fair V ∨ 7 < s) :
    ∃ f b, present f ∧ plane f b = V := by
  obtain ⟨P⟩ := exists_chart V
  exact coverage_of_ternary P hd ha
    (charts_ternary hc hd hm (by simpa only [ha,card_univ,Fintype.card_fin] using hx))

theorem support_le_sixteen (hd : finrank ℝ V + 2 = s) (ha : active V = univ)
    (hm : 1/8 ≤ fair V) : s ≤ 16 := by
  simpa only [ha,card_univ,Fintype.card_fin] using active_le_sixteen (by omega) hm

/-- A sign-spanned section at the threshold needs at least four free
coordinates, since it contains only half of the maximal number of signs. -/
theorem six_le_support (hc : closed false V) (hd : finrank ℝ V + 2 = s)
    (hm : fair V = 1/8) : 6 ≤ s := by
  rw [closed,gridSpan_sign] at hc
  have hp := antipodal_bound V ⟨0,by omega⟩
  rw [hc] at hp
  rw [fair,div_eq_iff (by positivity),← congrArg (fun n : ℕ => (2 : ℝ) ^ n) hd,pow_add] at hm
  have he : 2 * (accepted V).card = 2 ^ finrank ℝ V := by
    have h : 2 * ((accepted V).card : ℝ) = 2 ^ finrank ℝ V := by linarith
    exact_mod_cast h
  by_contra! hsmall
  generalize finrank ℝ V = n at hd hp he
  have hn : n ≤ 3 := by omega
  interval_cases n <;> norm_num at he <;> omega

end Classes
end FiniteMath.Boundary
end
