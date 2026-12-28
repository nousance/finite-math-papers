module

public import Review.CubeSectionProof.CutShape

@[expose] public section
/-!
# Union sizes determine the multiplicities of all nonempty neighbourhoods

Subtract the coverage of the complement from the total to see the
subset sums. Then peel off the proper subsets. The empty neighbourhood
is assigned zero since it never affects the loss.
-/
noncomputable section
namespace CubeSections.Cuts
open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

def coverage (w : Finset V → ℕ) (S : Finset V) :=
  ∑ T, if Disjoint T S then 0 else w T

lemma coverage_cost (w : Finset V → ℕ) : Cost (∑ T, w T) (coverage w) := by
  have h (T : Finset V) :
      Cost (w T) (fun S => if Disjoint T S then 0 else w T) := by
    simpa using (Cost.root T).scale (w T)
  exact Cost.sum univ w (fun T S => if Disjoint T S then 0 else w T) (fun T _ => h T)

lemma coverage_le (w : Finset V → ℕ) (S : Finset V) : coverage w S ≤ ∑ T, w T :=
  sum_le_sum fun T _ => by split <;> simp

lemma coverage_sum (w : Finset V → ℕ) (S : Finset V) :
    coverage w Sᶜ + ∑ T ∈ S.powerset, w T = ∑ T, w T := by
  have he : S.powerset = univ.filter (fun T => Disjoint T Sᶜ) := by
    ext T
    simp only [mem_powerset,mem_filter,mem_univ,true_and,← subset_compl_iff_disjoint_right,compl_compl]
  rw [coverage,he,sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun T _ => by split <;> simp

theorem coverage_injective {w z : Finset V → ℕ} (hw : w ∅ = 0) (hz : z ∅ = 0)
    (e : coverage w = coverage z) : w = z := by
  have ht : (∑ T, w T) = ∑ T, z T := by
    rw [← coverage_sum w ∅,← coverage_sum z ∅,e]
    simp [hw,hz]
  have part (S : Finset V) : (∑ T ∈ S.powerset, w T) = ∑ T ∈ S.powerset, z T := by
    have h := coverage_sum w S
    rw [e,ht] at h
    exact Nat.add_left_cancel (h.trans (coverage_sum z S).symm)
  funext S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have exact' : (∑ T ∈ S.powerset.erase S, w T) = ∑ T ∈ S.powerset.erase S, z T := by
      refine sum_congr rfl fun T h => ih _ ?_
      obtain ⟨hne,hs⟩ := mem_erase.mp h
      exact Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hs,hne⟩
    have eq := part S
    have hm := mem_powerset.mpr (Subset.refl S)
    rw [← add_sum_erase _ w hm,← add_sum_erase _ z hm,exact'] at eq
    exact Nat.add_right_cancel eq

def supports (V : Type) [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  univ.erase ∅

abbrev Choices (V : Type) [Fintype V] [DecidableEq V] (t : ℕ) := ↥(supports V) → Fin t

lemma choices_card (V : Type) [Fintype V] [DecidableEq V] (t : ℕ) :
    Fintype.card (Choices V t) = t^(2^Fintype.card V-1) := by
  unfold Choices
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,supports,
    card_erase_of_mem (mem_univ ∅),card_univ,Fintype.card_finset]

variable {t : ℕ}

def counts (j : Choices V t) (T : Finset V) :=
  if h : T ∈ supports V then (j ⟨T,h⟩).val else 0

@[simp] lemma counts_zero (j : Choices V t) : counts j ∅ = 0 := by simp [counts,supports]

lemma counts_lt (ht : 0 < t) (j : Choices V t) :
    (∑ T, counts j T) < 2^Fintype.card V*t := by
  have h : (∑ T, counts j T) < ∑ _ : Finset V, t := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro T _
    unfold counts
    split
    · exact Fin.isLt _
    · exact ht
  simpa [Fintype.card_finset] using h

lemma recover_choices {j k : Choices V t} (he : coverage (counts j) = coverage (counts k)) :
    j = k := by
  have h := coverage_injective (counts_zero _) (counts_zero _) he
  funext T
  apply Fin.ext
  simpa [counts,T.property] using congrFun h T.val

end CubeSections.Cuts
