module

public import Review.BinaryProductProof.SpectrumCount

@[expose] public section

/-!
# Counting over all exceptional sets of a given size

The high matrices with a prescribed number of exceptional rows split
into disjoint sectors because the small minimal deletion set is unique.
Every sector contributes the same number of labelled matrices.
-/

noncomputable section
namespace SignProjection.Spectrum

open Finset Hierarchy Labels
open scoped Classical

/-- High matrices with a minimal rank-lowering deletion of size `e`. -/
def family (I J : Type) [Fintype I] [Fintype J] (h e : ℕ) :=
  {A : Matrix I J ℝ | High A h ∧ ∃ E : Finset I, E.card = e ∧ Minimal A E}

variable {I J : Type} [Fintype I] [Fintype J] {h e : ℕ}

/-- Sum the fixed-set count over the choices of the exceptional rows. -/
theorem total_count (hs : 5 ≤ h) (cols : Fintype.card J = 2*h-1 ∨ Fintype.card J = 2*h)
    (hi : cutoff h 2 < Fintype.card I * Fintype.card J) (low : 1 ≤ e) (small : e ≤ 2)
    (one : Fintype.card J = 2*h → e = 1) :
    (family I J h e).Finite ∧
    h.factorial * 2^(h+1) * (family I J h e).ncard =
      (Fintype.card I).choose e * ((2*h).descFactorial (Fintype.card J) *
        (H h).descFactorial (Fintype.card I - e) * 2^(Fintype.card I + Fintype.card J)) := by
  let S := powersetCard e (univ : Finset I)
  have size (E : ↥S) : E.val.card = e := (mem_powersetCard.mp E.property).2
  have ok (E : ↥S) : RangeOK E.val J h :=
    ⟨hs,cols,hi,card_pos.mp (by rw [size]; exact low),by rw [size]; exact small,
      fun full => (size E).trans (one full)⟩
  let part (E : ↥S) := (fixed_count (ok E)).1.toFinset
  have mem (E : ↥S) (A : Matrix I J ℝ) : A ∈ part E ↔ High A h ∧ Minimal A E.val :=
    Set.Finite.mem_toFinset _
  have dis : ((univ : Finset ↥S) : Set ↥S).PairwiseDisjoint part := by
    intro E _ F _ ne
    refine Finset.disjoint_left.mpr fun A ae af => ne (Subtype.ext ?_)
    obtain ⟨p,m⟩ := (mem E A).mp ae
    exact p.unique.unique ⟨(ok E).small,m⟩ ⟨(ok F).small,((mem F A).mp af).2⟩
  have eq : family I J h e = ↑(univ.biUnion part) := by
    ext A
    rw [mem_coe,mem_biUnion]
    constructor
    · rintro ⟨p,E,he,m⟩
      let F : ↥S := ⟨E,mem_powersetCard.mpr ⟨subset_univ _,he⟩⟩
      exact ⟨F,mem_univ _,(mem F A).mpr ⟨p,m⟩⟩
    · rintro ⟨E,_,ae⟩
      obtain ⟨p,m⟩ := (mem E A).mp ae
      exact ⟨p,E.val,size E,m⟩
  rw [eq]
  refine ⟨(univ.biUnion part).finite_toSet,?_⟩
  rw [Set.ncard_coe_finset,card_biUnion dis,mul_sum]
  have num (E : ↥S) : h.factorial * 2^(h+1) * (part E).card =
      (2*h).descFactorial (Fintype.card J) * (H h).descFactorial (Fintype.card I - e) *
        2^(Fintype.card I + Fintype.card J) := by
    obtain ⟨fin,c⟩ := fixed_count (ok E)
    rw [Set.ncard_eq_toFinset_card _ fin,size E] at c
    exact c
  simp only [num,sum_const,card_univ,Fintype.card_coe,S,card_powersetCard,Nat.nsmul_eq_mul]

end SignProjection.Spectrum
end
