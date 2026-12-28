module

public import Review.BinaryProductProof.Spectrum

@[expose] public section

/-!
# Sizes and a minimal rank-lowering row set above the second cutoff

The upper and lower column ranges are excluded by the hierarchy and
the two endpoints of the convex bound. Rank preservation under every
deletion of at most two rows would give the same cutoff.
-/

noncomputable section
namespace SignProjection.Spectrum

open Finset Hierarchy
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {A : Matrix I J ℝ} {h : ℕ}

/-- Only the two largest column counts up to the rank threshold remain. -/
theorem High.sizes (p : High A h) :
    (Fintype.card J = 2*h-1 ∨ Fintype.card J = 2*h) ∧
      Fintype.card I ≤ H h + 2^(2*h-Fintype.card J) := by
  have lo := p.large
  have order := p.order
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨S,ea,eb,le⟩ := realize A p.signs p.row p.col
  have rank := le.trans p.rank.le
  have high : max (Boundary.value h (h+2)) (Boundary.value h (2*h-2)) < S.a*S.b := by
    rw [ea,eb,Boundary.lower_end p.size,Boundary.upper_end p.size (.inr rfl)]
    exact p.above
  have hi : S.b ≤ 2*h := by
    by_contra! top
    have cap := Boundary.above S p.size rank (by omega) top
    exact high.not_ge ((cap.trans (Boundary.comparison p.size (.inr rfl))).trans
      (le_max_right _ _))
  have bound := Boundary.below S p.size rank hi
  have low : 2*h-2 < S.b := by
    by_contra! bottom
    exact high.not_ge (bound.trans (Boundary.endpoints p.size (by omega) bottom))
  rw [← ea,← eb]
  refine ⟨by omega,?_⟩
  rw [Boundary.value,mul_comm S.a S.b] at bound
  exact Nat.le_of_mul_le_mul_left bound S.b_pos

/-- A rank drop is witnessed on at most two rows. Choosing a smallest
such deletion makes every proper subset rank preserving. -/
theorem High.support (p : High A h) : ∃ E : Finset I, E.card ≤ 2 ∧ Minimal A E := by
  have fail : ¬ Survives A 3 := by
    intro protect
    have size := p.size
    have bound := protected_product A p.signs p.row p.col (h+1) 3 2 (by omega)
      p.rank.le p.large p.order (.inr rfl) (by decide) protect
    rw [Nat.add_sub_cancel,show h+1-2 = h-1 by omega,show h+1-3 = h-2 by omega] at bound
    exact p.above.not_ge bound
  unfold Survives at fail
  push Not at fail
  obtain ⟨E,small,ne⟩ := fail
  have drop : Drops A E := lt_of_le_of_ne (A.rank_submatrix_le _ _) ne
  let candidates := E.powerset.filter (Drops A)
  have mem : E ∈ candidates := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),drop⟩
  obtain ⟨F,hF,least⟩ := exists_min_image candidates card ⟨E,mem⟩
  obtain ⟨sub,lower⟩ := mem_filter.mp hF
  refine ⟨F,(least E mem).trans (by omega),lower,?_⟩
  intro G strict hg
  have hG : G ⊆ E := strict.1.trans (mem_powerset.mp sub)
  exact (card_lt_card strict).not_ge (least G (mem_filter.mpr ⟨mem_powerset.mpr hG,hg⟩))

end SignProjection.Spectrum
