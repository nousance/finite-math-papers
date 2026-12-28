module

public import Review.BinaryProductProof.LongRange

@[expose] public section

/-!
# The first two deletion scales

At widths `2*h-1` and `2*h`, projection to more than `h` column types
gives the level-two product bound. The only geometric inputs beyond the
closest pair are the changed-row count and the two-pair ratio. In
particular the estimates apply before any completion of the columns.
-/

noncomputable section
namespace SignProjection.Length

open Finset Hierarchy Spectrum
open scoped Classical

variable {D : Cut} {h t : ℕ}

/-- Apply level one to the agreement projection when both its sizes
strictly exceed the rank bound. -/
lemma agree_first (size : 5 ≤ h) (base : D.S.rank ≤ h+1)
    (a : h < D.a₀) (c : h < D.c) : D.a₀*D.c ≤ Boundary.first h := by
  have drop : D.agree.rank < D.S.rank := D.minimal.drop
  have thresh : threshold (h-1) 1 = 2*h := by
    rw [threshold,Nat.sub_add_cancel (by omega),pow_one,Nat.mul_comm]
  have cap : D.a₀*D.c ≤ target (h-1) 1 :=
    all_levels (h-1) 1 (by omega) D.agree (by omega)
      (by change _ < 2*D.a₀; rw [thresh]; omega)
      (by change _ < 2*D.c; rw [thresh]; omega)
  have power : H h = H (h-1)*2 := pow_step (by omega : 1 ≤ h-1)
  rw [Boundary.first,power]
  rw [target,pow_one,mul_assoc,add_mul,one_mul] at cap
  exact cap

/-- The width and the number of single columns force strict excess over
the projected rank. -/
lemma Step.agree_large (p : Step D h t) : h < D.c := by
  have := p.wide
  have := p.singles
  have := D.b_eq
  have := D.c_eq
  omega

/-- The product of the changed rows and doubled classes is bounded by
the number of projective words on h letters. -/
lemma changed_pairs (size : 5 ≤ h) (base : D.S.rank ≤ h+1) : D.a₁*D.x ≤ H h := by
  have p := D.paired_cap.trans (Nat.pow_le_pow_right (by decide : 0 < 2) base)
  rw [pow_succ,pow_step (by omega : 1 ≤ h)] at p
  unfold H
  nlinarith only [p]

/-- For interior pair counts the two arithmetic alternatives use
respectively the paired sign bound and the changed-row estimate. -/
lemma many_pairs (size : 5 ≤ h) (hb : D.S.b = 2*h-1 ∨ D.S.b = 2*h)
    (base : D.S.rank ≤ h+1) (cap : D.a₀*D.c ≤ Boundary.first h)
    (changed : D.a₁ ≤ 2^D.y) (lo : 3 ≤ D.x) (hi : D.x+2 ≤ h) :
    D.S.a*D.S.b ≤ Boundary.second h := by
  have b := D.b_eq
  have c := D.c_eq
  have cp : 0 < D.c := D.agree.b_pos
  have estimate := Boundary.interior size hb lo hi
  rw [show D.S.b-D.x = D.c by omega,show D.S.b-2*D.x = D.y by omega] at estimate
  rw [D.a_eq]
  rcases estimate with left | right
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < D.c*D.x by positivity)
    nlinarith only [left,Nat.mul_le_mul_left (D.S.b*D.x) cap,
      Nat.mul_le_mul_left (D.S.b*D.c) (changed_pairs size base)]
  · apply Nat.le_of_mul_le_mul_left _ cp
    nlinarith only [right,Nat.mul_le_mul_left D.S.b cap,
      Nat.mul_le_mul_left (D.S.b*D.c) changed]

/-- A projection with more than h types at either of the two largest
boundary widths satisfies the level-two bound. The two extra inequalities
are valid for a closest pair in the original system. -/
theorem two_widths (size : 5 ≤ h) (base : D.S.rank ≤ h+1)
    (hb : D.S.b = 2*h-1 ∨ D.S.b = 2*h) (large : h < D.c)
    (changed : D.a₁ ≤ 2^D.y) (ratio : 2 ≤ D.x → 2*D.a₁ ≤ D.a₀) :
    D.S.a*D.S.b ≤ Boundary.second h := by
  by_cases small : D.a₀ ≤ h
  · have a : D.S.a ≤ 2*h := by have := D.a_eq; have := D.a_le; omega
    exact (Nat.mul_le_mul a (show D.S.b ≤ 2*h by omega)).trans (Boundary.square size)
  have cap := agree_first size base (lt_of_not_ge small) large
  have pos : 0 < D.x := D.pairs.a_pos
  have b := D.b_eq
  have c := D.c_eq
  by_cases one : D.x = 1
  · have gram := D.gram (by omega)
    rw [show D.S.b-1 = D.c by omega] at gram
    nlinarith only [gram,cap,Boundary.first_le h]
  by_cases two : D.x = 2
  · have rows : 2*D.S.a ≤ 3*D.a₀ := by have := D.a_eq; have := ratio two.ge; omega
    have cols : 3*D.S.b ≤ 4*D.c := by omega
    nlinarith only [Nat.mul_le_mul_right D.S.b rows,Nat.mul_le_mul_left D.a₀ cols,
      cap,Boundary.first_le h]
  by_cases interior : D.x+2 ≤ h
  · exact many_pairs size hb base cap changed (by omega) interior
  have cols : D.S.b = 2*h := by omega
  rw [show D.y = 2 by omega] at changed
  rw [show D.c = h+1 by omega] at cap
  rw [D.a_eq,cols]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < h+1 by omega)
  nlinarith only [Boundary.last size,Nat.mul_le_mul_left (2*h) cap,
    Nat.mul_le_mul_left (2*h*(h+1)) changed]

/-- At the first two scales the product is bounded by the second
endpoint itself, even when the other endpoint is larger. -/
theorem base_second (p : Step D h t) (g : Geometry D h) (small : t ≤ 2) :
    D.S.a*D.S.b ≤ Boundary.second h := by
  by_cases above : 2*h < D.S.b
  · exact Boundary.above D.S p.size p.rank (above.trans_le p.order) above
  have hb : D.S.b = 2*h-1 ∨ D.S.b = 2*h := by have := p.wide; omega
  have changed := g.changed.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show h-D.p ≤ D.y by have := g.enough; omega))
  exact two_widths p.size p.rank hb p.agree_large changed g.ratio

/-- The base of the descent on the deletion scale. -/
theorem base_loss (p : Step D h t) (g : Geometry D h) (small : t ≤ 2) :
    D.S.a*D.S.b ≤ limit h t := by
  have cases : t = 1 ∨ t = 2 := by have := p.pos; omega
  have bound := Boundary.comparison p.size cases
  rw [Boundary.upper_end p.size cases] at bound
  exact (base_second p g small).trans (bound.trans (le_max_right _ _))

end SignProjection.Length
