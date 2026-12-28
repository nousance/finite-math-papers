module

public import Review.BinaryProductProof.LongSharp
public import Review.BinaryProductProof.RectangularOptimum

@[expose] public section

/-!
# Rectangular weights for every feasible deletion scale

Within the dense interval the weighted maximum occurs at an endpoint.
Beyond that interval the sharp product bound selects one of the two
endpoints. Its column count is no larger than the observed width, so its
row count also dominates. This suffices for every aspect ratio m ≥ n.
-/

noncomputable section
namespace SignProjection.Labels

open Hierarchy

/-- The least dyadic upper bound on the required deletion size, within
the feasible range at rank r. Level zero covers precisely l = 1. -/
structure Window (r l t : ℕ) : Prop where
  room : t+3 ≤ r
  pos : 1 ≤ l
  hi : l ≤ 2^t
  lo : 0 < t → 2^(t-1) < l

variable {I J : Type} [Fintype I] [Fintype J] {M : Matrix I J ℝ}
variable {m n r h a b d l t : ℕ}

private lemma window_score (size : 5 ≤ h) (room : t+2 ≤ h) :
    score m n (h+1) t =
      max (weight m n (side h (h+2)) (h+2))
          (weight m n (side h (2*h-t)) (2*h-t)) := by
  have left : side h (h+2) = 3*2^(h-2) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < h+2 by omega)
    rw [← Nat.mul_assoc]
    exact Boundary.lower_end size
  rw [left, score, side, show 2*h-(2*h-t) = t by omega, Nat.add_sub_cancel,
    show h+1-3 = h-2 by omega, show h+1-2 = h-1 by omega]
  rfl

/-- A larger product at a smaller positive width also bounds the longer
axis. Use the extra exponent m−n on that axis. -/
private lemma endpoint_weight (order : n ≤ m) (pos : 0 < b) (width : d ≤ b)
    (cap : a*b ≤ Boundary.value h d) :
    weight m n a b ≤ weight m n (side h d) d := by
  have prod : a*b ≤ side h d*d := by
    rw [Nat.mul_comm (side h d)]
    exact cap
  have rows : a ≤ side h d :=
    Nat.le_of_mul_le_mul_right (prod.trans (Nat.mul_le_mul_left _ width)) pos
  exact product_weight order rows prod

private lemma Eligible.window_oriented (p : Eligible M (h+1) l) (size : 5 ≤ h)
    (lev : Window (h+1) l t) (ht : 0 < t) (sorted : Fintype.card J ≤ Fintype.card I)
    (pos : 0 < m) (order : n ≤ m) :
    weight m n (Fintype.card I) (Fintype.card J) ≤ score m n (h+1) t := by
  have room : t+2 ≤ h := by have := lev.room; omega
  have large : h+2 ≤ Fintype.card J := p.cols
  have bp : 0 < Fintype.card J := by omega
  rw [window_score size room]
  by_cases below : Fintype.card J ≤ 2*h-t
  · have : Nonempty I := Fintype.card_pos_iff.mp (bp.trans_le sorted)
    have : Nonempty J := Fintype.card_pos_iff.mp bp
    obtain ⟨S, ea, eb, rank⟩ := realize M p.sign p.row p.col
    rw [p.rank] at rank
    have cap := Boundary.below S size rank (by omega)
    rw [ea, eb] at cap
    refine (endpoint_weight order bp le_rfl cap).trans
      (endpoints (side h) pos order large below ?_)
    intro j lo hi
    exact Boundary.convex (h := h) (by omega) (by omega)
  · have mem : Fintype.card I * Fintype.card J ∈ products (h+1) l :=
      ⟨I, J, inferInstance, inferInstance, M, p.sign, p.row, p.col, p.rank, p.cols,
        sorted, p.keepRows sorted, rfl⟩
    have cap := (Length.sharp size ht room (lev.lo ht) lev.hi).1.2 mem
    have right : (2*h-t)*(H h+2^t) = Boundary.value h (2*h-t) := by
      rw [Boundary.value, show 2*h-(2*h-t) = t by omega]
    rw [Length.limit, Spectrum.cutoff, ← Boundary.lower_end size, right] at cap
    rcases le_max_iff.mp cap with left | right
    · exact (endpoint_weight order bp large left).trans (le_max_left _ _)
    · exact (endpoint_weight order bp (by omega) right).trans (le_max_right _ _)

/-- Assign the larger set of types to the axis with more labels. -/
theorem Eligible.all_bound (p : Eligible M r l) (size : 6 ≤ r) (lev : Window r l t)
    (pos : 0 < m) (order : n ≤ m) :
    weight m n (Fintype.card I) (Fintype.card J) ≤ score m n r t := by
  by_cases zero : t = 0
  · exact p.bound size ⟨by omega, lev.pos, lev.hi, lev.lo⟩ pos order
  obtain ⟨h, rfl⟩ : ∃ h, r = h+1 := ⟨r-1, by omega⟩
  have hs : 5 ≤ h := by omega
  have ht : 0 < t := by omega
  rcases le_total (Fintype.card J) (Fintype.card I) with sorted | sorted
  · exact p.window_oriented hs lev ht sorted pos order
  exact (product_weight order sorted (Nat.mul_comm _ _).le).trans
    (p.swap.window_oriented hs lev ht sorted pos order)

/-- Each endpoint has a witness with the prescribed protection, so the
larger of the two rectangular weights is itself attained. -/
theorem all_optimum (m n r l t : ℕ) (size : 6 ≤ r) (lev : Window r l t)
    (pos : 0 < m) (order : n ≤ m) :
    IsGreatest (available m n r l) (score m n r t) := by
  constructor
  · obtain ⟨h, rfl⟩ : ∃ h, r = h+1 := ⟨r-1, by omega⟩
    have hs : 5 ≤ h := by omega
    have room : t+2 ≤ h := by have := lev.room; omega
    have four := attain m n hs (t := h-2) (by omega) lev.pos
      (lev.hi.trans (Nat.pow_le_pow_right (by decide) (by omega : t ≤ h-2)))
    have paired := attain m n hs room lev.pos lev.hi
    rw [show 2*h-(h-2) = h+2 by omega] at four
    rw [window_score hs room]
    exact (max_choice _ _).elim (fun e => e.symm ▸ four) (fun e => e.symm ▸ paired)
  · rintro _ ⟨I, J, fi, fj, M, p, rfl⟩
    exact p.all_bound size lev pos order

end SignProjection.Labels
