module

public import Review.BinaryProductProof.LongRange

@[expose] public section

/-!
# The width bound for the deletion descent

Let m be the ceiling of t/2. Above the proposed width, level m+1 of
the product hierarchy gives strictly less than the second endpoint.
The remaining estimates compare the width against the available cube
size, including the loss incurred on descending by two levels.
-/

namespace SignProjection.Length

open Finset Hierarchy Spectrum
open scoped Classical

variable {S : System} {h t : ℕ}

private lemma strict_growth {n : ℕ} (hn : 2 ≤ n) : n+1 < 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ]; omega

private lemma four_growth {n : ℕ} (hn : 5 ≤ n) : 4*n < 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

private lemma scale_range (v : Active h t) :
    2 ≤ scale t ∧ t ≤ 2*scale t ∧ 2*scale t ≤ t+1 := by
  have := v.min
  unfold scale
  omega

/-- The surplus at t = 3 uses the gap H h − 8h + 24. For larger levels
one of the two factors already gives a strict inequality. -/
private lemma hierarchy_gap (v : Active h t) :
    target (h-scale t) (scale t+1) < (2*h-t)*(H h+2^t) := by
  let m := scale t
  obtain ⟨hm,ht,he⟩ := scale_range v
  have hh := v.room
  have hv : H (h-m)*2^m = H h := by
    unfold H
    rw [← pow_add,show h-m-1+m = h-1 by omega]
  have eq : target (h-m) (m+1) = 2*(h-m)*(H h+(m+1)*2^m) := by
    rw [target,pow_succ,← hv]
    ring
  rw [eq]
  by_cases low : t = 3
  · have hg := four_growth (show 5 ≤ h-2 by omega)
    have hm' : m = 2 := by omega
    rw [hm',low,show 2*h-3 = 2*(h-2)+1 by omega,H,show h-1 = h-2+1 by omega,pow_succ]
    nlinarith only [hg]
  have hg := strict_growth (show 2 ≤ t-m by omega)
  have ep : 2^(t-m)*2^m = 2^t := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rcases lt_or_eq_of_le ht with hlt|ht'
  · have le : (m+1)*2^m ≤ 2^t :=
      (Nat.mul_le_mul_right _ (show m+1 ≤ 2^(t-m) by omega)).trans_eq ep
    exact lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (show 2*(h-m) < 2*h-t by omega) (by positivity))
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left le _))
  · have lt : (m+1)*2^m < 2^t :=
      (Nat.mul_lt_mul_of_pos_right (show m+1 < 2^(t-m) by omega) (by positivity)).trans_eq ep
    rw [show 2*(h-m) = 2*h-t by omega]
    exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left lt _) (by omega)

theorem Active.cap (v : Active h t) (p : Candidate S h t) : S.b ≤ width h t := by
  by_contra! hw
  obtain ⟨_,_,_⟩ := scale_range v
  have hh := v.room
  have ht : threshold (h-scale t) (scale t+1) = 2*width h t := by
    rw [threshold,width,pow_succ]
    ring
  have ha := p.order
  have hr := p.rank
  have hi := all_levels (h-scale t) (scale t+1) (by omega) S
    (by omega) (by omega) (by omega)
  exact (hi.trans_lt (hierarchy_gap v)).not_ge ((le_max_right _ _).trans p.big)

/-- The t extra slots fit within the difference between the width and
the simpler estimate h times 2^m. -/
private lemma width_add (v : Active h t) : width h t+t ≤ 2^(scale t)*h := by
  obtain ⟨hm,ht,_⟩ := scale_range v
  have hh := v.room
  have hp : 4 ≤ 2^(scale t) := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have ht' : t ≤ 2^(scale t)*(scale t-1) :=
    (show t ≤ 4*(scale t-1) by omega).trans (Nat.mul_le_mul_right _ hp)
  unfold width
  exact (Nat.add_le_add_left ht' _).trans_eq (by
    rw [← mul_add,show h-scale t+1+(scale t-1) = h by omega])

theorem Active.small (v : Active h t) : 4*(width h t)^2 < 3*h*H h := by
  let m := scale t
  obtain ⟨hm,_,he⟩ := scale_range v
  have hh := v.room
  have hpos : 0 < h := by omega
  have hw : width h t ≤ 2^m*h := (Nat.le_add_right _ t).trans (width_add v)
  have hg := four_growth (show 5 ≤ h-1-2*m by omega)
  have hlt : 4*h < 3*2^(h-1-2*m) := by omega
  calc
    _ ≤ 4*(2^m*h)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _)
    _ = 4*h*(h*2^(2*m)) := by rw [two_mul m,pow_add]; ring
    _ < 3*2^(h-1-2*m)*(h*2^(2*m)) := Nat.mul_lt_mul_of_pos_right hlt (by positivity)
    _ = 3*h*H h := by
      rw [show H h = 2^(h-1-2*m)*2^(2*m) by
        rw [H,← pow_add,Nat.sub_add_cancel (by omega)]]
      ring

theorem Active.budget (v : Active h t) :
    2*width h t*(width h t+t)*2^(scale t+2) ≤ 3*h*t*H h := by
  let m := scale t
  obtain ⟨hm,_,he⟩ := scale_range v
  have ht := v.min
  have hh := v.room
  let n := h-3*m-4
  have eq : n+3*m+4 = h := by unfold n; omega
  have hlen : h-m+1 ≤ 3*t*2^n := by
    have h₀ : n ≤ 3*t*n := Nat.le_mul_of_pos_left n (by omega)
    exact (show h-m+1 ≤ 3*t*(n+1) by rw [mul_add,mul_one]; omega).trans
      (Nat.mul_le_mul_left _ (pow_growth n))
  have hw : width h t ≤ 2^m*(3*t*2^n) := Nat.mul_le_mul_left _ hlen
  calc
    _ ≤ 2*(2^m*(3*t*2^n))*(2^m*h)*2^(m+2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hw) (width_add v))
    _ = 3*h*t*(2^1*2^m*2^n*2^m*2^(m+2)) := by ring
    _ = 3*h*t*H h := by
      rw [← pow_add,← pow_add,← pow_add,← pow_add,H,
        show 1+m+n+m+(m+2) = h-1 by omega]

theorem Active.slack (v : Active h t) : 2^(t-3)*width h t < 2*H h := by
  let m := scale t
  obtain ⟨_,_,he⟩ := scale_range v
  have ht := v.min
  have hh := v.room
  let n := h-t-m+3
  have hg := four_growth (show 5 ≤ n by unfold n; omega)
  have hlt : h < 2^n := (show h ≤ 4*n by unfold n; omega).trans_lt hg
  have hw : width h t ≤ 2^m*h := (Nat.le_add_right _ t).trans (width_add v)
  calc
    _ ≤ 2^(t-3)*(2^m*h) := Nat.mul_le_mul_left _ hw
    _ < 2^(t-3)*(2^m*2^n) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hlt (by positivity)) (by positivity)
    _ = 2*H h := by
      rw [← pow_add,← pow_add,H,← pow_succ',
        show t-3+(m+n) = h-1+1 by unfold n; omega]

end SignProjection.Length
