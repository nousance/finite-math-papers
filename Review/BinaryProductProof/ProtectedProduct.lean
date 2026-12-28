module

public import Review.BinaryProductProof.ProjectionBoundary

@[expose] public section

/-!
# Products under a row-deletion condition

Above the rank threshold on both sides, protect the larger side against
one or two deletions. The two extremal constructions exchange places at
different ranks. The second bound remains sharp for three deletions.
-/

noncomputable section
namespace SignProjection
open Finset Hierarchy
open scoped Classical

namespace Boundary

variable {h b l t : ℕ}

def value (h j : ℕ) := j*(H h+2^(2*h-j))

lemma convex (lo : 4 ≤ b) (hi : b < 2*h) :
    2*value h b < value h (b-1)+value h (b+1) := by
  let z := 2^(2*h-(b+1))
  have pos : 0 < z := by unfold z; positivity
  have p : 2^(2*h-b) = z*2 := by
    unfold z
    rw [← pow_succ,show 2*h-(b+1)+1 = 2*h-b by omega]
  have q : 2^(2*h-(b-1)) = z*2*2 := by
    rw [← p,← pow_succ,show 2*h-b+1 = 2*h-(b-1) by omega]
  unfold value
  rw [p,q]
  change _ < _ + (b+1)*(H h+z)
  nlinarith only [Nat.mul_le_mul_right z lo,pos,
    congrArg (· * (H h+z*2*2)) (show b = b-1+1 by omega)]

lemma endpoints (size : 5 ≤ h) (lo : h+2 ≤ b) (hi : b ≤ 2*h-t) :
    value h b ≤ max (value h (h+2)) (value h (2*h-t)) := by
  let window := {j ∈ range (2*h-t+1) | h+2 ≤ j}
  have iff (j : ℕ) : j ∈ window ↔ h+2 ≤ j ∧ j ≤ 2*h-t := by
    simp only [window,mem_filter,mem_range]
    omega
  have mem := (iff b).mpr ⟨lo,hi⟩
  obtain ⟨j,hj,top⟩ := exists_max_image window (value h) ⟨_,mem⟩
  apply (top b mem).trans
  obtain ⟨l,u⟩ := (iff j).mp hj
  rcases l.eq_or_lt with eq|l
  · rw [← eq]; exact le_max_left _ _
  rcases u.eq_or_lt with eq|u
  · rw [eq]; exact le_max_right _ _
  have less := convex (h:=h) (b:=j) (by omega) (by omega)
  have a := top (j-1) ((iff _).mpr (by omega))
  have c := top (j+1) ((iff _).mpr (by omega))
  omega

lemma below (S : System) (size : 5 ≤ h) (rank : S.rank ≤ h+1)
    (hi : S.b ≤ 2*h) : S.a*S.b ≤ value h S.b := by
  have e := S.envelope _ rank
  unfold Envelope at e
  have f : 2^(2*h-S.b)*2^S.b = 2^h*2^h := by
    rw [← pow_add,Nat.sub_add_cancel hi,← pow_add,two_mul]
  have a : S.a ≤ H h+2^(2*h-S.b) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^S.b by positivity)
    rw [pow_succ] at e
    have p : 2^h = 2*H h := by
      rw [pow_step (show 1 ≤ h by omega)]
      exact Nat.mul_comm _ _
    nlinarith only [e,f,congrArg (· * 2^S.b) p]
  unfold value
  rw [Nat.mul_comm S.a]
  exact Nat.mul_le_mul_left _ a

lemma lower_end (size : 5 ≤ h) : value h (h+2) = (h+2)*3*2^(h-2) := by
  unfold value H
  rw [show 2*h-(h+2) = h-2 by omega, pow_step (show 1 ≤ h-1 by omega),
    show h-1-1 = h-2 by omega]
  ring

lemma upper_end (size : 5 ≤ h) (ht : t = 1 ∨ t = 2) :
    value h (2*h-t) = (2*h-t)*(H h+2^t) := by
  unfold value
  rw [show 2*h-(2*h-t) = t by omega]

lemma comparison (size : 5 ≤ h) (ht : t = 1 ∨ t = 2) : second h ≤ value h (2*h-t) := by
  rw [upper_end size ht]
  rcases ht with rfl|rfl
  · exact pair_le size
  · unfold second
    rw [show 2*h-2 = 2*(h-1) by omega]
    exact le_rfl

lemma above (S : System) (size : 5 ≤ h) (rank : S.rank ≤ h+1)
    (a : 2*h < S.a) (b : 2*h < S.b) : S.a*S.b ≤ second h := by
  have e : threshold (h-1) 2 = 4*h := by
    unfold threshold
    rw [Nat.sub_add_cancel (by omega)]
    ring
  have q := all_levels (h-1) 2 (by omega) S (by omega) (by rw [e]; omega) (by rw [e]; omega)
  have eq : H h = H (h-1)*2 := pow_step (by omega : 1 ≤ h-1)
  unfold second
  rw [eq]
  unfold target at q
  nlinarith only [q]

theorem protected_system (S : System) (size : 5 ≤ h) (rank : S.rank ≤ h+1)
    (large : h+2 ≤ S.b) (order : S.b ≤ S.a) (ht : t = 1 ∨ t = 2) (lgt : 2^(t-1) < l)
    (hw : Width (2*l) (space S.B)) :
    S.a*S.b ≤ max (value h (h+2)) (value h (2*h-t)) := by
  have next := (comparison size ht).trans (le_max_right (value h (h+2)) _)
  by_cases small : S.a ≤ 2*h
  · exact (Nat.mul_le_mul small (order.trans small)).trans ((square size).trans next)
  obtain ⟨T,ea,eb,tr,sat,safe⟩ := S.fill hw
  have base := tr.trans rank
  apply (Nat.mul_le_mul ea.ge eb).trans
  by_cases bottom : T.b ≤ 2*h-t
  · exact (below T size base (by omega)).trans (endpoints size (by omega) bottom)
  apply le_trans _ next
  by_cases top : 2*h < T.b
  · exact above T size base (by omega) top
  obtain ⟨D,rfl⟩ := T.has_cut (by omega)
  apply boundary size base sat safe (by omega)
  exact (Nat.pow_le_pow_right (show 0 < 2 by decide) (by omega : 2*h-D.S.b ≤ t-1)).trans_lt lgt

end Boundary

/-- The larger side is indexed by I. Every deletion of fewer than l
of its rows must preserve rank. Choose t = 1 for l = 2 and t = 2 for
l = 3 or 4. The bound applies also for larger l. -/
theorem protected_product {I J : Type} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) (hs : ∀ i j, IsSign (M i j))
    (hr : Reduced M.row) (hc : Reduced M.col)
    (r l t : ℕ) (size : 6 ≤ r) (rank : M.rank ≤ r)
    (large : r < Fintype.card J) (order : Fintype.card J ≤ Fintype.card I)
    (ht : t = 1 ∨ t = 2) (ll : 2^(t-1) < l) (protect : Survives M l) :
    Fintype.card I * Fintype.card J ≤
      max ((r+1)*3*2^(r-3)) ((2*(r-1)-t)*(2^(r-2)+2^t)) := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨S,ea,eb,le,hw⟩ := realize_with_width M hs hr hc protect.width
  have bound := Boundary.protected_system S (h:=r-1) (by omega) (by omega)
    (by omega) (by omega) ht ll hw
  rw [ea,eb, Boundary.lower_end (by omega), Boundary.upper_end (by omega) ht,
    show r-1+2 = r+1 by omega, show r-1-2 = r-3 by omega] at bound
  exact bound

end SignProjection
