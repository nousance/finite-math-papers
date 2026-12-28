module

public import Review.BinaryProductProof.ProtectedProduct
public import Review.BinaryProductProof.PairedWitness

@[expose] public section

/-!
# Exact maxima with a row-deletion condition

The two constructions are instances of the same matrix with different
numbers of unpaired directions. Rank is exact on both witnesses.
-/

noncomputable section
namespace SignProjection
open Hierarchy Boundary
open scoped Classical

def products (r l : ℕ) : Set ℕ :=
  {p | ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (M : Matrix I J ℝ),
    (∀ i j, IsSign (M i j)) ∧ Reduced M.row ∧ Reduced M.col ∧ M.rank = r ∧
    r < Fintype.card J ∧ Fintype.card J ≤ Fintype.card I ∧ Survives M l ∧
    p = Fintype.card I * Fintype.card J}

theorem Witness.attain {h l m : ℕ} (size : 5 ≤ h) (enough : m+2 ≤ h)
    (pos : 1 ≤ l) (le : l ≤ 2^m) : value h (2*h-m) ∈ products (h+1) l := by
  let g := h-(m+1)
  have ng : 1 ≤ g := by unfold g; omega
  have eq : h = g+m+1 := by unfold g; omega
  obtain ⟨rank,safe⟩ := survives ng pos le
  refine ⟨Row g m,Col g m,inferInstance,inferInstance,table g m,signed,
    row_reduced _ _,col_reduced _ _,?_,?_,?_,safe,?_⟩
  · omega
  · rw [col_count]
    omega
  · rw [col_count,row_count]
    have cap := growth size
    unfold H at cap
    rw [show h-1 = g+m by omega] at cap
    omega
  · rw [col_count,row_count,← eq,value,show 2*h-(2*h-m) = m by omega]
    unfold H
    rw [show h-1 = g+m by omega]
    ring

/-- With rank r ≥ 6, more than r types on both sides, and at least l
rows needed to lower rank on the larger side, this is the largest product.
Use t = 1 for l = 2, and t = 2 for l = 3 or 4. -/
theorem sharp_product (r l t : ℕ) (size : 6 ≤ r) (ht : t = 1 ∨ t = 2)
    (low : 2^(t-1) < l) (high : l ≤ 2^t) :
    IsGreatest (products r l)
      (max ((r+1)*3*2^(r-3)) ((2*(r-1)-t)*(2^(r-2)+2^t))) := by
  constructor
  · let h := r-1
    have hs : 5 ≤ h := by unfold h; omega
    have eq : r = h+1 := by unfold h; omega
    have pos : 1 ≤ l := (Nat.zero_le _).trans_lt low
    have four := Witness.attain hs (m:=h-2) (by omega) pos
      (high.trans (Nat.pow_le_pow_right (by decide) (by omega : t ≤ h-2)))
    have paired := Witness.attain hs (m:=t) (by omega) pos high
    rw [show 2*h-(h-2) = h+2 by omega,lower_end hs] at four
    rw [upper_end hs ht] at paired
    have one : max ((h+2)*3*2^(h-2)) ((2*h-t)*(H h+2^t)) ∈ products (h+1) l :=
      (max_choice _ _).elim (fun e => e.symm ▸ four) (fun e => e.symm ▸ paired)
    rw [eq,Nat.add_sub_cancel]
    exact one
  · rintro _ ⟨I,J,fi,fj,M,sign,row,col,rank,large,order,safe,rfl⟩
    exact protected_product M sign row col r l t size rank.le large order ht low safe

/-- With no rank loss on deleting a single row, the larger endpoint
changes at r = 9. -/
theorem sharp_two (r : ℕ) (size : 6 ≤ r) :
    IsGreatest (products r 2)
      (if r < 9 then (r+1)*3*2^(r-3) else (2*r-3)*(2^(r-2)+2)) := by
  have best := sharp_product r 2 1 size (by decide) (by decide) (by decide)
  by_cases lo : r < 9
  · rw [ite_eq_left lo]
    rwa [max_eq_left (by interval_cases r <;> decide :
      (2*(r-1)-1)*(2^(r-2)+2^1) ≤ (r+1)*3*2^(r-3))] at best
  · rw [ite_eq_right lo]
    have lt : (r+1)*3*2^(r-3) < (2*r-3)*(2^(r-2)+2) := by
      rw [show r-2 = r-3+1 by omega,pow_succ]
      have h : 3*(r+1) ≤ 2*(2*r-3) := by omega
      nlinarith only [Nat.mul_le_mul_right (2^(r-3)) h,show 0 < 2*r-3 by omega]
    rw [show 2*(r-1)-1 = 2*r-3 by omega,pow_one,max_eq_right lt.le] at best
    exact best

/-- Requiring three or four rows gives the same maximum. The change
of endpoint occurs at r = 11. -/
theorem sharp_three_four (r l : ℕ) (size : 6 ≤ r) (level : l = 3 ∨ l = 4) :
    IsGreatest (products r l)
      (if r < 11 then (r+1)*3*2^(r-3) else (2*r-4)*(2^(r-2)+4)) := by
  have best := sharp_product r l 2 size (by decide) (by omega) (by omega)
  by_cases lo : r < 11
  · rw [ite_eq_left lo]
    rwa [max_eq_left (by interval_cases r <;> decide :
      (2*(r-1)-2)*(2^(r-2)+2^2) ≤ (r+1)*3*2^(r-3))] at best
  · rw [ite_eq_right lo]
    have lt : (r+1)*3*2^(r-3) < (2*r-4)*(2^(r-2)+4) := by
      rw [show r-2 = r-3+1 by omega,pow_succ]
      have h : 3*(r+1) ≤ 2*(2*r-4) := by omega
      nlinarith only [Nat.mul_le_mul_right (2^(r-3)) h,show 0 < 2*r-4 by omega]
    rw [show 2*(r-1)-2 = 2*r-4 by omega,show (2:ℕ)^2 = 4 by decide,max_eq_right lt.le] at best
    exact best

end SignProjection
