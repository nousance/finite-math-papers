module

public import Review.BinaryProductProof.LongFeasible
public import Review.BinaryProductProof.SpectrumRunner

@[expose] public section

/-! # The largest product for every deletion length, including length one -/

noncomputable section
namespace SignProjection.Length

open Finset Hierarchy Spectrum
open scoped Classical

def four (h : ℕ) := 3*(h+2)*2^(h-2)
def pairs (h t : ℕ) := (2*h-t)*(2^(h-1)+2^t)

variable {h t l : ℕ}

theorem limit_eq (h t : ℕ) : limit h t = max (four h) (pairs h t) := by
  unfold limit cutoff four pairs H
  congr 1; ring

theorem difference (hs : 5 ≤ h) (room : t+2 ≤ h) :
    (pairs h t : ℤ) - four h = ((h : ℤ)-2*t-6)*2^(h-2) + (2*h-t)*2^t := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ h by omega)
  unfold pairs four
  rw [show n+2-1 = n+1 by omega, Nat.add_sub_cancel]
  push_cast [show t ≤ 2*(n+2) by omega]
  ring

theorem zero_wins (hs : 5 ≤ h) : four h < pairs h 0 := by
  have d := difference hs (show 0+2 ≤ h by omega)
  have : (0:ℤ) < ((h : ℤ)-2*(0:ℕ)-6)*2^(h-2) + (2*h-(0:ℕ))*2^0 := by
    rcases hs.eq_or_lt with rfl | lt
    · norm_num
    · have : (0:ℤ) ≤ ((h : ℤ)-6)*2^(h-2) := mul_nonneg (by omega) (by positivity)
      push_cast; nlinarith
  rw [← d] at this
  omega

theorem last_equal (hs : 5 ≤ h) : pairs h (h-2) = four h := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ h by omega)
  unfold pairs four
  rw [show n+2-1 = n+1 by omega, Nat.add_sub_cancel, show 2*(n+2)-n = n+4 by omega]
  ring

theorem crosses (hs : 5 ≤ h) (pos : 1 ≤ t) (room : t+2 ≤ h) :
    four h < pairs h t ↔ 2*t+6 ≤ h := by
  constructor
  · intro lt
    by_contra no
    have c := crossing hs pos room
    rw [ite_eq_right no, limit_eq] at c
    have := le_max_right (four h) (pairs h t)
    rw [c] at this
    unfold four at lt
    nlinarith
  · intro big
    have d := difference hs room
    have a : (0:ℤ) ≤ ((h : ℤ)-2*t-6)*2^(h-2) := mul_nonneg (by omega) (by positivity)
    have b : (0:ℤ) < (2*h-t)*2^t := mul_pos (by omega) (by positivity)
    omega

/-- Without deletions both requirements only say that the matrix is reduced. -/
theorem products_one (r : ℕ) : pairProducts r 1 = products r 1 := by
  refine Set.Subset.antisymm ?_ (deletion_subset r 1)
  rintro _ ⟨I,J,fi,fj,M,sgn,hr,hc,rank,large,order,-,rfl⟩
  refine ⟨I,J,fi,fj,M,sgn,hr,hc,rank,large,order,?_,rfl⟩
  intro E he
  rw [card_eq_zero.mp (show E.card = 0 by omega),compl_empty]
  exact M.rank_submatrix
    (Equiv.subtypeUnivEquiv (p := fun i : I => i ∈ (univ : Finset I)) mem_univ)
    (Equiv.refl J)

theorem greatest (hs : 5 ≤ h) (pos : 1 ≤ l) (le : l ≤ 2^(h-2)) :
    IsGreatest (products (h+1) l) (max (four h) (pairs h (Nat.clog 2 l))) ∧
    IsGreatest (pairProducts (h+1) l) (max (four h) (pairs h (Nat.clog 2 l))) := by
  rcases pos.eq_or_lt with rfl | two
  · rw [products_one, and_self, Nat.clog_one_right, max_eq_right (zero_wins hs).le]
    exact largest_product h hs
  · have low : 2^(Nat.clog 2 l - 1) < l := Nat.pow_pred_clog_lt_self 2 two
    have high : l ≤ 2^(Nat.clog 2 l) := Nat.le_pow_clog (by norm_num) l
    have cp : 1 ≤ Nat.clog 2 l := Nat.clog_pos (by norm_num) two
    have room : Nat.clog 2 l ≤ h-2 := Nat.clog_le_of_le_pow le
    rw [← limit_eq]
    exact sharp hs cp (by omega) low high

theorem exists_iff (hs : 5 ≤ h) (pos : 1 ≤ l) :
    ((products (h+1) l).Nonempty ↔ l ≤ 2^(h-2)) ∧
    ((pairProducts (h+1) l).Nonempty ↔ l ≤ 2^(h-2)) := by
  have cap : (pairProducts (h+1) l).Nonempty → l ≤ 2^(h-2) := by
    rintro ⟨_,I,J,fi,fj,M,sgn,hr,hc,rank,large,order,safe,_⟩
    exact feasible hs sgn hr hc rank.le large order safe
  exact ⟨⟨fun ⟨p,hp⟩ => cap ⟨p,deletion_subset _ _ hp⟩, fun le => ⟨_,(greatest hs pos le).1.1⟩⟩,
    ⟨cap, fun le => ⟨_,(greatest hs pos le).2.1⟩⟩⟩

end SignProjection.Length
