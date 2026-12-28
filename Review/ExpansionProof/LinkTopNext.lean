module

public import Review.ExpansionProof.PartitionPolynomial

@[expose] public section

/-! # The coefficient immediately below maximum support

On 2t+1 active coordinates partitioned into t blocks, each block has
size at least two. Exactly one has size three. Marking any member of
that triple and deleting it yields an assignment of 2t labels to pairs.
-/

noncomputable section
namespace FiniteMath.Boundary.Links

open Finset Expansion Expansion.Partition Expansion.Sixth.Triples
open scoped Classical

namespace Triple

variable {n t : ℕ}

def size (f : Fin n → Fin t) (j : Fin t) : ℕ :=
  (univ.filter fun i => f i = j).card

theorem size_remove (f : Fin (n+1) → Fin t) (i : Fin (n+1)) (j : Fin t) :
    size f j = (if f i = j then 1 else 0) + size (f ∘ i.succAbove) j := by
  rw [size, size, card_filter, card_filter, Fin.sum_univ_succAbove _ i]
  rfl

theorem sizes {f : Fin (2*t+1) → Fin t} (hf : f ∈ assignments (2*t+1) t) :
    ∃ j : Fin t, ∀ l, size f l = 2 + if l = j then 1 else 0 := by
  have hl (j : Fin t) : 2 ≤ size f j := (mem_filter.mp hf).2 j
  have hs : ∑ j, size f j = 2*t+1 := by
    unfold size
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  obtain ⟨j, hj⟩ : ∃ j, 2 < size f j := by
    by_contra! h
    have hh : ∑ j, size f j ≤ ∑ _ : Fin t, 2 :=
      sum_le_sum fun j _ => h j
    rw [hs, sum_const, card_fin, smul_eq_mul] at hh
    omega
  have hle (l : Fin t) (_ : l ∈ univ) : 2 + (if l = j then 1 else 0) ≤ size f l := by
    by_cases h : l = j
    · subst l
      simpa using Nat.succ_le_of_lt hj
    · simpa [h] using hl l
  have he : (∑ l, (2 + if l = j then 1 else 0)) = ∑ l, size f l := by
    rw [hs, sum_add_distrib, sum_const, card_fin, smul_eq_mul, mul_comm]
    simp
  exact ⟨j, fun l => ((sum_eq_sum_iff_of_le hle).mp he l (mem_univ l)).symm⟩

/-- Deleting i must leave at least two labels in every block. -/
def removable (f : Fin (n+1) → Fin t) (i : Fin (n+1)) : Prop :=
  f ∘ i.succAbove ∈ assignments n t

theorem card_removable {f : Fin (2*t+1) → Fin t} (hf : f ∈ assignments (2*t+1) t) :
    (univ.filter (removable f)).card = 3 := by
  obtain ⟨j, hj⟩ := sizes hf
  have he : univ.filter (removable f) = univ.filter (fun i => f i = j) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h
      have hl : 2 ≤ size (f ∘ i.succAbove) (f i) := (mem_filter.mp h).2 _
      have hs := size_remove f i (f i)
      rw [hj, ite_eq_left rfl] at hs
      by_contra hn
      rw [ite_eq_right hn] at hs
      omega
    · intro hi
      refine mem_filter.mpr ⟨mem_univ _, fun l => ?_⟩
      change 2 ≤ size (f ∘ i.succAbove) l
      have hs := size_remove f i l
      simp only [hj l, hi, eq_comm (a := j) (b := l)] at hs
      omega
  rw [he]
  change size f j = 3
  rw [hj, ite_eq_left rfl]

theorem card_for_mark (n t : ℕ) (i : Fin (n+1)) :
    ((assignments (n+1) t).filter (fun f => removable f i)).card =
      t * (assignments n t).card := by
  have h : (univ ×ˢ assignments n t : Finset (Fin t × (Fin n → Fin t))).card =
      t * (assignments n t).card := by rw [card_product, card_fin]
  rw [← h]
  refine card_equiv (Fin.insertNthEquiv (fun _ => Fin t) i).symm fun f => ?_
  rw [mem_filter, mem_product, Fin.insertNthEquiv_symm_apply, and_iff_right (mem_univ _)]
  change (f ∈ assignments (n+1) t ∧ removable f i) ↔ removable f i
  refine and_iff_right_of_imp fun hr => mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩
  change 2 ≤ size f j
  rw [size_remove f i]
  exact (show 2 ≤ size (f ∘ i.succAbove) j from (mem_filter.mp hr).2 j).trans
    (Nat.le_add_left _ _)

theorem assignments_next (t : ℕ) :
    3 * (assignments (2*t+1) t).card =
      (2*t+1) * (t * (assignments (2*t) t).card) := by
  calc
    _ = ∑ f ∈ assignments (2*t+1) t, (univ.filter (removable f)).card := by
      rw [sum_eq_card_nsmul (b := 3) (fun _ hf => card_removable hf), smul_eq_mul, mul_comm]
    _ = ∑ i : Fin (2*t+1), ((assignments (2*t+1) t).filter (fun f => removable f i)).card := by
      simp only [card_filter]
      exact sum_comm
    _ = _ := by simp only [card_for_mark, sum_const, card_fin, smul_eq_mul]

end Triple

/-- One triple and k−2 pairs give the second coefficient of the signed
partition count in the binomial basis. -/
theorem aCoeff_next {k : ℕ} (hk : 2 ≤ k) :
    3 * (k - 2).factorial * aCoeff k (2*k-1) = 2 * (2*k-1).factorial := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let t := u + 1
  rw [show 2 * (u + 2) - 1 = 2*t+1 by unfold t; omega]
  have hp := presentation_count (m := 2*t + 1) (k := t) (t := u+2) (by unfold t; omega)
  have h : 3 * t.factorial * aCoeff (u+2) (2*t+1) = t * (2 * (2*t+1).factorial) := by
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ t)
    calc
      _ = 3 * (aCoeff (u+2) (2*t+1) * (t.factorial * 2 ^ t)) := by ring
      _ = 3 * (assignments (2*t+1) t).card * 2^(2*t+1) := by rw [← hp, mul_assoc]
      _ = (2*t+1) * (t * (assignments (2*t) t).card) * (2^t * 2^t * 2) := by
        rw [Triple.assignments_next, ← pow_add, ← two_mul, pow_succ]
      _ = t * (2 * ((2*t+1) * ((assignments (2*t) t).card * 2^t))) * 2^t := by ring
      _ = _ := by rw [Pairs.count, Nat.factorial_succ]
  rw [Nat.add_sub_cancel]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < t by unfold t; omega)
  rw [← h, show t.factorial = t * u.factorial from Nat.factorial_succ u]
  ring

end FiniteMath.Boundary.Links
end
