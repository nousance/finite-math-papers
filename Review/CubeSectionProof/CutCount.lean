module

public import Review.CubeSectionProof.CutExcluded

@[expose] public section
/-!
# A full family of cube-section sizes missing from the graph spectrum

For every fixed d ≥ 3 the lower bound has degree 2^d − 1 in k.
The constant is chosen for a simple injection.
-/
noncomputable section
namespace CubeSections
open Finset CliqueCounts
open scoped Classical

/-- Distinct integers strictly above 2^(k-d) realized by linear sections
in dimension k and by no graph with k vertices. -/
def missedSizes (k d : ℕ) :=
  {y ∈ linearSizes k | 2^(k-d) < y ∧ y ∉ spectrum k}

lemma finite_missed (k d : ℕ) : (missedSizes k d).Finite :=
  (finite_sizes k).subset fun _ h => linear_subset k h.1

namespace Cuts

def price (d : ℕ) :=
  (2 * ((d+1)/2 * (d+1-(d+1)/2)) + 1) * (digitGap d + 1) * 2^d * 2^d

lemma price_pos (d : ℕ) : 0 < price d := by
  unfold price
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    (Nat.two_pow_pos _)) (Nat.two_pow_pos _)

private lemma many {V : Type} [Fintype V] [DecidableEq V] {t m : ℕ}
    {A B : Finset V} (h : Balanced A B) (ht : 0 < t)
    (hm : (2*((#A+1)*#B)+1)*unitSize (Fintype.card V) t ≤ m) :
    t^(2^Fintype.card V-1) ≤ (missedSizes (Fintype.card V+m) (Fintype.card V)).ncard := by
  have cost (j : Choices V t) : Cost m (loss A B j) := (loss_cost ht A B j).pad hm
  have inj : Function.Injective (amount m A B (t := t)) :=
    fun j k he => recover_amount (cost j) (cost k) he
  have hs : Set.range (amount m A B (t := t)) ⊆ missedSizes (Fintype.card V+m) (Fintype.card V) := by
    rintro _ ⟨j,rfl⟩
    exact ⟨in_cube (cost j),by rw [Nat.add_sub_cancel_left]; exact above h (cost j),
      excluded h ht (cost j)⟩
  have hh := Set.ncard_le_ncard hs (finite_missed _ _)
  rwa [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card,choices_card] at hh

theorem prescribed {d t k : ℕ} (hd : 3 ≤ d) (ht : 0 < t) (hk : d+price d*t ≤ k) :
    t^(2^d-1) ≤ (missedSizes k d).ncard := by
  have hp : (d+1)/2 - 1 ≤ #(univ : Finset (Fin d)) := by
    rw [card_univ,Fintype.card_fin]
    omega
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq hp
  have hb : #(Aᶜ) = d+1-(d+1)/2 := by rw [card_compl,Fintype.card_fin,ha]; omega
  have bal : Balanced A Aᶜ :=
    ⟨disjoint_compl_right,by simp,by omega,by omega,by omega⟩
  have hm : (2*((#A+1)*#(Aᶜ))+1)*unitSize (Fintype.card (Fin d)) t ≤ k-d := by
    rw [Fintype.card_fin,hb,show #A+1 = (d+1)/2 by omega]
    have he : (2*((d+1)/2*(d+1-(d+1)/2))+1)*unitSize d t = price d*t := by
      unfold price unitSize
      ring
    omega
  simpa [Nat.add_sub_of_le (show d ≤ k by omega)] using many bal ht hm

end Cuts

theorem missed_lower (k d : ℕ) (hd : 3 ≤ d) :
    ((k-d)/Cuts.price d)^(2^d-1) ≤ (missedSizes k d).ncard := by
  by_cases ht : 0 < (k-d)/Cuts.price d
  · have h := Nat.mul_div_le (k-d) (Cuts.price d)
    have hp := Nat.mul_pos (Cuts.price_pos d) ht
    exact Cuts.prescribed hd ht (by omega)
  have hn : 2^d-1 ≠ 0 := by have := Nat.lt_two_pow_self (n := d); omega
  rw [Nat.eq_zero_of_not_pos ht,zero_pow hn]
  exact Nat.zero_le _

end CubeSections
