module

public import Review.BinaryProductProof.LongInduction
public import Review.BinaryProductProof.LongDistance

@[expose] public section

/-! # Sharp products subject to deletion or pair separation -/

noncomputable section
namespace SignProjection.Length

open Finset Hierarchy Spectrum
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]
variable {A : Matrix I J ℝ} {h t l : ℕ}

def unpaired (A : Matrix I J ℝ) (E : Finset I) := univ.filter fun j =>
  ¬ ∃ k, k ≠ j ∧ Labels.Same (remaining A E).transpose j k

/-- The same rows work for every column except the designated singles. -/
theorem common (hs : 5 ≤ h) (ht : 1 ≤ t) (room : t+2 ≤ h)
    (sgn : ∀ i j, IsSign (A i j)) (hr : Reduced A.row) (hc : Reduced A.col)
    (rank : A.rank ≤ h+1) (large : h+2 ≤ Fintype.card J)
    (order : Fintype.card J ≤ Fintype.card I)
    (big : limit h t < Fintype.card I * Fintype.card J) :
    ∃ E : Finset I, E.card ≤ 2^(t-1) ∧ (unpaired A E).card ≤ t-1 := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  by_cases tiny : Fintype.card I ≤ 2^(t-1)
  · refine ⟨univ,by rwa [card_univ],?_⟩
    have none : unpaired A univ = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨k,_,hne⟩ := exists_mem_notMem_of_card_lt_card
        (show #({j} : Finset J) < #(univ : Finset J) by rw [card_univ,card_singleton]; omega)
      apply (mem_filter.mp hj).2
      refine ⟨k,fun e => hne (e ▸ mem_singleton_self k),false,?_⟩
      intro i
      exact (mem_compl.mp i.property (mem_univ _)).elim
    rw [none,card_empty]
    omega
  apply to_rows A sgn hr hc ht (by omega)
  intro S a b bound
  exact all_scales h S t hs ht room (bound.trans rank) (by omega) (by omega) (by rwa [a,b])

def Separated (A : Matrix I J ℝ) (l : ℕ) : Prop :=
  ∀ E : Finset I, E.card < l → ∀ j k, k ≠ j → ¬ Labels.Same (remaining A E).transpose j k

lemma of_survival (hc : Reduced A.col) (safe : Survives A l) : Separated A l := by
  intro E small j k ne collide
  have q := collisions_drop hc E ne collide
  exact (ne_of_lt q) (safe E small)

theorem separated_cap (hs : 5 ≤ h) (ht : 1 ≤ t) (room : t+2 ≤ h)
    (sgn : ∀ i j, IsSign (A i j)) (hr : Reduced A.row) (hc : Reduced A.col)
    (rank : A.rank ≤ h+1) (large : h+2 ≤ Fintype.card J)
    (order : Fintype.card J ≤ Fintype.card I)
    (length : 2^(t-1) < l) (safe : Separated A l) :
    Fintype.card I * Fintype.card J ≤ limit h t := by
  by_contra! big
  obtain ⟨E,size,few⟩ := common hs ht room sgn hr hc rank large order big
  have lonely : unpaired A E = univ := by
    apply eq_univ_of_forall
    intro j
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro ⟨k,ne,same⟩
    exact safe E (size.trans_lt length) j k ne same
  rw [lonely,card_univ] at few
  omega

def pairProducts (r l : ℕ) : Set ℕ :=
  {p | ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (A : Matrix I J ℝ),
    (∀ i j, IsSign (A i j)) ∧ Reduced A.row ∧ Reduced A.col ∧ A.rank = r ∧
    r < Fintype.card J ∧ Fintype.card J ≤ Fintype.card I ∧ Separated A l ∧
    p = Fintype.card I * Fintype.card J}

lemma deletion_subset (r l : ℕ) : products r l ⊆ pairProducts r l := by
  rintro _ ⟨I,J,fi,fj,M,sgn,hr,hc,rank,large,order,safe,rfl⟩
  exact ⟨I,J,fi,fj,M,sgn,hr,hc,rank,large,order,of_survival hc safe,rfl⟩

/-- A single construction with two choices for the number of singles
realizes both candidate endpoints, even under the stronger condition. -/
lemma attained (hs : 5 ≤ h) (room : t+2 ≤ h) (pos : 1 ≤ l)
    (allowed : l ≤ 2^t) : limit h t ∈ products (h+1) l := by
  have four := Witness.attain hs (m:=h-2) (by omega) pos
    (allowed.trans (Nat.pow_le_pow_right (by decide) (by omega : t ≤ h-2)))
  have pair := Witness.attain hs room pos allowed
  rw [show 2*h-(h-2) = h+2 by omega,Boundary.lower_end hs] at four
  rw [Boundary.value,show 2*h-(2*h-t) = t by omega] at pair
  unfold limit cutoff
  exact (max_choice _ _).elim (fun e => e.symm ▸ four) (fun e => e.symm ▸ pair)

/-- Protecting the rank and preventing just two columns from becoming
equal up to sign give the same optimum at every positive dyadic scale. -/
theorem sharp (hs : 5 ≤ h) (ht : 1 ≤ t) (room : t+2 ≤ h)
    (low : 2^(t-1) < l) (high : l ≤ 2^t) :
    IsGreatest (products (h+1) l) (limit h t) ∧
    IsGreatest (pairProducts (h+1) l) (limit h t) := by
  have mem := attained hs room ((Nat.zero_le _).trans_lt low) high
  have bound : limit h t ∈ upperBounds (pairProducts (h+1) l) := by
    rintro _ ⟨I,J,fi,fj,A,sgn,hr,hc,rank,large,order,safe,rfl⟩
    exact separated_cap hs ht room sgn hr hc rank.le large order low safe
  have sub := deletion_subset (h+1) l
  exact ⟨⟨mem,fun _ hp => bound (sub hp)⟩,sub mem,bound⟩

end SignProjection.Length
