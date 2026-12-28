module

public import Review.CubeSectionProof.CutCluster

@[expose] public section
/-!
# Turning the cut costs into separated binary digits
-/
noncomputable section
namespace CubeSections.Cuts
open Finset CliqueCounts
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {A B : Finset V} {m t : ℕ}
  {j k : Choices V t}

def places (m : ℕ) (A B : Finset V) (j : Choices V t) :=
  univ.image fun S => m - loss A B j S

def amount (m : ℕ) (A B : Finset V) (j : Choices V t) :=
  binarySum (places m A B j)

lemma recover_place (hj : Cost m (loss A B j)) (hk : Cost m (loss A B k))
    {S T : Finset V} (he : m-loss A B j S = m-loss A B k T) :
    S = T ∧ loss A B j S = loss A B k T := by
  have hl : loss A B j S = loss A B k T := by have := hj.bound S; have := hk.bound T; omega
  exact ⟨recover_label hl,hl⟩

lemma recover_amount (hj : Cost m (loss A B j)) (hk : Cost m (loss A B k))
    (he : amount m A B j = amount m A B k) : j = k := by
  have hp : places m A B j = places m A B k := Digits.unique he
  apply recover_loss (A := A) (B := B)
  funext S
  have hm : m-loss A B j S ∈ places m A B j := mem_image.mpr ⟨S,mem_univ _,rfl⟩
  rw [hp] at hm
  obtain ⟨T,_,h⟩ := mem_image.mp hm
  obtain ⟨rfl,h⟩ := recover_place hj hk h.symm
  exact h

lemma place_inj (hj : Cost m (loss A B j)) :
    Function.Injective (fun S => m - loss A B j S) := fun _ _ he => (recover_place hj hj he).1

lemma in_cube (hj : Cost m (loss A B j)) :
    amount m A B j ∈ linearSizes (Fintype.card V+m) := by
  rw [amount,binarySum,places,sum_image (place_inj hj).injOn]
  exact hj.value

lemma top_place (m : ℕ) (A B : Finset V) (j : Choices V t) : m ∈ places m A B j :=
  mem_image.mpr ⟨∅,mem_univ _,by simp⟩

lemma above (h : Balanced A B) (hj : Cost m (loss A B j)) :
    2^m < amount m A B j := by
  have hn : B ≠ ∅ := ne_empty_iff_nonempty.mpr (card_pos.mp (by have := h.ge; omega))
  apply Digits.large (top_place m A B j) (a := m-loss A B j B)
    (mem_image.mpr ⟨B,mem_univ _,rfl⟩)
  intro he
  apply hn
  apply place_inj hj
  simpa using he

lemma places_separated (hj : Cost m (loss A B j)) :
    Separated (places m A B j) (digitGap (Fintype.card V)) := by
  intro x hx y hy h
  obtain ⟨S,_,rfl⟩ := mem_image.mp hx
  obtain ⟨T,_,rfl⟩ := mem_image.mp hy
  have := hj.bound S
  have := hj.bound T
  have := loss_spacing (show loss A B j T < loss A B j S by omega)
  omega

theorem excluded (h : Balanced A B) (ht : 0 < t) (hj : Cost m (loss A B j)) :
    amount m A B j ∉ spectrum (Fintype.card V+m) := by
  let U := unitSize (Fintype.card V) t
  let lo := 2*U*(#A+1)
  let hi := lo + 3*U
  apply not_spectrum (d := Fintype.card V) (a := m-loss A B j B)
    (b := m-hi) (c := m-lo)
  · rw [Nat.add_sub_cancel_left]
    exact above h hj
  · rw [places,card_image_iff.mpr (place_inj hj).injOn,card_univ,Fintype.card_finset]
  · exact places_separated hj
  · exact mem_image.mpr ⟨B,mem_univ _,rfl⟩
  · intro i hi' hne
    obtain ⟨S,_,rfl⟩ := mem_image.mp hi'
    have hgap : loss A B j S + 3*U < loss A B j B :=
      h.loss_gap ht j (fun e => hne (by rw [e]))
    have := hj.bound B
    unfold hi
    omega
  · rw [Nat.add_sub_cancel_left]
    intro i hi' hne
    obtain ⟨S,_,rfl⟩ := mem_image.mp hi'
    exact Nat.sub_le_sub_left (h.loss_min j (by rintro rfl; simp at hne)) _
  · rw [Nat.add_sub_cancel_left]
    let f := fun S => m-loss A B j S
    have sub : (close V).image f ⊆ (places m A B j).filter (fun i => m-hi ≤ i ∧ i < m) := by
      intro i hi'
      obtain ⟨S,hs,rfl⟩ := mem_image.mp hi'
      refine mem_filter.mpr ⟨mem_image.mpr ⟨S,mem_univ _,rfl⟩,
        Nat.sub_le_sub_left (h.loss_high ht j hs) _,?_⟩
      exact lt_of_le_of_ne (Nat.sub_le _ _) (fun he =>
        (near h hs).1 (place_inj hj (a₁ := S) (a₂ := ∅) (by simpa [f] using he)))
    have hc := card_le_card sub
    rw [card_image_iff.mpr (place_inj hj).injOn,close_size h.size] at hc
    exact hc

end CubeSections.Cuts
