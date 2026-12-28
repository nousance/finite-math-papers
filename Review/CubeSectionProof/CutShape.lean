module

public import Review.CubeSectionProof.BipartiteCut

@[expose] public section
/-!
# A unique maximum cut and a cluster of d+1 small cuts
-/
noncomputable section
namespace CubeSections.Cuts
open Finset
open scoped Classical

private lemma positive {p q u v : ℕ} (hp : p ≤ q) (hu : u < p) (hv : v ≤ q)
    (hn : u+v ≠ 0) : p ≤ cross p q u v := by
  unfold cross
  by_cases hz : u = 0
  · subst u
    simpa using Nat.le_mul_of_pos_right p (by omega : 0 < v)
  have h1 := Nat.le_mul_of_pos_left v (show 0 < p-u by omega)
  have h2 := Nat.le_mul_of_pos_left (q-v) (show 0 < u by omega)
  omega

private lemma opposite {p q u v : ℕ} (hu : u < p) (hv : v ≤ q) :
    cross p q u v + cross p q u (q-v) = p*q := by
  unfold cross
  rw [Nat.sub_sub_self hv]
  calc
    _ = ((p-u)+u) * ((q-v)+v) := by ring
    _ = p*q := by rw [Nat.sub_add_cancel hu.le,Nat.sub_add_cancel hv]

variable {V : Type} [Fintype V] [DecidableEq V] {A B S : Finset V}

/-- Add the fixed zero to A. -/
structure Balanced (A B : Finset V) : Prop where
  disj : Disjoint A B
  all : A ∪ B = univ
  left : 1 ≤ #A
  ge : #A+1 ≤ #B
  le : #B ≤ #A+2

namespace Balanced

variable (h : Balanced A B)
include h

private lemma split (S : Finset V) : #(A ∩ S) + #(B ∩ S) = #S := by
  have hd : Disjoint (A ∩ S) (B ∩ S) :=
    h.disj.mono inter_subset_left inter_subset_left
  rw [← card_union_of_disjoint hd,← union_inter_distrib_right,h.all,univ_inter]

theorem total : #A + #B = Fintype.card V := by simpa using h.split univ

lemma min (hn : S ≠ ∅) : #A+1 ≤ cut A B S :=
  positive h.ge (Nat.lt_succ_of_le (card_le_card inter_subset_left)) (card_le_card inter_subset_left)
    (by rw [h.split S]; exact card_ne_zero.mpr (ne_empty_iff_nonempty.mp hn))

lemma peak : cut A B B = (#A+1)*#B := by
  simp [cut,cross,disjoint_iff_inter_eq_empty.mp h.disj]

lemma gap (hne : S ≠ B) : cut A B S + (#A+1) ≤ (#A+1)*#B := by
  have ha : #(A ∩ S) < #A+1 := Nat.lt_succ_of_le (card_le_card inter_subset_left)
  have hb : #(B ∩ S) ≤ #B := card_le_card inter_subset_left
  have hn : #(A ∩ S) + (#B - #(B ∩ S)) ≠ 0 := by
    intro he
    have hs := h.split S
    have hB : B ∩ S = B := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact hne (eq_of_subset_of_card_le (by rw [← hB]; exact inter_subset_right) (by omega)).symm
  unfold cut
  rw [← opposite ha hb]
  exact Nat.add_le_add_left (positive h.ge ha (Nat.sub_le _ _) hn) _

lemma small (S : Finset V) (hs : #S = 1 ∨ S = univ) : cut A B S ≤ #B := by
  have hp := h.ge
  rcases hs with hs|rfl
  · have ht := h.split S
    unfold cut cross
    rcases (show (#(A ∩ S) = 1 ∧ #(B ∩ S) = 0) ∨ (#(A ∩ S) = 0 ∧ #(B ∩ S) = 1) by omega)
      with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [ha,hb,hp]
  · simp [cut,cross]

lemma size : 3 ≤ Fintype.card V := by
  have := h.left
  have := h.ge
  have := h.total
  omega

end Balanced

def close (V : Type) [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  insert univ (univ.image fun i : V => {i})

lemma close_size (h : 3 ≤ Fintype.card V) : #(close V) = Fintype.card V+1 := by
  have hn : univ ∉ univ.image (fun i : V => {i}) := by
    intro hm
    obtain ⟨i,_,he⟩ := mem_image.mp hm
    have ht := congrArg card he
    rw [card_singleton,card_univ] at ht
    omega
  rw [close,card_insert_of_notMem hn,card_image_of_injective _ singleton_injective,card_univ]

lemma near (h : Balanced A B) (hs : S ∈ close V) :
    S ≠ ∅ ∧ cut A B S ≤ #B := by
  rcases mem_insert.mp hs with rfl|hi
  · have hc := h.size
    exact ⟨ne_empty_iff_nonempty.mpr (card_ne_zero.mp (by rw [card_univ]; omega)),h.small _ (.inr rfl)⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp hi
  exact ⟨by simp,h.small _ (.inl (card_singleton i))⟩

end CubeSections.Cuts
