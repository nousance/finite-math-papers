module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# Growth of repeated sums

If a sumset stabilizes it is a subgroup. Before stabilization the next three
additions contain a whole translate of the original set outside the old ball.
All natural multiples of finsets use repeated pointwise addition.
-/

namespace FiniteMath.Review.ExpansionIndex.Volume

open scoped Pointwise
open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma add_nsmul_subset_of_stable {S H : Finset G}
    (h : S + H ⊆ S) (j : ℕ) : S + j • H ⊆ S := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [succ_nsmul, ← add_assoc]
    exact (Finset.add_subset_add_right ih).trans h

private lemma strict_growth {H : Finset G} {k : ℕ}
    (hzero : 0 ∈ H) (hsymm : -H = H) (hcard : 2 < H.card)
    (hsmall : ∀ K : AddSubgroup G, (K : Set G) ⊆ ↑(k • H) → Nat.card K ≤ 2)
    (j : ℕ) (hj : j ≤ k) : ¬ (j + 1) • H ⊆ j • H := by
  intro hstable
  rw [succ_nsmul] at hstable
  let S := j • H
  have hz : 0 ∈ S := Finset.zero_mem_nsmul hzero
  have ha : S + S ⊆ S := add_nsmul_subset_of_stable hstable j
  have hn : -S = S := by
    unfold S
    rw [← neg_nsmul, hsymm]
  have hsub : H ⊆ S := by
    intro x hx
    exact hstable (by simpa only [zero_add] using Finset.add_mem_add hz hx)
  let K : AddSubgroup G :=
    { carrier := ↑S
      zero_mem' := hz
      add_mem' := fun hx hy => ha (Finset.add_mem_add hx hy)
      neg_mem' := fun hx => hn ▸ Finset.neg_mem_neg (show _ ∈ S from hx) }
  have hK : Nat.card K = S.card := Nat.card_eq_finsetCard S
  have hKle : Nat.card K ≤ 2 :=
    hsmall K (fun _ hx => Finset.nsmul_subset_nsmul_right hzero hj hx)
  rw [hK] at hKle
  exact (not_le.mpr hcard) ((Finset.card_le_card hsub).trans hKle)

private lemma card_three_more {H : Finset G} {k : ℕ}
    (hzero : 0 ∈ H) (hsymm : -H = H) (hcard : 2 < H.card)
    (hsmall : ∀ K : AddSubgroup G, (K : Set G) ⊆ ↑(k • H) → Nat.card K ≤ 2)
    (j : ℕ) (hj : j + 3 ≤ k) :
    (j • H).card + H.card ≤ ((j + 3) • H).card := by
  obtain ⟨x, hx, hx'⟩ := Finset.not_subset.mp
    (strict_growth hzero hsymm hcard hsmall (j + 1) (by omega))
  have hd : Disjoint (j • H) (H.image (fun y => x + y)) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz him
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp him
    have hneg : -y ∈ H := by
      exact hsymm ▸ Finset.neg_mem_neg hy
    apply hx'
    rw [succ_nsmul]
    simpa only [add_neg_cancel_right] using Finset.add_mem_add hz hneg
  have hsub : (j • H) ∪ H.image (fun y => x + y) ⊆ (j + 3) • H := by
    refine Finset.union_subset (Finset.nsmul_subset_nsmul_right hzero (by omega)) ?_
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    rw [show j + 3 = (j + 1 + 1) + 1 by omega, succ_nsmul]
    exact Finset.add_mem_add hx hy
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective H (fun _ _ h => add_left_cancel h)] at hc
  exact hc

/-- A symmetric finite set containing zero gains at least one disjoint
translate per three additions as long as the final sumset contains no
additive subgroup of cardinality greater than two. -/
theorem card_sumset_of_no_large_subgroup (H : Finset G) (k : ℕ)
    (hzero : 0 ∈ H) (hsymm : -H = H) (hcard : 2 < H.card)
    (hsmall : ∀ K : AddSubgroup G, (K : Set G) ⊆ ↑(k • H) → Nat.card K ≤ 2) :
    k / 3 * H.card ≤ (k • H).card := by
  have bound (m : ℕ) (hm : 3 * m ≤ k) : m * H.card ≤ ((3 * m) • H).card := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ] at hm
      rw [Nat.succ_mul, Nat.mul_succ]
      exact (Nat.add_le_add_right (ih (by omega)) _).trans
        (card_three_more hzero hsymm hcard hsmall (3 * m) hm)
  have hk : 3 * (k / 3) ≤ k := by omega
  exact (bound (k / 3) hk).trans (Finset.card_le_card
    (Finset.nsmul_subset_nsmul_right hzero hk))

#print axioms card_sumset_of_no_large_subgroup

end FiniteMath.Review.ExpansionIndex.Volume
