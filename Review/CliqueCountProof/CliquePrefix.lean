module

public import Review.CliqueCountProof.CliqueFibres
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
/-!
# Recovering high digits with at most one carry

In the complementary graph the tail is a clique. We can discard any
outside choices losing more than q neighbours there. The retained terms
are exactly those reconstructed by the finite descriptions of the outside part.
-/
noncomputable section
namespace CliqueCounts
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {C : Finset V}

theorem one_carry (hc : G.IsClique (C : Set V)) (q : ℕ) (hq : q ≤ Fintype.card V)
    (keep : Finset V → Prop)
    (lost : ∀ S ∈ outside G C, ¬keep S → #(common G C S) + (q+1) ≤ #C) :
    let a := ∑ S ∈ outside G C with keep S, 2 ^ #(common G C S)
    let d := 2^(Fintype.card V - q)
    2 * (#(cliques G) - a) ≤ d ∧
      ∃ c ≤ 1, #(cliques G) / d = a / d + c := by
  let D := (outside G C).filter fun S => ¬keep S
  let f := fun S => (2:ℕ) ^ #(common G C S)
  have span : D ⊆ Cᶜ.powerset := by
    intro S hs
    have hd := (mem_outside.mp (mem_filter.mp hs).1).2
    exact mem_powerset.mpr fun _ hi => mem_compl.mpr (disjoint_left.mp hd hi)
  have hj : (∑ S ∈ D, f S) * 2^(q+1) ≤ 2^(Fintype.card V) := by
    rw [sum_mul]
    calc
      _ ≤ #D • (2:ℕ)^#C := by
        apply sum_le_card_nsmul
        intro S hs
        obtain ⟨hs,hn⟩ := mem_filter.mp hs
        dsimp [f]
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (lost S hs hn)
      _ ≤ #(Cᶜ.powerset) * (2:ℕ)^#C := by
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_card span)
      _ = _ := by rw [card_powerset,card_compl,Nat.pow_sub_mul_pow _ (card_le_univ C)]
  have hd : 2 * (∑ S ∈ D, f S) ≤ 2^(Fintype.card V-q) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos q)
    rw [Nat.pow_sub_mul_pow _ hq, mul_comm 2, mul_assoc, ← pow_succ']
    exact hj
  have hlt : ∑ S ∈ D, f S < 2^(Fintype.card V-q) := by
    have := Nat.two_pow_pos (Fintype.card V-q)
    omega
  dsimp only
  rw [core_sum hc,← sum_filter_add_sum_filter_not (outside G C) keep f]
  constructor
  · rw [Nat.add_sub_cancel_left]
    exact hd
  · rw [Nat.add_div (Nat.two_pow_pos _),Nat.div_eq_of_lt hlt,add_zero]
    split
    · exact ⟨1,le_rfl,rfl⟩
    · exact ⟨0,by decide,rfl⟩

end CliqueCounts
