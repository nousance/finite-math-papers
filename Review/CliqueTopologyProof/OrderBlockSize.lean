module

public import Review.CliqueTopologyProof.OrderBlockSwitch
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! # The number of antichains that meet a block -/

noncomputable section
namespace CliqueTopology

open Finset
open scoped Classical

variable {C X : Type} {ℓ t g : ℕ}

/-- The bound for the number of antichains that meet a block. -/
def blockBound (h ℓ t g : ℕ) : ℕ :=
  (2*t+1) * 2^(h+2^ℓ+2*t-1) * ∏ p : Names ℓ g, (1 + 2^weight t p)

theorem off_sum (ht : 1 ≤ t) :
    ∑ J ∈ (range (2*t)).powerset, 2^off t J = (2*t+1) * 2^(2*t-1) := by
  have h := subsets_sum (t := t) (2*t) id (fun i j hij _ => hij) fun i hi => by simp; omega
  rw [image_id] at h
  rw [h, sum_congr rfl fun i hi => by
    rw [id, ← pow_add, show i + (2*t-1-i) = 2*t-1 by have := mem_range.mp hi; omega]]
  simp
  ring

theorem weight_choice : ∑ A : Finset (Names ℓ g), 2^(∑ p ∈ Aᶜ, weight t p) =
    ∏ p : Names ℓ g, (1 + 2^weight t p) := by
  rw [Fintype.prod_add]
  refine sum_congr rfl fun A _ => ?_
  rw [prod_const_one, one_mul, prod_pow_eq_pow_sum]

theorem all_le (h : ℕ) (ht : 1 ≤ t) (c : ℕ → ℕ → Bool) :
    blockAll h ℓ t g c ≤ blockBound h ℓ t g := by
  have term (A : Finset (Names ℓ g)) (J : Finset ℕ) :
      2^seen h t c A J ≤ 2^(h+2^ℓ) * 2^off t J * 2^(∑ p ∈ Aᶜ, weight t p) := by
    rw [← pow_add, ← pow_add]
    refine Nat.pow_le_pow_right two_pos ?_
    have : inside t c A J ≤ 2^ℓ := (card_filter_le _ _).trans (card_range _).le
    unfold seen
    omega
  calc blockAll h ℓ t g c
      ≤ ∑ A : Finset (Names ℓ g), ∑ J ∈ (range (2*t)).powerset,
          2^(h+2^ℓ) * 2^off t J * 2^(∑ p ∈ Aᶜ, weight t p) :=
        sum_le_sum fun A _ => sum_le_sum fun J _ => term A J
    _ = blockBound h ℓ t g := by
        simp_rw [← sum_mul, ← mul_sum, weight_choice, off_sum ht]
        unfold blockBound
        rw [Nat.add_sub_assoc (by omega : 1 ≤ 2*t), pow_add 2 (h+2^ℓ) (2*t-1)]
        ring

/-- The lemma on the size of a block, as in the paper. -/
theorem block_size [Fintype C] [Fintype X] (_ : 1 ≤ ℓ) (ht : 1 ≤ t) (_ : ℓ ≤ 2^g)
    {F : Frame C X} {h : ℕ} {group : C → Group ℓ t g} {at_ : Block ℓ t g → X}
    {c : ℕ → ℕ → Bool} (block : IsBlock F h group at_ c) (p : Block ℓ t g) :
    F.part (F.same (at_ p)) ≤ blockBound h ℓ t g := by
  rw [same_eq block]
  exact (Nat.le_add_right _ _).trans ((block_part block).le.trans (all_le h ht c))

/-- A simple bound: points that see only the first `m` core points. -/
theorem Frame.part_le {κ : ℕ} (F : Frame (Fin κ) X) (R : Finset X) (m : ℕ)
    (low : ∀ x ∈ R, ∀ c ∈ F.sees x, c.val < m) : F.part R ≤ 2^(#R + m) := by
  unfold part
  calc ∑ S ∈ R.powerset with S.Nonempty, 2^#(F.common S)
      ≤ ∑ S ∈ R.powerset with S.Nonempty, 2^m := by
        refine sum_le_sum fun S hS => Nat.pow_le_pow_right two_pos ?_
        obtain ⟨hS, x, hx⟩ := mem_filter.mp hS
        have sub : (F.common S).map Fin.valEmbedding ⊆ range m := by
          intro i hi
          obtain ⟨c, hc, rfl⟩ := mem_map.mp hi
          exact mem_range.mpr (low x (mem_powerset.mp hS hx) c (F.mem_common.mp hc x hx))
        simpa using card_le_card sub
    _ ≤ ∑ S ∈ R.powerset, 2^m := sum_le_sum_of_subset (filter_subset _ _)
    _ = 2^(#R + m) := by rw [sum_const, card_powerset, smul_eq_mul, pow_add]

end CliqueTopology
