module

public import Review.NearFair.Profiles.LeadingSupport
public import Mathlib.Logic.Equiv.Prod

@[expose] public section

/-!
# Exact oriented-pair moments

For a partition consisting of disjoint pairs, independent coordinates
give one factor for each pair. Summing all orientations gives the exact
factor `(a^c+b^c)^k`; no limit or approximation enters this identity.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

theorem columnMass_prod_blocks {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (p : ℝ) (P : ι → (κ → Bool) → Prop) :
    columnMass p (fun x : ι × κ → Bool => ∀ i, P i (fun j => x (i,j))) =
      ∏ i, columnMass p (P i) := by
  let e := (Equiv.curry ι κ Bool).symm
  calc
    columnMass p (fun x : ι × κ → Bool => ∀ i, P i (fun j => x (i,j))) =
        ∑ y : ι → κ → Bool, (∏ i, bernVec p κ (y i)) * ind (∀ i, P i (y i)) := by
      unfold columnMass prob
      rw [← e.sum_comp]
      apply Finset.sum_congr rfl
      intro y _
      change (∏ ij : ι × κ, bern p (y ij.1 ij.2)) * ind (∀ i, P i (y i)) = _
      rw [Fintype.prod_prod_type]
      rfl
    _ = ∑ y : ι → κ → Bool, ∏ i, bernVec p κ (y i) * ind (P i (y i)) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [ind_forall_eq_prod, Finset.prod_mul_distrib]
    _ = ∏ i, columnMass p (P i) := by
      exact (Fintype.prod_sum (fun i x => bernVec p κ x * ind (P i x))).symm

def boolPairEquiv : (Bool × Bool) ≃ (Bool → Bool) where
  toFun x b := if b then x.2 else x.1
  invFun x := (x false, x true)
  left_inv x := by cases x; rfl
  right_inv x := by funext b; cases b <;> rfl

theorem pairAtom_mass (p : ℝ) (b : Bool) :
    columnMass p (fun x : Bool → Bool => x true = xor b (x false)) = pairAtom p b := by
  unfold columnMass prob
  rw [← boolPairEquiv.sum_comp, Fintype.sum_prod_type]
  cases b <;> simp [boolPairEquiv, bernVec, piW, bern, ind, pairAtom] <;> ring

def UnsignedPairsOnly {n : ℕ} (r : UnsignedCopyPartition n) : Prop :=
  Function.Injective (fun i : UnsignedNonroot r => r.val i)

theorem unsignedPairsOnly_iff_signed {n : ℕ} (r : UnsignedCopyPartition n)
    (σ : UnsignedNonroot r → Bool) :
    UnsignedPairsOnly r ↔ CopyPairsOnly (signedCopyPartition r σ) := by
  constructor
  · intro h i hi j hj hij
    exact congrArg Subtype.val (h (a₁ := ⟨i, by simpa [signedCopyPartition, copyParent] using hi⟩)
      (a₂ := ⟨j, by simpa [signedCopyPartition, copyParent] using hj⟩) hij)
  · intro h i j hij
    apply Subtype.ext
    exact h (by simpa [signedCopyPartition, copyParent] using i.property)
      (by simpa [signedCopyPartition, copyParent] using j.property) hij

def unsignedPairEmbedding {n : ℕ} (r : UnsignedCopyPartition n) (h : UnsignedPairsOnly r) :
    (UnsignedNonroot r × Bool) ↪ Fin n where
  toFun x := if x.2 then x.1.val else r.val x.1
  inj' := by
    rintro ⟨i, b⟩ ⟨j, c⟩ he
    cases b <;> cases c
    · have hij : i = j := h he
      exact congrArg (fun t => (t, false)) hij
    · have he' : r.val i = j.val := he
      have hj := r.property.1 i
      rw [he'] at hj
      exact (j.property hj).elim
    · have he' : i.val = r.val j := he
      have hi := r.property.1 j
      rw [← he'] at hi
      exact (i.property hi).elim
    · have hij : i = j := Subtype.ext he
      subst j
      rfl

theorem signedCopyPartition_pair_pattern {n : ℕ} (r : UnsignedCopyPartition n)
    (σ : UnsignedNonroot r → Bool) (x : Fin n → Bool) :
    copyPartitionPattern (signedCopyPartition r σ) x ↔
      ∀ i : UnsignedNonroot r, x i = xor (σ i) (x (r.val i)) := by
  constructor
  · intro h i
    have hi := h i
    simpa [signedCopyPartition, copyParent, copyOrientation, i.property] using hi
  · intro h i
    by_cases hi : r.val i = i
    · simp [signedCopyPartition, copyParent, copyOrientation, hi]
    · simpa [signedCopyPartition, copyParent, copyOrientation, hi] using h ⟨i, hi⟩

theorem signedCopyPartition_pair_mass {n : ℕ} (p : ℝ) (r : UnsignedCopyPartition n)
    (h : UnsignedPairsOnly r) (σ : UnsignedNonroot r → Bool) :
    columnMass p (copyPartitionPattern (signedCopyPartition r σ)) =
      ∏ i : UnsignedNonroot r, pairAtom p (σ i) := by
  let P : (UnsignedNonroot r × Bool → Bool) → Prop :=
    fun x => ∀ i, x (i,true) = xor (σ i) (x (i,false))
  have hp : copyPartitionPattern (signedCopyPartition r σ) =
      (fun x => P (fun i => x (unsignedPairEmbedding r h i))) := by
    funext x
    apply propext
    simpa [P, unsignedPairEmbedding] using signedCopyPartition_pair_pattern r σ x
  rw [hp, columnMass_embedding]
  exact (columnMass_prod_blocks p (fun i x => x true = xor (σ i) (x false))).trans
    (Finset.prod_congr rfl (fun _ _ => pairAtom_mass p _))

theorem signedCopyLevel_pair_power_sum {n k c : ℕ} (p : ℝ)
    (r : UnsignedCopyLevelLabel n k) (h : UnsignedPairsOnly r.val) :
    (∑ σ : UnsignedNonroot r.val → Bool,
      columnMass p (copyPartitionPattern (signedCopyPartition r.val σ)) ^ c) =
      ((p^2+(1-p)^2)^c+(2*p*(1-p))^c)^k := by
  simp_rw [signedCopyPartition_pair_mass p r.val h, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (_ : UnsignedNonroot r.val) (b : Bool) => pairAtom p b ^ c)]
  simp only [pairAtom, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
  rw [Finset.prod_const, Finset.card_univ, card_unsignedNonroot, r.property]
  congr 1
  ring

end

end NearFair
