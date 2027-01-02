module

public import Review.NearFair.CopyPartitionMass

@[expose] public section

/-!
# Exact conditional fair law on the canonical block roots

Adding any event of the root signs to a copy partition multiplies its
fair probability by exactly 2^-defect. This is the finite probability
bridge used by the higher-corank circuit and theta families.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

def copyRootRestriction {n : ℕ} (l : CopyPartition n) (x : Fin n → Bool) : CopyRoot l → Bool :=
  fun i => x i

def copyPatternAndEquiv {n : ℕ} (l : CopyPartition n) (Q : (CopyRoot l → Bool) → Prop) :
    {x : Fin n → Bool // copyPartitionPattern l x ∧ Q (copyRootRestriction l x)} ≃
      {f : CopyRoot l → Bool // Q f} where
  toFun x := ⟨copyRootRestriction l x.val, x.property.2⟩
  invFun f := ⟨((copyPatternEquiv l).symm f.val).val,
    ((copyPatternEquiv l).symm f.val).property, by
      change Q ((copyPatternEquiv l) ((copyPatternEquiv l).symm f.val))
      rw [Equiv.apply_symm_apply]
      exact f.property⟩
  left_inv x := by
    apply Subtype.ext
    exact congrArg (fun y : {x : Fin n → Bool // copyPartitionPattern l x} => y.val)
      ((copyPatternEquiv l).symm_apply_apply ⟨x.val, x.property.1⟩)
  right_inv f := by
    apply Subtype.ext
    exact (copyPatternEquiv l).apply_symm_apply f.val

theorem copyPartition_mass_inter_half {n : ℕ} (l : CopyPartition n)
    (Q : (CopyRoot l → Bool) → Prop) :
    columnMass (1 / 2) (fun x => copyPartitionPattern l x ∧ Q (copyRootRestriction l x)) =
      (1 / 2 : ℝ) ^ copyDefect l * columnMass (1 / 2) Q := by
  have hc := Fintype.card_congr (copyPatternAndEquiv l Q)
  simp only [Fintype.card_subtype] at hc
  rw [columnMass_half, columnMass_half, hc, Fintype.card_fin, card_copyRoot]
  have hp : (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ copyDefect l * (1 / 2 : ℝ) ^ (n - copyDefect l) := by
    rw [← pow_add, Nat.add_sub_of_le (copyDefect_le l)]
  rw [hp]
  ring

end

end NearFair
