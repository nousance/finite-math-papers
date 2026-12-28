module

public import Review.MarginGoodProof.Masks

@[expose] public section

/-! # The estimate for many masks, in counting form -/

noncomputable section
namespace MarginGood
open Finset Smooth
open scoped BigOperators Classical

/-- Boolean masks and masks over the field with two elements. -/
def cubeEquiv (I : Type*) : (I → Bool) ≃ Cube I := Equiv.arrowCongr (Equiv.refl I)
  { toFun := fun b => if b then 1 else 0
    invFun := fun z => decide (z = 1)
    left_inv := by decide
    right_inv := by decide }

lemma pr_card {X : Type*} [Fintype X] (p : X → Prop) :
    pr p = (#{x | p x} : ℝ) / Fintype.card X := by
  unfold pr flag
  rw [Fintype.expect_eq_sum_div_card, sum_boole]

lemma sum_cube {G I : Type*} [AddCommGroup G] [Fintype I] (v : I → G) (x : I → Bool) :
    binarySum v (cubeEquiv I x) = ∑ i, if x i then v i else 0 := by
  unfold binarySum
  apply sum_congr rfl
  intro i _
  cases h : x i <;> simp [cubeEquiv, h, ZMod.val_one]

lemma killed {r : ℕ} (t : Fin r → ℕ) (g : (l : Fin r) → ZMod (2 ^ t l)) :
    (2 ^ (∑ l, t l) : ℕ) • g = 0 := by
  funext l
  have : t l ≤ ∑ l, t l := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ l)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le this
  rw [Pi.smul_apply, hd, pow_add, mul_comm, mul_smul, nsmul_eq_mul]
  simp

theorem masks_answer {r : ℕ} (t : Fin r → ℕ) {I : Type} [Fintype I]
    (ν : (I → Bool) → ℝ) {ν₀ τ : ℝ} (nonneg : ∀ x, 0 ≤ ν x) (total : ∑ x, ν x ≤ 1)
    (atoms : ∀ x, ν x ≤ ν₀) {j : ℕ} (hτ : 0 < τ) (large : 2 ^ (j + 1) * ν₀ ≤ τ)
    (A : Finset ((l : Fin r) → ZMod (2 ^ t l))) :
    (#{v : I → (l : Fin r) → ZMod (2 ^ t l) |
        τ ≤ ∑ x : I → Bool, if (∑ i, if x i then v i else 0) ∈ A then ν x else 0} : ℝ) /
        Fintype.card (I → (l : Fin r) → ZMod (2 ^ t l)) ≤
      (2 * ((#A : ℝ) / Fintype.card ((l : Fin r) → ZMod (2 ^ t l))) / τ) ^ j := by
  have ν0 : 0 ≤ ν₀ := (nonneg (fun _ => true)).trans (atoms _)
  have h := masks (I := I) (killed t) (ν := fun z => ν ((cubeEquiv I).symm z)) (ν₀ := ν₀) (τ := τ)
    (fun x => nonneg _) (by rw [(cubeEquiv I).symm.sum_comp]; exact total) ν0 (fun x => atoms _) j
    hτ large (· ∈ A)
  rw [pr_card, pr_card] at h
  have e : ∀ v : I → (l : Fin r) → ZMod (2 ^ t l),
      mass (fun z => ν ((cubeEquiv I).symm z)) (fun x => binarySum v x ∈ A) =
        ∑ x : I → Bool, if (∑ i, if x i then v i else 0) ∈ A then ν x else 0 := by
    intro v
    unfold mass
    rw [← (cubeEquiv I).sum_comp]
    simp only [Equiv.symm_apply_apply, sum_cube]
  simp only [e] at h
  simpa using h

end MarginGood
