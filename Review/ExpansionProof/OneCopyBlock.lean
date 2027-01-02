module

public import Review.ExpansionProof.ConverseMass

@[expose] public section

/-!
# Copying a column into the last b positions

Restriction to the original columns recovers the whole sample. Both the
rank and each restricted row rank are unchanged. For a sign column, each
copied entry costs at least the smaller of the two sign probabilities.
-/

noncomputable section
namespace FiniteMath.Boundary.OneSide.Copy

open Finset Function
open scoped Classical

variable {m t a b s : ℕ} {r p q u : ℝ}

/-- The first t columns stay in place. -/
def append (b : ℕ) (j : Fin t) (x : Sample m t) : Sample m (t+b) :=
  fun k => x (Converse.projection b j k)

theorem recover (b : ℕ) (j : Fin t) (x : Sample m t) :
    subSample id (Fin.castAdd b) (append b j x) = x := by
  funext k i
  simp [subSample, append]

theorem injective (b : ℕ) (j : Fin t) :
    Injective (append (m := m) b j) :=
  LeftInverse.injective (g := subSample id (Fin.castAdd b)) (recover b j)

theorem rank_append (b : ℕ) (j : Fin t) (x : Sample m t) :
    (realMat (append b j x)).rank = (realMat x).rank := by
  refine le_antisymm ((realMat x).rank_submatrix_le id (Converse.projection b j)) ?_
  have hr : (realMat (subSample id (Fin.castAdd b) (append b j x))).rank ≤
      (realMat (append b j x)).rank :=
    (realMat (append b j x)).rank_submatrix_le id (Fin.castAdd b)
  rwa [recover] at hr

theorem rowLocal_append (b : ℕ) (j : Fin t) (x : Sample m t) :
    rowLocal a s (append b j x) ↔ rowLocal a s x := by
  have he (I : Finset (Fin m)) :
      ((realMat (append b j x)).submatrix (fun i : ↥I => i.val) id).rank =
        ((realMat x).submatrix (fun i : ↥I => i.val) id).rank := by
    refine le_antisymm ?_ ?_
    · exact ((realMat x).submatrix (fun i : ↥I => i.val) id).rank_submatrix_le
        id (Converse.projection b j)
    · have hr :
          ((realMat (subSample id (Fin.castAdd b) (append b j x))).submatrix
            (fun i : ↥I => i.val) id).rank ≤
          ((realMat (append b j x)).submatrix (fun i : ↥I => i.val) id).rank :=
        ((realMat (append b j x)).submatrix (fun i : ↥I => i.val) id).rank_submatrix_le
          id (Fin.castAdd b)
      rwa [recover] at hr
  simp only [rowLocal, he]

theorem weight_append (b : ℕ) (j : Fin t) (x : Sample m t) :
    weight r p q (append b j x) = colMass r p q (x j)^b * weight r p q x := by
  rw [weight, Fin.prod_univ_add]
  simp only [append, Converse.projection_old, Converse.projection_new, prod_const,
    card_univ, Fintype.card_fin, weight, mul_comm]

theorem sign_probability (hsum : r+p+q = 1) (j : Fin t) :
    prob r p q (fun x : Sample m t => ∀ i, x j i ≠ 0) = (p+q)^m := by
  let f : Fin m → Entry m t := fun i => (j,i)
  have hf : Injective f := fun _ _ h => congrArg Prod.snd h
  refine (prob_entries hsum hf (fun y => ∀ i, y i ≠ 0)).trans ?_
  have he : (∏ _ : Fin m, ∑ z : Fin 3, if z ≠ 0 then ![r,p,q] z else 0) =
      (p+q)^m := by simp [Fin.sum_univ_succ]
  rw [← he, Fintype.prod_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.prod_ite_zero]
  congr 1

theorem colMass_lower (hu : 0 ≤ u) (hp : u ≤ p) (hq : u ≤ q)
    {y : Word m} (hy : ∀ i, y i ≠ 0) : u^m ≤ colMass r p q y := by
  rw [colMass, show u^m = ∏ _ : Fin m, u by simp]
  refine prod_le_prod₀ (fun _ _ => hu) (fun i _ => ?_)
  specialize hy i
  generalize y i = z at hy ⊢
  fin_cases z
  · exact (hy rfl).elim
  · exact hp
  · exact hq

/-- The original t columns are iid. Only the chosen column has a sign
restriction. -/
def retained (a s : ℕ) (j : Fin t) (x : Sample m t) : Prop :=
  (∀ i, x j i ≠ 0) ∧ ¬ rowLocal a s x

theorem completion (hr : 0 ≤ r) (hu : 0 ≤ u) (hp : u ≤ p) (hq : u ≤ q)
    (a b s : ℕ) (j : Fin t) :
    (u^b)^m * prob r p q (retained (m := m) a s j) ≤
      prob r p q (fun x : Sample m (t+b) => (realMat x).rank ≤ t ∧ ¬ rowLocal a s x) := by
  have hp' := hu.trans hp
  have hq' := hu.trans hq
  refine Converse.prob_lower_of_completion hr hp' hq' (injective b j) ?_ ?_
  · intro x hx
    rw [rank_append, rowLocal_append]
    exact ⟨(realMat x).rank_le_width, hx.2⟩
  · intro x hx
    rw [weight_append, ← pow_mul, Nat.mul_comm, pow_mul]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (pow_nonneg hu _) (colMass_lower hu hp hq hx.1) _)
      (weight_nonneg hr hp' hq' x)

end FiniteMath.Boundary.OneSide.Copy
end
