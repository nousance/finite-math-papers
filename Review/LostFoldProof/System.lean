module

public import Review.LostFoldProof.Fibre
public import Review.LostFoldProof.Choose

@[expose] public section

/-!
# Products of affine forms with general linear parts
-/

noncomputable section
open Finset
open scoped Classical Matrix
namespace FiniteMath.LostFold

variable {r k : ℕ} {𝕜 : Type*} [Field 𝕜]

/-- The polynomial c·x - 1. -/
def aff (c : Fin r → 𝕜) : MvPolynomial (Fin r) 𝕜 :=
  ∑ b, MvPolynomial.C (c b) * MvPolynomial.X b - 1

theorem aff_eval (c x : Fin r → 𝕜) : MvPolynomial.eval x (aff c) = c ⬝ᵥ x - 1 := by
  simp [aff, dotProduct]

theorem aff_degree (c : Fin r → 𝕜) : (aff c).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
  refine MvPolynomial.totalDegree_finsetSum_le fun b _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp

/-- The lists of the factors. -/
def lists (c : Fin r → Fin k → Fin r → 𝕜) (i : Fin r) : List (MvPolynomial (Fin r) 𝕜) :=
  List.ofFn fun j => aff (c i j)

theorem lists_prod (c : Fin r → Fin k → Fin r → 𝕜) (i : Fin r) (x : Fin r → 𝕜) :
    MvPolynomial.eval x (lists c i).prod = ∏ j, (c i j ⬝ᵥ x - 1) := by
  rw [lists, List.prod_ofFn, map_prod]
  exact Finset.prod_congr rfl fun j _ => aff_eval _ _

theorem good_lists (hk : 0 < k) (c : Fin r → Fin k → Fin r → 𝕜)
    (h : ∀ σ : Fin r → Fin k, (Matrix.det fun i => c i (σ i)) ≠ 0) : Good (lists c) k where
  pos := hk
  len := fun i => by simp [lists]
  lin := fun i x hx => by
    obtain ⟨j, rfl⟩ := (List.mem_ofFn).mp hx
    exact aff_degree _
  spl := fun l hl => by
    choose σ hσ using fun i => (List.mem_ofFn).mp (hl i)
    let M : Matrix (Fin r) (Fin r) 𝕜 := fun i => c i (σ i)
    have u : IsUnit M.det := isUnit_iff_ne_zero.mpr (h σ)
    refine splits_of (fun j i => M⁻¹ j i) (fun j => ∑ i, M⁻¹ j i) fun j => ?_
    have inv (b : Fin r) : ∑ i, M⁻¹ j i * M i b = if j = b then 1 else 0 := by
      have := congrFun (congrFun (Matrix.nonsing_inv_mul M u) j) b
      rwa [Matrix.mul_apply, Matrix.one_apply] at this
    have e (i) : l i = ∑ b, MvPolynomial.C (M i b) * MvPolynomial.X b - 1 := (hσ i).symm
    simp only [e, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, MvPolynomial.smul_eq_C_mul, mul_one]
    rw [Finset.sum_comm, ← map_sum, sub_add_cancel]
    have (b : Fin r) : ∑ i, MvPolynomial.C (M⁻¹ j i) * (MvPolynomial.C (M i b) * MvPolynomial.X b) =
        (MvPolynomial.C (if j = b then 1 else 0) * MvPolynomial.X b : MvPolynomial (Fin r) 𝕜) := by
      rw [← inv b, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_assoc]
    simp [this]

end FiniteMath.LostFold
