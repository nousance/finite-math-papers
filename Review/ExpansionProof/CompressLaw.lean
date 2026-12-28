module

public import Review.ExpansionProof.CompressDefs
public import Review.NearFair.Compressible.Estimate

@[expose] public section

noncomputable section
namespace FiniteMath.Review.Compression

open Finset Tikhomirov _root_.RareZero
open scoped Classical
open ExpansionInput

variable {ρ δ T : ℝ} {m l : ℕ}

/-- We work with l independent columns of height m. -/
abbrev Block (m l : ℕ) := Fin l → Fin m → Option Bool

def vec (ρ δ : ℝ) (m : ℕ) := piW (fun _ : Fin m => entry ρ δ)

def arr (ρ δ : ℝ) (m l : ℕ) := piW (fun _ : Fin l => vec ρ δ m)

theorem law_entry (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) :
    IsLaw (entry ρ δ) := by
  refine ⟨entry_nonneg hρ hρ' hδ, ?_⟩
  simp [Fintype.sum_option, entry]
  ring

theorem law_vec (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (m : ℕ) :
    IsLaw (vec ρ δ m) := IsLaw.pi fun _ => law_entry hρ hρ' hδ

theorem law_arr (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (m l : ℕ) :
    IsLaw (arr ρ δ m l) := IsLaw.pi fun _ => law_vec hρ hρ' hδ _

theorem second (hρ : 0 ≤ ρ) (hu : ρ ≤ 1) (ht : m * δ^2 ≤ T) :
    (1 + 4 * (1 - ρ) * δ^2) ^ m ≤ Real.exp (4*T) := by
  calc
    _ ≤ Real.exp (4 * δ^2) ^ m := by
      refine pow_le_pow_left₀ ?_ ?_ _
      · exact add_nonneg zero_le_one (mul_nonneg (by linarith) (sq_nonneg _))
      · nlinarith [Real.add_one_le_exp (4 * δ^2), mul_nonneg hρ (sq_nonneg δ)]
    _ ≤ _ := by
      rw [← Real.exp_natCast_mul, Real.exp_le_exp]
      linarith

/-- The bias cost for one fresh direction is uniformly bounded before the dimension. -/
theorem vec_comparison (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (ht : m * δ^2 ≤ T)
    (E : (Fin m → Option Bool) → Prop) :
    prob (vec ρ δ m) E ^ 2 ≤ prob (ternaryVec ρ (Fin m)) E * Real.exp (4*T) := by
  let f := fun v : Fin m → Option Bool => ∏ i, factor δ (v i)
  have hrow : (∑ v, ternaryVec ρ (Fin m) v * f v ^ 2) =
      (1 + 4 * (1 - ρ) * δ ^ 2) ^ m := by
    have hz : ∑ z, ternary ρ z * factor δ z ^ 2 = 1 + 4 * (1 - ρ) * δ ^ 2 := by
      simp [Fintype.sum_option, ternary, factor, value]
      ring
    unfold ternaryVec f
    simp only [← prod_pow]
    rw [sum_piW_mul_prod (fun _ : Fin m => ternary ρ) (fun _ z => factor δ z ^ 2)]
    simp [hz]
  have hμ := isLaw_ternaryVec hρ hρ' (Fin m)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hrow.le.trans (second hρ hρ' ht))
    (prob_nonneg hμ.nonneg E))
  unfold prob
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun v _ => mul_nonneg (hμ.nonneg _) (ind_nonneg _))
    (fun v _ => mul_nonneg (hμ.nonneg _) (sq_nonneg _)) ?_
  intro v _
  have hp : vec ρ δ m v = ternaryVec ρ (Fin m) v * f v := by
    unfold vec piW
    simp only [entry_eq, prod_mul_distrib]
    rfl
  by_cases hv : E v
  · rw [hp, ind_of hv]
    exact le_of_eq (by ring)
  · simp [hv, ind_of_not]

theorem arr_comparison (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (ht : m * δ^2 ≤ T)
    (E : Block m l → Prop) :
    prob (arr ρ δ m l) E ^ 2 ≤ prob (ternaryMat ρ l m) E * Real.exp (4*T) ^ l :=
  (square_comparison hρ hρ' E).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pow_nonneg (add_nonneg zero_le_one (mul_nonneg (by linarith) (sq_nonneg _))) _)
      (second hρ hρ' ht) _) (prob_nonneg (isLaw_ternaryMat hρ hρ' l m).nonneg E))

end FiniteMath.Review.Compression
end
