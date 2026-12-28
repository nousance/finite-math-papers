module

public import Review.ExpansionProof.CubeDefs
public import Review.ExpansionProof.Law

@[expose] public section

/-! # Zero-free row patterns and the binomial count -/

noncomputable section
namespace FiniteMath.Boundary

open Finset
open scoped Classical

variable {m l : ℕ}

private theorem simultaneous_mass {α : Type} [Fintype α] (μ : α → ℝ) (E : Fin m → α → Prop) :
    Tikhomirov.prob (Tikhomirov.piW (fun _ : Fin m => μ)) (fun y => ∀ i, E i (y i)) =
      ∏ i, Tikhomirov.prob μ (E i) := by
  unfold Tikhomirov.prob
  rw [← Tikhomirov.sum_piW_mul_prod (fun _ : Fin m => μ)
    (fun i a => Tikhomirov.ind (E i a))]
  apply sum_congr rfl
  intro y _
  simp [Tikhomirov.ind, prod_ite_zero]

/-- The probability that one row has no zeros depends only on the zero density. -/
theorem cube_clean_mass (ρ δ : ℝ) (l : ℕ) :
    Tikhomirov.prob (colMass ρ (pos ρ δ) (neg ρ δ))
        (fun y : Word l => ∀ j, y j ≠ 0) = (1 - ρ)^l := by
  have h := simultaneous_mass ![ρ, pos ρ δ, neg ρ δ] (fun _ : Fin l => fun a => a ≠ 0)
  have hsingle : Tikhomirov.prob ![ρ, pos ρ δ, neg ρ δ] (fun a => a ≠ 0) = 1 - ρ := by
    unfold Tikhomirov.prob
    rw [Fin.sum_univ_three]
    norm_num [Tikhomirov.ind]
    linarith [pos_neg_sum ρ δ]
  simpa only [hsingle, prod_const, card_univ, Fintype.card_fin] using! h

private theorem clean_pattern (ρ δ : ℝ) (l : ℕ) (I : Finset (Fin m)) :
    prob ρ (pos ρ δ) (neg ρ δ)
      (fun y : Sample l m => (univ.filter fun i => ∀ j, y i j ≠ 0) = I) =
      ((1 - ρ)^l)^I.card * (1 - (1 - ρ)^l)^(m - I.card) := by
  let E := fun (i : Fin m) (v : Word l) => (∀ j, v j ≠ 0) ↔ i ∈ I
  have hE : ∀ y : Sample l m,
      (univ.filter fun i => ∀ j, y i j ≠ 0) = I ↔ ∀ i, E i (y i) := by
    intro y
    simp only [Finset.ext_iff, mem_filter, mem_univ, true_and, E]
  let μ := colMass ρ (pos ρ δ) (neg ρ δ) (m := l)
  have hsingle (i : Fin m) : Tikhomirov.prob μ (E i) =
      if i ∈ I then (1 - ρ)^l else 1 - (1 - ρ)^l := by
    by_cases hi : i ∈ I
    · simpa only [E, hi, iff_true, ite_true] using cube_clean_mass ρ δ l
    · simp only [E, hi, iff_false, ite_false, Tikhomirov.prob_not, μ, cube_clean_mass,
        colMass_sum (pos_neg_sum ρ δ)]
  rw [prob_congr hE, prob_eq_Tikhomirov]
  refine (simultaneous_mass μ E).trans ?_
  simp only [hsingle]
  rw [prod_ite, filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff,
    prod_const, prod_const, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]

/-- The number X/2 of zero-free rows has this exact binomial law, independent of the sign bias. -/
theorem cube_zeroFree_binomial (ρ δ : ℝ) (m l k : ℕ) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m l => zeroFreeRows x = k) =
      (m.choose k : ℝ) * ((1 - ρ)^l)^k * (1 - (1 - ρ)^l)^(m - k) := by
  rw [← prob_transpose]
  let S := powersetCard k (univ : Finset (Fin m))
  let f := fun y : Sample l m => univ.filter fun i => ∀ j, y i j ≠ 0
  calc
    _ = ∑ I ∈ S, prob ρ (pos ρ δ) (neg ρ δ) (fun y : Sample l m => f y = I) := by
      unfold prob
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      have he : zeroFreeRows (transpose y) = k ↔ f y ∈ S := by
        simp only [S, mem_powersetCard, subset_univ, true_and]
        rfl
      simp only [he]
      refine (sum_ite_eq S (f y) (fun _ => weight ρ (pos ρ δ) (neg ρ δ) y)).symm.trans ?_
      apply sum_congr rfl
      intro I _
      by_cases h : f y = I <;> simp only [h, ite_true, ite_false]
    _ = ∑ _I ∈ S, ((1 - ρ)^l)^k * (1 - (1 - ρ)^l)^(m - k) := by
      apply sum_congr rfl
      intro I hi
      simpa only [(mem_powersetCard.mp hi).2] using clean_pattern ρ δ l I
    _ = _ := by
      simp only [sum_const, S, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_assoc]

end FiniteMath.Boundary
end
