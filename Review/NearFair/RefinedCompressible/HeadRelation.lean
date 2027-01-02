module
public import Review.NearFair.RefinedCompressible.BlockConditioning
@[expose] public section
namespace NearFair.RefinedCompressible
open Finset Tikhomirov FiniteMath.NearFair.Analytic
noncomputable section

def HeadRelation {α β : Type*} [Fintype α] [Fintype β] {n : ℕ}
    (g : α → Fin n → ℝ) (V : β → Fin n → Bool) : Prop :=
  ∃ c : α → ℝ, ∃ z : β → ℝ, c ≠ 0 ∧
    ∀ j, (∑ i, z i * (if V i j then (1 : ℝ) else -1)) = ∑ i, c i * g i j

theorem headRelation_to_augmented {α β : Type*} [Fintype α] [Fintype β]
    {m n i : ℕ} (eH : Fin i ≃ α) (eR : Fin (m + 1) ≃ β)
    (g : α → Fin n → ℝ) (V : β → Fin n → Bool) (h : HeadRelation g V) :
    AugmentedRelation (signMatrixRect (fun r => V (eR r))) (fun l => g (eH l)) := by
  obtain ⟨c, z, hc, hz⟩ := h
  refine ⟨fun r => z (eR r), fun l => c (eH l), ?_, Or.inr ?_⟩
  · funext j
    change (∑ r, z (eR r) * (if V (eR r) j then (1 : ℝ) else -1)) =
      (∑ l, (c (eH l)) • g (eH l)) j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [eR.sum_comp (fun r => z r * (if V r j then (1 : ℝ) else -1)),
      eH.sum_comp (fun l => c l * g l j)]
    exact hz j
  · intro he
    apply hc
    funext a
    obtain ⟨l, rfl⟩ := eH.surjective a
    exact congrFun he l

theorem exists_headRelation_bound :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 1000 ∧ ∀ d : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ (α β : Type)
        [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β],
        0 < Fintype.card β → (Fintype.card β - 1) + Fintype.card α < n →
        n - (Fintype.card β - 1) ≤ d →
        ∀ p : ℝ, 1 / 2 - w ≤ p → p ≤ 1 / 2 →
        ∀ g : α → Fin n → ℝ, LinearIndependent ℝ g →
          prob (bernMat p β (Fin n)) (HeadRelation g) ≤ C * ((103 : ℝ) / 200) ^ n := by
  obtain ⟨w, hw, hw1000, hfixed⟩ := exists_fixed_span_bound_515
  refine ⟨w, hw, hw1000, ?_⟩
  intro d
  obtain ⟨C, hC, hbound⟩ := hfixed d
  refine ⟨C, hC, ?_⟩
  intro n α β _ _ _ _ hr hsize hdef p hp0 hp1 g hg
  let eH := (Fintype.equivFin α).symm
  let eR : Fin (Fintype.card β - 1 + 1) ≃ β :=
    (finCongr (by omega)).trans (Fintype.equivFin β).symm
  have hpnonneg : 0 ≤ p := by linarith
  have hpone : p ≤ 1 := by linarith
  calc prob (bernMat p β (Fin n)) (HeadRelation g)
      ≤ prob (bernMat p β (Fin n))
        (fun V => AugmentedRelation (signMatrixRect (fun r => V (eR r))) (fun l => g (eH l))) :=
          prob_mono (isLaw_bernMat hpnonneg hpone β (Fin n)).nonneg
            (fun V hV => headRelation_to_augmented eH eR g V hV)
    _ = prob (bernMat p (Fin (Fintype.card β - 1 + 1)) (Fin n))
        (fun V => AugmentedRelation (signMatrixRect V) (fun l => g (eH l))) :=
      prob_bernMat_row_embedding (κ := Fin n) p eR.toEmbedding
        (fun V => AugmentedRelation (signMatrixRect V) (fun l => g (eH l)))
    _ ≤ C * ((103 : ℝ) / 200) ^ n :=
      hbound n (Fintype.card β - 1) (Fintype.card α) hsize hdef p hp0 hp1
        (fun l => g (eH l)) (hg.comp eH eH.injective)

end
end NearFair.RefinedCompressible
