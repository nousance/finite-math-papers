module
public import Review.NearFair.RefinedCompressible.BlockConditioning
public import Review.NearFair.CopyCross
@[expose] public section
namespace NearFair.General
open Finset Tikhomirov
open FiniteMath.NearFair.Analytic
noncomputable section

/-- A unique completion outside a retained coordinate set pays the maximum
atom at every omitted coordinate, while retaining the actual marginal event. -/
theorem prob_piW_unique_completion_le {ι α : Type*}
    [Fintype ι] [Fintype α] [DecidableEq ι] [Inhabited α]
    (μ : ι → α → ℝ) (hμ : ∀ i, IsLaw (μ i))
    (P : ι → Prop) [DecidablePred P]
    (E H : (ι → α) → Prop) {h : ℝ} (hh : 0 ≤ h)
    (hupper : ∀ i, ¬P i → ∀ a, μ i a ≤ h)
    (hH : ∀ x y, (∀ i, P i → x i = y i) → (H x ↔ H y))
    (hunique : ∀ x y, E x → E y → (∀ i, P i → x i = y i) → x = y) :
    prob (piW μ) (fun W => E W ∧ H W) ≤
      h ^ Fintype.card {i // ¬P i} * prob (piW μ) H := by
  classical
  let e := Equiv.piEquivPiSubtypeProd P (fun _ => α)
  let H' : ({i // P i} → α) → Prop := fun x => H (e.symm (x, default))
  let G : ({i // P i} → α) → ({i // ¬P i} → α) → Prop :=
    fun x y => E (e.symm (x, y))
  have hH' (W : ι → α) : H W ↔ H' (fun i => W i) := by
    apply hH
    intro i hi
    have ht := congrFun (congrArg Prod.fst (e.apply_symm_apply ((fun i => W i), default))) ⟨i, hi⟩
    exact ht.symm
  have hG (x : {i // P i} → α) (_ : H' x) :
      prob (piW (fun i : {i // ¬P i} => μ i)) (G x) ≤
        h ^ Fintype.card {i // ¬P i} := by
    apply prob_le_atom_of_subsingleton _ _ (pow_nonneg hh _)
    · intro y
      unfold piW
      calc (∏ i : {i // ¬P i}, μ i (y i)) ≤ ∏ _ : {i // ¬P i}, h :=
          prod_le_prod₀ (fun i _ => (hμ i).nonneg _) (fun i _ => hupper i i.property _)
        _ = _ := by simp
    · intro y z hy hz
      have heq : e.symm (x, y) = e.symm (x, z) := by
        apply hunique _ _ hy hz
        intro i hi
        have hy' := congrFun (congrArg Prod.fst (e.apply_symm_apply (x, y))) ⟨i, hi⟩
        have hz' := congrFun (congrArg Prod.fst (e.apply_symm_apply (x, z))) ⟨i, hi⟩
        exact hy'.trans hz'.symm
      exact congrArg Prod.snd (e.symm.injective heq)
  have hcond := RefinedCompressible.prob_piW_split_condition_le μ hμ P H' G hG
  have he (W : ι → α) : E W ∧ H W ↔
      H' (fun i => W i) ∧ G (fun i => W i) (fun i => W i) := by
    change E W ∧ H W ↔ H' (fun i => W i) ∧ E (e.symm (e W))
    rw [e.symm_apply_apply, ← hH', and_comm]
  have hm : prob (piW μ) H = prob (piW (fun i : {i // P i} => μ i)) H' := by
    rw [prob_congr _ hH']
    exact expect_piW_subtype μ (fun i => (hμ i).sum_one) P (fun x => ind (H' x))
  rw [prob_congr _ he, hm]
  exact hcond

end
end NearFair.General
