module
public import Review.NearFair.Analytic.BlockIndependence
public import Review.NearFair.RefinedCompressible.FixedSpan
@[expose] public section
namespace NearFair.RefinedCompressible
open Finset Tikhomirov FiniteMath.NearFair.Analytic
noncomputable section

theorem prob_piW_split_condition_le {ι α : Type*}
    [Fintype ι] [Fintype α] [DecidableEq ι]
    (μ : ι → α → ℝ) (hμ : ∀ i, IsLaw (μ i))
    (P : ι → Prop) [DecidablePred P]
    (H : ({i // P i} → α) → Prop)
    (G : ({i // P i} → α) → ({i // ¬P i} → α) → Prop)
    {c : ℝ} (hG : ∀ x, H x → prob (piW (fun i : {i // ¬P i} => μ i)) (G x) ≤ c) :
    prob (piW μ) (fun W => H (fun i => W i) ∧ G (fun i => W i) (fun i => W i)) ≤
      c * prob (piW (fun i : {i // P i} => μ i)) H := by
  classical
  let e := Equiv.piEquivPiSubtypeProd P (fun _ => α)
  let μH := fun i : {i // P i} => μ i
  let μT := fun i : {i // ¬P i} => μ i
  have hw (W : ι → α) : piW μ W = piW μH (e W).1 * piW μT (e W).2 :=
    (Fintype.prod_subtype_mul_prod_subtype P (fun i => μ i (W i))).symm
  have hpoint (x : {i // P i} → α) :
      ind (H x) * prob (piW μT) (G x) ≤ c * ind (H x) := by
    by_cases hx : H x
    · rw [ind_of hx, one_mul, mul_one]
      exact hG x hx
    · simp [ind, hx]
  calc prob (piW μ) (fun W => H (fun i => W i) ∧ G (fun i => W i) (fun i => W i)) =
      ∑ z : ({i // P i} → α) × ({i // ¬P i} → α),
        piW μH z.1 * piW μT z.2 * ind (H z.1 ∧ G z.1 z.2) := by
          rw [← e.sum_comp]
          apply sum_congr rfl
          intro W _
          change piW μ W * ind (H (e W).1 ∧ G (e W).1 (e W).2) = _
          rw [hw]
    _ = ∑ x, piW μH x * (ind (H x) * prob (piW μT) (G x)) := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      unfold prob
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro y _
      rw [ind_and_mul]
      ring
    _ ≤ ∑ x, piW μH x * (c * ind (H x)) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpoint x)
        (piW_nonneg (fun (i : {i // P i}) a => (hμ i).nonneg a) x)
    _ = c * prob (piW μH) H := by
      unfold prob
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring

end
end NearFair.RefinedCompressible
