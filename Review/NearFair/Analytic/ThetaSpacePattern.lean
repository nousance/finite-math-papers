module

public import Review.NearFair.ThetaRelations

@[expose] public section

namespace FiniteMath.NearFair.Analytic

open Finset Tikhomirov Matrix
open _root_.NearFair
open scoped Classical

noncomputable section

theorem embeddedRelation_dot {r n : ℕ} (e : Fin r ↪ Fin n) (a : Fin r → ℝ)
    (f : Fin n → ℝ) :
    (∑ j, embeddedRelation e a j * f j) = ∑ i, a i * f (e i) := by
  have h := congrFun (embeddedRelation_vecMul e a (fun j (_ : Unit) => f j)) ()
  simpa only [vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h

theorem theta_of_relation_sums (σ : Fin 6 → Bool) (x : Fin 6 → Bool)
    (hu : (∑ i, thetaCoefficients₁ (fun j => copySign (σ j)) i *
      (if x i then (1 : ℝ) else -1)) = 0)
    (hv : (∑ i, thetaCoefficients₂ (fun j => copySign (σ j)) i *
      (if x i then (1 : ℝ) else -1)) = 0) :
    theta (fun i => xor (σ i) (x i)) := by
  have hr :
      ((if xor (σ 0) (x 0) then (1 : ℝ) else -1) +
        (if xor (σ 1) (x 1) then (1 : ℝ) else -1) =
        (if xor (σ 2) (x 2) then (1 : ℝ) else -1) +
          (if xor (σ 3) (x 3) then (1 : ℝ) else -1)) ∧
      ((if xor (σ 0) (x 0) then (1 : ℝ) else -1) +
        (if xor (σ 1) (x 1) then (1 : ℝ) else -1) =
        (if xor (σ 4) (x 4) then (1 : ℝ) else -1) +
          (if xor (σ 5) (x 5) then (1 : ℝ) else -1)) := by
    simp only [sign_xor_eq]
    simp only [thetaCoefficients₁, thetaCoefficients₂, Fin.sum_univ_succ,
      Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      neg_mul, zero_mul, add_zero, zero_add] at hu hv
    let f : Fin 6 → ℝ := fun i => copySign (σ i) * (if x i then 1 else -1)
    change f 0 + (f 1 + (-f 2 + -f 3)) = 0 at hu
    change f 0 + (f 1 + (-f 4 + -f 5)) = 0 at hv
    change (f 0 + f 1 = f 2 + f 3) ∧ (f 0 + f 1 = f 4 + f 5)
    constructor <;> linarith only [hu, hv]
  change (signInt (xor (σ 0) (x 0)) + signInt (xor (σ 1) (x 1)) =
      signInt (xor (σ 2) (x 2)) + signInt (xor (σ 3) (x 3))) ∧
    (signInt (xor (σ 0) (x 0)) + signInt (xor (σ 1) (x 1)) =
      signInt (xor (σ 4) (x 4)) + signInt (xor (σ 5) (x 5)))
  unfold signInt
  exact_mod_cast hr

theorem thetaPattern_iff_relations {n : ℕ} (l : ThetaLabel n) (x : Fin n → Bool) :
    thetaLabelPattern l x ↔ relationPattern (thetaRelations l) x := by
  refine ⟨thetaPattern_relations l x, ?_⟩
  intro h
  have hu := h 0
  have hv := h 1
  change (∑ i, thetaU l i * (if x i then (1 : ℝ) else -1)) = 0 at hu
  change (∑ i, thetaV l i * (if x i then (1 : ℝ) else -1)) = 0 at hv
  rw [thetaU, embeddedRelation_dot] at hu
  rw [thetaV, embeddedRelation_dot] at hv
  exact theta_of_relation_sums (thetaSigns l) (fun i => x (thetaEmbedding l i)) hu hv

theorem thetaSpace_annihilates {n : ℕ} (l : ThetaLabel n) (x : Fin n → Bool)
    (hx : thetaLabelPattern l x) (w : Fin n → ℝ) (hw : w ∈ thetaSpace l) :
    (∑ i, w i * (if x i then (1 : ℝ) else -1)) = 0 := by
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hw
  have h := thetaPattern_relations l x hx
  have hu := h 0
  have hv := h 1
  change (∑ i, thetaU l i * (if x i then (1 : ℝ) else -1)) = 0 at hu
  change (∑ i, thetaV l i * (if x i then (1 : ℝ) else -1)) = 0 at hv
  rw [← hab]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
    mul_assoc, ← mul_sum, hu, hv, mul_zero, add_zero]

theorem thetaPattern_of_space_eq {n : ℕ} (l t : ThetaLabel n)
    (he : thetaSpace l = thetaSpace t) (x : Fin n → Bool) :
    thetaLabelPattern l x ↔ thetaLabelPattern t x := by
  have himp (a b : ThetaLabel n) (heq : thetaSpace a = thetaSpace b)
      (ha : thetaLabelPattern a x) : thetaLabelPattern b x := by
    apply (thetaPattern_iff_relations b x).mpr
    intro i
    have hm : thetaRelations b i ∈ thetaSpace b := by
      fin_cases i
      · exact Submodule.subset_span (by simp [thetaRelations])
      · exact Submodule.subset_span (by simp [thetaRelations])
    exact thetaSpace_annihilates a x ha (thetaRelations b i) (heq.symm ▸ hm)
  exact ⟨himp l t he, himp t l he.symm⟩

end

end FiniteMath.NearFair.Analytic
