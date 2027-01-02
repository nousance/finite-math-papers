module

public import Review.NearFair.CircuitRank

@[expose] public section

namespace NearFair

open Finset Matrix Tikhomirov

noncomputable section

theorem theta_real_relations (x : Fin 6 → Bool) (hx : theta x) :
    ((if x 0 then (1 : ℝ) else -1) + (if x 1 then (1 : ℝ) else -1) =
      (if x 2 then (1 : ℝ) else -1) + (if x 3 then (1 : ℝ) else -1)) ∧
    ((if x 0 then (1 : ℝ) else -1) + (if x 1 then (1 : ℝ) else -1) =
      (if x 4 then (1 : ℝ) else -1) + (if x 5 then (1 : ℝ) else -1)) := by
  change (signInt (x 0) + signInt (x 1) = signInt (x 2) + signInt (x 3)) ∧
    (signInt (x 0) + signInt (x 1) = signInt (x 4) + signInt (x 5)) at hx
  simp only [signInt] at hx
  exact_mod_cast hx

def thetaCoefficients₁ (c : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![c 0, c 1, -c 2, -c 3, 0, 0]

def thetaCoefficients₂ (c : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![c 0, c 1, 0, 0, -c 4, -c 5]

theorem theta_relation_sums (σ : Fin 6 → Bool) (x : Fin 6 → Bool)
    (hx : theta (fun i => xor (σ i) (x i))) :
    (∑ i, thetaCoefficients₁ (fun j => copySign (σ j)) i *
      (if x i then (1 : ℝ) else -1)) = 0 ∧
    (∑ i, thetaCoefficients₂ (fun j => copySign (σ j)) i *
      (if x i then (1 : ℝ) else -1)) = 0 := by
  have h := theta_real_relations (fun i => xor (σ i) (x i)) hx
  simp only [sign_xor_eq] at h
  simp only [thetaCoefficients₁, thetaCoefficients₂, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, neg_mul, zero_mul, add_zero, zero_add]
  change
    (copySign (σ 0) * (if x 0 then (1 : ℝ) else -1)) +
      ((copySign (σ 1) * (if x 1 then (1 : ℝ) else -1)) +
        (-(copySign (σ 2) * (if x 2 then (1 : ℝ) else -1)) +
          -(copySign (σ 3) * (if x 3 then (1 : ℝ) else -1)))) = 0 ∧
    (copySign (σ 0) * (if x 0 then (1 : ℝ) else -1)) +
      ((copySign (σ 1) * (if x 1 then (1 : ℝ) else -1)) +
        (-(copySign (σ 4) * (if x 4 then (1 : ℝ) else -1)) +
          -(copySign (σ 5) * (if x 5 then (1 : ℝ) else -1)))) = 0
  constructor <;> linarith [h.1, h.2]

/-- Every member of the explicit theta family forces corank at least two. -/
theorem theta_event_forces_rank_defect {n c : ℕ}
    (l : ThetaLabel n) (M : Fin n → Fin c → Bool)
    (hM : columnEvent (thetaLabelPattern l) M) :
    (signMatrixRect M).rank + 2 ≤ n := by
  let e := (matchingEmbedding l.2.1).trans (selectedRows l.1)
  let σ : Fin 6 → Bool := fun i =>
    Fin.cons (α := fun _ : Fin 6 => Bool) false l.2.2 (matchingEmbedding l.2.1 i)
  let a := thetaCoefficients₁ (fun i => copySign (σ i))
  let b := thetaCoefficients₂ (fun i => copySign (σ i))
  let u := embeddedRelation e a
  let v := embeddedRelation e b
  have hu : u (e 2) ≠ 0 := by
    change embeddedRelation e a (e 2) ≠ 0
    rw [embeddedRelation_apply]
    change -copySign (σ 2) ≠ 0
    exact neg_ne_zero.mpr (copySign_ne_zero _)
  have hv : v (e 2) = 0 := by
    change embeddedRelation e b (e 2) = 0
    rw [embeddedRelation_apply]
    rfl
  have hv4 : v (e 4) ≠ 0 := by
    change embeddedRelation e b (e 4) ≠ 0
    rw [embeddedRelation_apply]
    change -copySign (σ 4) ≠ 0
    exact neg_ne_zero.mpr (copySign_ne_zero _)
  have hind := two_relations_independent_of_pivots u v (e 2) (e 4) hu hv hv4
  have hrel : ∀ t : Fin 2, (![u, v] t) ᵥ* signMatrixRect M = 0 := by
    intro t
    fin_cases t
    · change embeddedRelation e a ᵥ* signMatrixRect M = 0
      rw [embeddedRelation_vecMul]
      funext k
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, signMatrixRect]
        using (theta_relation_sums σ (fun t => M (e t) k) (hM k)).1
    · change embeddedRelation e b ᵥ* signMatrixRect M = 0
      rw [embeddedRelation_vecMul]
      funext k
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, signMatrixRect]
        using (theta_relation_sums σ (fun t => M (e t) k) (hM k)).2
  simpa using rank_add_card_le_of_relations (signMatrixRect M) ![u, v] hind hrel

end

end NearFair
