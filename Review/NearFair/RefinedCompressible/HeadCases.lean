module
public import Review.NearFair.RefinedCompressible.HeadReduction
public import Review.NearFair.RefinedCompressible.IndependentHead
public import Review.NearFair.Analytic.CircuitClassification
@[expose] public section
namespace NearFair.RefinedCompressible
open Finset Tikhomirov Compressible FiniteMath.NearFair.Analytic
noncomputable section

def headRows {m n : ℕ} (S : Finset (Fin m)) (W : Fin m → Fin n → Bool) :
    Fin S.card → Fin n → Bool := fun l => W (S.orderEmbOfFin rfl l)

theorem linearIndependent_headRows_iff {m n : ℕ} (S : Finset (Fin m)) (W : Fin m → Fin n → Bool) :
    LinearIndependent ℝ (signMatrixRect (headRows S W)) ↔
      LinearIndependent ℝ (signMatrixRect (fun i : S => W i)) := by
  exact linearIndependent_equiv (R := ℝ) (f := signMatrixRect (fun i : S => W i))
    (S.orderIsoOfFin rfl).toEquiv

theorem noProportionalRows_headRows {m n : ℕ} (S : Finset (Fin m)) (W : Fin m → Fin n → Bool)
    (hp : NoProportionalRows (signMatrixRect W)) : NoProportionalRows (signMatrixRect (headRows S W)) := by
  intro i j hij c he
  apply hp (S.orderEmbOfFin rfl i) (S.orderEmbOfFin rfl j)
    (fun h => hij ((S.orderEmbOfFin rfl).injective h)) c
  exact he

theorem head_dependent_relation {m n : ℕ} (S : Finset (Fin m)) (W : Fin m → Fin n → Bool)
    (hdep : ¬LinearIndependent ℝ (signMatrixRect (fun i : S => W i))) :
    ∃ a : Fin S.card → ℝ, a ≠ 0 ∧ ∀ j, (∑ i, a i * signMatrixRect (headRows S W) i j) = 0 := by
  have hd : ¬LinearIndependent ℝ (signMatrixRect (headRows S W)) :=
    fun h => hdep ((linearIndependent_headRows_iff S W).mp h)
  obtain ⟨a, ha, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hd
  refine ⟨a, fun he => hi (congrFun he i), ?_⟩
  intro j
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun ha j

theorem dependent_head_six {m n : ℕ} (hn : 0 < n) (S : Finset (Fin m)) (hS : S.card ≤ 6)
    (W : Fin m → Fin n → Bool) (hp : NoProportionalRows (signMatrixRect W))
    (hfour : ¬HasBalancedCircuit 4 W)
    (hdep : ¬LinearIndependent ℝ (signMatrixRect (fun i : S => W i))) :
    HasUnequalMagnitudeRelation (headRows S W) ∨ HasBalancedCircuit 6 W := by
  obtain ⟨a, ha, hrel⟩ := head_dependent_relation S W hdep
  have h4 := noBalancedCircuit_row_restriction (S.orderEmbOfFin rfl).toEmbedding W hfour
  rcases relation_six_head_cases hS hn (headRows S W) (noProportionalRows_headRows S W hp)
    h4 a ha hrel with hu | hb
  · exact Or.inl hu
  · exact Or.inr (hasBalancedCircuit_of_row_restriction (S.orderEmbOfFin rfl).toEmbedding W hb)

theorem dependent_head_eight {m n : ℕ} (hn : 0 < n) (S : Finset (Fin m)) (hS : S.card ≤ 8)
    (W : Fin m → Fin n → Bool) (hp : NoProportionalRows (signMatrixRect W))
    (hfour : ¬HasBalancedCircuit 4 W) (hsix : ¬HasBalancedCircuit 6 W)
    (hdep : ¬LinearIndependent ℝ (signMatrixRect (fun i : S => W i))) :
    HasUnequalMagnitudeRelation (headRows S W) ∨ HasBalancedCircuit 8 W := by
  obtain ⟨a, ha, hrel⟩ := head_dependent_relation S W hdep
  have h4 := noBalancedCircuit_row_restriction (S.orderEmbOfFin rfl).toEmbedding W hfour
  have h6 := noBalancedCircuit_row_restriction (S.orderEmbOfFin rfl).toEmbedding W hsix
  rcases relation_eight_head_cases hS hn (headRows S W) (noProportionalRows_headRows S W hp)
    h4 h6 a ha hrel with hu | hb
  · exact Or.inl hu
  · exact Or.inr (hasBalancedCircuit_of_row_restriction (S.orderEmbOfFin rfl).toEmbedding W hb)

end
end NearFair.RefinedCompressible
