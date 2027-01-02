module

public import Review.NearFair.Analytic.ThetaCircuitTable

@[expose] public section

namespace FiniteMath.NearFair.Analytic

open Finset Tikhomirov
open _root_.NearFair

noncomputable section

def thetaAutoEquiv (a : Fin 48) : Fin 6 ≃ Fin 6 :=
  Equiv.ofBijective (thetaAutomorphism a) (thetaAutomorphism_bijective a)

def thetaCircuitEquiv (c : Fin 6 → Fin 3) (t : ℕ) : ThetaCircuitFiber t ≃ ThetaCircuitFiber t :=
  Equiv.sumCongr (thetaAutoEquiv (thetaCircuitPerm c)) (Equiv.refl (Fin t))

theorem thetaCircuitSupport_class (c : Fin 6 → Fin 3) :
    thetaCircuitSupport (thetaCircuitRep (thetaCircuitClass c)) = thetaCircuitSupport c := by
  let e := thetaAutoEquiv (thetaCircuitPerm c)
  have hi (i : Fin 6) : thetaCircuitRep (thetaCircuitClass c) i ≠ 1 ↔ c (e i) ≠ 1 := by
    rw [(thetaClass_correct c).1 i]
    rfl
  have he := Equiv.subtypeEquiv (p := fun i => thetaCircuitRep (thetaCircuitClass c) i ≠ 1)
    (q := fun i => c i ≠ 1) e hi
  have h := Fintype.card_congr he
  simpa only [Fintype.card_subtype, thetaCircuitSupport] using h

theorem thetaCircuitPattern_reindex (c : Fin 6 → Fin 3) (t : ℕ)
    (x : ThetaCircuitFiber t → Bool) :
    thetaCircuitPattern (thetaCircuitRep (thetaCircuitClass c)) t
      (fun i => x (thetaCircuitEquiv c t i)) ↔ thetaCircuitPattern c t x := by
  have hθ := theta_pairPartition_congr (thetaAutomorphism (thetaCircuitPerm c)) id
    (thetaAutomorphism_bijective _).1 Function.injective_id
    (thetaAutomorphism_partition _) (fun i => x (Sum.inl i))
  have hs := (thetaAutoEquiv (thetaCircuitPerm c)).sum_comp
    (fun i : Fin 6 => ((c i).val - 1 : ℤ) * signInt (x (Sum.inl i)))
  have hs' : (∑ i : Fin 6, ((thetaCircuitRep (thetaCircuitClass c) i).val - 1 : ℤ) *
        signInt (x (Sum.inl (thetaAutomorphism (thetaCircuitPerm c) i)))) =
      ∑ i : Fin 6, ((c i).val - 1 : ℤ) * signInt (x (Sum.inl i)) := by
    simpa only [(thetaClass_correct c).1, thetaAutoEquiv, Equiv.ofBijective_apply] using hs
  change (theta (fun i => x (Sum.inl (thetaAutomorphism (thetaCircuitPerm c) i))) ∧
      (∑ i : Fin 6, ((thetaCircuitRep (thetaCircuitClass c) i).val - 1 : ℤ) *
        signInt (x (Sum.inl (thetaAutomorphism (thetaCircuitPerm c) i)))) +
      (∑ j : Fin t, signInt (x (Sum.inr j))) = 0) ↔ _
  rw [hθ, hs']
  rfl

end

end FiniteMath.NearFair.Analytic
