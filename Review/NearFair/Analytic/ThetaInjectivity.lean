module

public import Review.NearFair.Analytic.ThetaCode
public import Review.NearFair.Analytic.ThetaSpacePattern
public import Review.NearFair.Analytic.ThetaSupport

@[expose] public section

/-! # Canonical theta labels have distinct real relation spaces -/

namespace FiniteMath.NearFair.Analytic

open Finset Tikhomirov Matrix
open _root_.NearFair
open scoped Classical

noncomputable section

theorem thetaSpace_injective {n : ℕ} : Function.Injective (@thetaSpace n) := by
  intro l t he
  have hs := theta_support_eq_of_space_eq l t he
  rcases l with ⟨s, a⟩
  rcases t with ⟨s', b⟩
  change s = s' at hs
  subst s'
  apply congrArg (fun z : Fin 15 × (Fin 5 → Bool) => (s, z))
  apply thetaCode_injective
  unfold thetaCode
  apply sum_congr rfl
  intro k _
  let v := Function.extend (selectedRows s) (thetaBits k) (fun _ => false)
  have hv : (fun i => v (selectedRows s i)) = thetaBits k := by
    funext i
    exact (selectedRows s).injective.extend_apply (thetaBits k) (fun _ => false) i
  have hp := thetaPattern_of_space_eq (s, a) (s, b) he v
  change orientedTheta a.1 a.2 (fun i => v (selectedRows s i)) ↔
    orientedTheta b.1 b.2 (fun i => v (selectedRows s i)) at hp
  rw [hv] at hp
  simp only [hp]

end

end FiniteMath.NearFair.Analytic
