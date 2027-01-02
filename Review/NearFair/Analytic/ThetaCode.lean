module

public import Review.NearFair.ThetaLabels

@[expose] public section

namespace FiniteMath.NearFair.Analytic

open Finset Tikhomirov
open _root_.NearFair

def thetaBits (k : Fin 64) (i : Fin 6) : Bool := k.val.testBit i.val

instance orientedThetaDecidable (t : Fin 15) (σ : Fin 5 → Bool) :
    DecidablePred (orientedTheta t σ) := fun x =>
  inferInstanceAs (Decidable (theta (fun i => xor
    (Fin.cons (α := fun _ : Fin 6 => Bool) false σ (matchingEmbedding t i))
    (x (matchingEmbedding t i)))))

def thetaCode (l : Fin 15 × (Fin 5 → Bool)) : ℕ :=
  ∑ k : Fin 64, if orientedTheta l.1 l.2 (thetaBits k) then 2 ^ k.val else 0

theorem thetaCode_card :
    ((univ : Finset (Fin 15 × (Fin 5 → Bool))).image thetaCode).card = 480 := by
  decide +kernel

theorem thetaCode_injective : Function.Injective thetaCode := by
  have hc : ((univ : Finset (Fin 15 × (Fin 5 → Bool))).image thetaCode).card =
      (univ : Finset (Fin 15 × (Fin 5 → Bool))).card := by rw [thetaCode_card]; simp
  intro a b hab
  exact (card_image_iff.mp hc) (mem_univ a) (mem_univ b) hab

end FiniteMath.NearFair.Analytic
