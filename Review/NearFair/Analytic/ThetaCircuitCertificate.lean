module

public import Review.NearFair.Analytic.ThetaCircuitTable

@[expose] public section

namespace FiniteMath.NearFair.Analytic

open Finset Tikhomirov
open _root_.NearFair

theorem thetaCircuit_4_3 :
    128 * ((univ : Finset (ThetaCircuitFiber 0 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 3) 0)).card ≤ 9 * 2 ^ (6 + 0) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 3) 0) ∨ (0 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 3)) := by
  right
  left
  refine ⟨(Sum.inl 0), (Sum.inl 1), by decide, true, ?_⟩
  decide +kernel

theorem thetaCircuit_4_6 :
    128 * ((univ : Finset (ThetaCircuitFiber 0 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 6) 0)).card ≤ 9 * 2 ^ (6 + 0) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 6) 0) ∨ (0 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 6)) := by
  left
  decide +kernel

theorem thetaCircuit_4_8 :
    128 * ((univ : Finset (ThetaCircuitFiber 1 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 8) 1)).card ≤ 9 * 2 ^ (6 + 1) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 8) 1) ∨ (1 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 8)) := by
  left
  decide +kernel

theorem thetaCircuit_4_9 :
    128 * ((univ : Finset (ThetaCircuitFiber 0 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 9) 0)).card ≤ 9 * 2 ^ (6 + 0) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 9) 0) ∨ (0 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 9)) := by
  left
  decide +kernel

theorem thetaCircuit_4_12 :
    128 * ((univ : Finset (ThetaCircuitFiber 0 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 12) 0)).card ≤ 9 * 2 ^ (6 + 0) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 12) 0) ∨ (0 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 12)) := by
  left
  decide +kernel

theorem thetaCircuit_4_15 :
    128 * ((univ : Finset (ThetaCircuitFiber 2 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 15) 2)).card ≤ 9 * 2 ^ (6 + 2) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 15) 2) ∨ (2 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 15)) := by
  left
  decide +kernel

theorem thetaCircuit_4_16 :
    128 * ((univ : Finset (ThetaCircuitFiber 1 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 16) 1)).card ≤ 9 * 2 ^ (6 + 1) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 16) 1) ∨ (1 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 16)) := by
  right
  left
  refine ⟨(Sum.inl 4), (Sum.inr 0), by decide, false, ?_⟩
  decide +kernel

theorem thetaCircuit_4_17 :
    128 * ((univ : Finset (ThetaCircuitFiber 0 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 17) 0)).card ≤ 9 * 2 ^ (6 + 0) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 17) 0) ∨ (0 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 17)) := by
  right
  right
  decide +kernel

theorem thetaCircuit_4_18 :
    128 * ((univ : Finset (ThetaCircuitFiber 0 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 18) 0)).card ≤ 9 * 2 ^ (6 + 0) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 18) 0) ∨ (0 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 18)) := by
  right
  left
  refine ⟨(Sum.inl 2), (Sum.inl 5), by decide, false, ?_⟩
  decide +kernel

theorem thetaCircuit_4_21 :
    128 * ((univ : Finset (ThetaCircuitFiber 1 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 21) 1)).card ≤ 9 * 2 ^ (6 + 1) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 21) 1) ∨ (1 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 21)) := by
  left
  decide +kernel

theorem thetaCircuit_4_22 :
    128 * ((univ : Finset (ThetaCircuitFiber 0 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 22) 0)).card ≤ 9 * 2 ^ (6 + 0) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 22) 0) ∨ (0 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 22)) := by
  left
  decide +kernel

theorem thetaCircuit_4_23 :
    128 * ((univ : Finset (ThetaCircuitFiber 2 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 23) 2)).card ≤ 9 * 2 ^ (6 + 2) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 23) 2) ∨ (2 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 23)) := by
  left
  decide +kernel

theorem thetaCircuit_4_24 :
    128 * ((univ : Finset (ThetaCircuitFiber 1 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 24) 1)).card ≤ 9 * 2 ^ (6 + 1) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 24) 1) ∨ (1 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 24)) := by
  left
  decide +kernel

theorem thetaCircuit_4_25 :
    128 * ((univ : Finset (ThetaCircuitFiber 0 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 25) 0)).card ≤ 9 * 2 ^ (6 + 0) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 25) 0) ∨ (0 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 25)) := by
  right
  left
  refine ⟨(Sum.inl 0), (Sum.inl 3), by decide, false, ?_⟩
  decide +kernel

theorem thetaCircuit_4_27 :
    128 * ((univ : Finset (ThetaCircuitFiber 1 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 27) 1)).card ≤ 9 * 2 ^ (6 + 1) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 27) 1) ∨ (1 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 27)) := by
  left
  decide +kernel

theorem thetaCircuit_4_28 :
    128 * ((univ : Finset (ThetaCircuitFiber 0 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 28) 0)).card ≤ 9 * 2 ^ (6 + 0) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 28) 0) ∨ (0 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 28)) := by
  left
  decide +kernel

theorem thetaCircuit_4_30 :
    128 * ((univ : Finset (ThetaCircuitFiber 3 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 30) 3)).card ≤ 9 * 2 ^ (6 + 3) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 30) 3) ∨ (3 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 30)) := by
  left
  decide +kernel

theorem thetaCircuit_4_31 :
    128 * ((univ : Finset (ThetaCircuitFiber 2 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 31) 2)).card ≤ 9 * 2 ^ (6 + 2) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 31) 2) ∨ (2 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 31)) := by
  left
  decide +kernel

theorem thetaCircuit_4_32 :
    128 * ((univ : Finset (ThetaCircuitFiber 1 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 32) 1)).card ≤ 9 * 2 ^ (6 + 1) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 32) 1) ∨ (1 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 32)) := by
  right
  left
  refine ⟨(Sum.inl 1), (Sum.inr 0), by decide, true, ?_⟩
  decide +kernel

theorem thetaCircuit_4_33 :
    128 * ((univ : Finset (ThetaCircuitFiber 1 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 33) 1)).card ≤ 9 * 2 ^ (6 + 1) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 33) 1) ∨ (1 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 33)) := by
  left
  decide +kernel

theorem thetaCircuit_4_34 :
    128 * ((univ : Finset (ThetaCircuitFiber 0 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 34) 0)).card ≤ 9 * 2 ^ (6 + 0) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 34) 0) ∨ (0 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 34)) := by
  left
  decide +kernel

theorem thetaCircuit_4_37 :
    128 * ((univ : Finset (ThetaCircuitFiber 0 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 37) 0)).card ≤ 9 * 2 ^ (6 + 0) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 37) 0) ∨ (0 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 37)) := by
  right
  left
  refine ⟨(Sum.inl 0), (Sum.inl 3), by decide, false, ?_⟩
  decide +kernel

theorem thetaCircuit_4_40 :
    128 * ((univ : Finset (ThetaCircuitFiber 2 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 40) 2)).card ≤ 9 * 2 ^ (6 + 2) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 40) 2) ∨ (2 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 40)) := by
  left
  decide +kernel

theorem thetaCircuit_4_41 :
    128 * ((univ : Finset (ThetaCircuitFiber 1 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 41) 1)).card ≤ 9 * 2 ^ (6 + 1) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 41) 1) ∨ (1 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 41)) := by
  left
  decide +kernel

theorem thetaCircuit_4_42 :
    128 * ((univ : Finset (ThetaCircuitFiber 0 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 42) 0)).card ≤ 9 * 2 ^ (6 + 0) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 42) 0) ∨ (0 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 42)) := by
  left
  decide +kernel

theorem thetaCircuit_4_43 :
    128 * ((univ : Finset (ThetaCircuitFiber 0 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 43) 0)).card ≤ 9 * 2 ^ (6 + 0) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 43) 0) ∨ (0 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 43)) := by
  left
  decide +kernel

theorem thetaCircuit_4_46 :
    128 * ((univ : Finset (ThetaCircuitFiber 4 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 46) 4)).card ≤ 9 * 2 ^ (6 + 4) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 46) 4) ∨ (4 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 46)) := by
  left
  decide +kernel

theorem thetaCircuit_4_47 :
    128 * ((univ : Finset (ThetaCircuitFiber 3 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 47) 3)).card ≤ 9 * 2 ^ (6 + 3) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 47) 3) ∨ (3 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 47)) := by
  left
  decide +kernel

theorem thetaCircuit_4_48 :
    128 * ((univ : Finset (ThetaCircuitFiber 2 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 48) 2)).card ≤ 9 * 2 ^ (6 + 2) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 48) 2) ∨ (2 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 48)) := by
  left
  decide +kernel

theorem thetaCircuit_4_49 :
    128 * ((univ : Finset (ThetaCircuitFiber 2 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 49) 2)).card ≤ 9 * 2 ^ (6 + 2) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 49) 2) ∨ (2 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 49)) := by
  left
  decide +kernel

theorem thetaCircuit_4_50 :
    128 * ((univ : Finset (ThetaCircuitFiber 1 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 50) 1)).card ≤ 9 * 2 ^ (6 + 1) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 50) 1) ∨ (1 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 50)) := by
  left
  decide +kernel

theorem thetaCircuit_4_51 :
    128 * ((univ : Finset (ThetaCircuitFiber 0 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 51) 0)).card ≤ 9 * 2 ^ (6 + 0) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 51) 0) ∨ (0 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 51)) := by
  right
  left
  refine ⟨(Sum.inl 0), (Sum.inl 1), by decide, true, ?_⟩
  decide +kernel

theorem thetaCircuit_4_52 :
    128 * ((univ : Finset (ThetaCircuitFiber 1 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 52) 1)).card ≤ 9 * 2 ^ (6 + 1) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 52) 1) ∨ (1 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 52)) := by
  left
  decide +kernel

theorem thetaCircuit_4_53 :
    128 * ((univ : Finset (ThetaCircuitFiber 0 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 53) 0)).card ≤ 9 * 2 ^ (6 + 0) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 53) 0) ∨ (0 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 53)) := by
  left
  decide +kernel

theorem thetaCircuit_6_0 :
    128 * ((univ : Finset (ThetaCircuitFiber 0 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 0) 0)).card ≤ 9 * 2 ^ (6 + 0) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 0) 0) ∨ (0 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 0)) := by
  right
  left
  refine ⟨(Sum.inl 0), (Sum.inl 1), by decide, true, ?_⟩
  decide +kernel

theorem thetaCircuit_6_1 :
    128 * ((univ : Finset (ThetaCircuitFiber 1 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 1) 1)).card ≤ 9 * 2 ^ (6 + 1) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 1) 1) ∨ (1 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 1)) := by
  left
  decide +kernel

theorem thetaCircuit_6_2 :
    128 * ((univ : Finset (ThetaCircuitFiber 0 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 2) 0)).card ≤ 9 * 2 ^ (6 + 0) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 2) 0) ∨ (0 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 2)) := by
  left
  decide +kernel

theorem thetaCircuit_6_3 :
    128 * ((univ : Finset (ThetaCircuitFiber 2 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 3) 2)).card ≤ 9 * 2 ^ (6 + 2) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 3) 2) ∨ (2 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 3)) := by
  left
  decide +kernel

theorem thetaCircuit_6_4 :
    128 * ((univ : Finset (ThetaCircuitFiber 1 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 4) 1)).card ≤ 9 * 2 ^ (6 + 1) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 4) 1) ∨ (1 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 4)) := by
  left
  decide +kernel

theorem thetaCircuit_6_5 :
    128 * ((univ : Finset (ThetaCircuitFiber 0 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 5) 0)).card ≤ 9 * 2 ^ (6 + 0) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 5) 0) ∨ (0 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 5)) := by
  right
  left
  refine ⟨(Sum.inl 0), (Sum.inl 1), by decide, true, ?_⟩
  decide +kernel

theorem thetaCircuit_6_6 :
    128 * ((univ : Finset (ThetaCircuitFiber 2 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 6) 2)).card ≤ 9 * 2 ^ (6 + 2) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 6) 2) ∨ (2 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 6)) := by
  left
  decide +kernel

theorem thetaCircuit_6_7 :
    128 * ((univ : Finset (ThetaCircuitFiber 1 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 7) 1)).card ≤ 9 * 2 ^ (6 + 1) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 7) 1) ∨ (1 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 7)) := by
  left
  decide +kernel

theorem thetaCircuit_6_8 :
    128 * ((univ : Finset (ThetaCircuitFiber 3 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 8) 3)).card ≤ 9 * 2 ^ (6 + 3) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 8) 3) ∨ (3 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 8)) := by
  left
  decide +kernel

theorem thetaCircuit_6_9 :
    128 * ((univ : Finset (ThetaCircuitFiber 2 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 9) 2)).card ≤ 9 * 2 ^ (6 + 2) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 9) 2) ∨ (2 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 9)) := by
  left
  decide +kernel

theorem thetaCircuit_6_10 :
    128 * ((univ : Finset (ThetaCircuitFiber 1 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 10) 1)).card ≤ 9 * 2 ^ (6 + 1) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 10) 1) ∨ (1 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 10)) := by
  right
  left
  refine ⟨(Sum.inl 2), (Sum.inr 0), by decide, false, ?_⟩
  decide +kernel

theorem thetaCircuit_6_11 :
    128 * ((univ : Finset (ThetaCircuitFiber 0 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 11) 0)).card ≤ 9 * 2 ^ (6 + 0) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 11) 0) ∨ (0 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 11)) := by
  left
  decide +kernel

theorem thetaCircuit_6_12 :
    128 * ((univ : Finset (ThetaCircuitFiber 2 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 12) 2)).card ≤ 9 * 2 ^ (6 + 2) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 12) 2) ∨ (2 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 12)) := by
  left
  decide +kernel

theorem thetaCircuit_6_13 :
    128 * ((univ : Finset (ThetaCircuitFiber 1 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 13) 1)).card ≤ 9 * 2 ^ (6 + 1) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 13) 1) ∨ (1 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 13)) := by
  left
  decide +kernel

theorem thetaCircuit_6_14 :
    128 * ((univ : Finset (ThetaCircuitFiber 0 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 14) 0)).card ≤ 9 * 2 ^ (6 + 0) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 14) 0) ∨ (0 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 14)) := by
  left
  decide +kernel

theorem thetaCircuit_6_15 :
    128 * ((univ : Finset (ThetaCircuitFiber 4 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 15) 4)).card ≤ 9 * 2 ^ (6 + 4) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 15) 4) ∨ (4 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 15)) := by
  left
  decide +kernel

theorem thetaCircuit_6_16 :
    128 * ((univ : Finset (ThetaCircuitFiber 3 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 16) 3)).card ≤ 9 * 2 ^ (6 + 3) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 16) 3) ∨ (3 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 16)) := by
  left
  decide +kernel

theorem thetaCircuit_6_17 :
    128 * ((univ : Finset (ThetaCircuitFiber 2 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 17) 2)).card ≤ 9 * 2 ^ (6 + 2) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 17) 2) ∨ (2 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 17)) := by
  right
  left
  refine ⟨(Sum.inr 0), (Sum.inr 1), by decide, true, ?_⟩
  decide +kernel

theorem thetaCircuit_6_18 :
    128 * ((univ : Finset (ThetaCircuitFiber 2 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 18) 2)).card ≤ 9 * 2 ^ (6 + 2) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 18) 2) ∨ (2 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 18)) := by
  left
  decide +kernel

theorem thetaCircuit_6_19 :
    128 * ((univ : Finset (ThetaCircuitFiber 1 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 19) 1)).card ≤ 9 * 2 ^ (6 + 1) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 19) 1) ∨ (1 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 19)) := by
  right
  left
  refine ⟨(Sum.inl 3), (Sum.inr 0), by decide, true, ?_⟩
  decide +kernel

theorem thetaCircuit_6_20 :
    128 * ((univ : Finset (ThetaCircuitFiber 0 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 20) 0)).card ≤ 9 * 2 ^ (6 + 0) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 20) 0) ∨ (0 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 20)) := by
  right
  left
  refine ⟨(Sum.inl 0), (Sum.inl 1), by decide, true, ?_⟩
  decide +kernel

theorem thetaCircuit_6_21 :
    128 * ((univ : Finset (ThetaCircuitFiber 3 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 21) 3)).card ≤ 9 * 2 ^ (6 + 3) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 21) 3) ∨ (3 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 21)) := by
  left
  decide +kernel

theorem thetaCircuit_6_22 :
    128 * ((univ : Finset (ThetaCircuitFiber 2 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 22) 2)).card ≤ 9 * 2 ^ (6 + 2) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 22) 2) ∨ (2 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 22)) := by
  left
  decide +kernel

theorem thetaCircuit_6_23 :
    128 * ((univ : Finset (ThetaCircuitFiber 4 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 23) 4)).card ≤ 9 * 2 ^ (6 + 4) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 23) 4) ∨ (4 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 23)) := by
  left
  decide +kernel

theorem thetaCircuit_6_24 :
    128 * ((univ : Finset (ThetaCircuitFiber 3 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 24) 3)).card ≤ 9 * 2 ^ (6 + 3) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 24) 3) ∨ (3 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 24)) := by
  left
  decide +kernel

theorem thetaCircuit_6_25 :
    128 * ((univ : Finset (ThetaCircuitFiber 2 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 25) 2)).card ≤ 9 * 2 ^ (6 + 2) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 25) 2) ∨ (2 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 25)) := by
  left
  decide +kernel

theorem thetaCircuit_6_26 :
    128 * ((univ : Finset (ThetaCircuitFiber 1 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 26) 1)).card ≤ 9 * 2 ^ (6 + 1) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 26) 1) ∨ (1 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 26)) := by
  left
  decide +kernel

theorem thetaCircuit_6_27 :
    128 * ((univ : Finset (ThetaCircuitFiber 3 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 27) 3)).card ≤ 9 * 2 ^ (6 + 3) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 27) 3) ∨ (3 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 27)) := by
  left
  decide +kernel

theorem thetaCircuit_6_28 :
    128 * ((univ : Finset (ThetaCircuitFiber 2 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 28) 2)).card ≤ 9 * 2 ^ (6 + 2) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 28) 2) ∨ (2 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 28)) := by
  left
  decide +kernel

theorem thetaCircuit_6_29 :
    128 * ((univ : Finset (ThetaCircuitFiber 1 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 29) 1)).card ≤ 9 * 2 ^ (6 + 1) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 29) 1) ∨ (1 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 29)) := by
  left
  decide +kernel

theorem thetaCircuit_6_30 :
    128 * ((univ : Finset (ThetaCircuitFiber 5 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 30) 5)).card ≤ 9 * 2 ^ (6 + 5) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 30) 5) ∨ (5 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 30)) := by
  left
  decide +kernel

theorem thetaCircuit_6_31 :
    128 * ((univ : Finset (ThetaCircuitFiber 4 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 31) 4)).card ≤ 9 * 2 ^ (6 + 4) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 31) 4) ∨ (4 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 31)) := by
  left
  decide +kernel

theorem thetaCircuit_6_32 :
    128 * ((univ : Finset (ThetaCircuitFiber 3 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 32) 3)).card ≤ 9 * 2 ^ (6 + 3) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 32) 3) ∨ (3 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 32)) := by
  left
  decide +kernel

theorem thetaCircuit_6_33 :
    128 * ((univ : Finset (ThetaCircuitFiber 3 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 33) 3)).card ≤ 9 * 2 ^ (6 + 3) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 33) 3) ∨ (3 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 33)) := by
  left
  decide +kernel

theorem thetaCircuit_6_34 :
    128 * ((univ : Finset (ThetaCircuitFiber 2 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 34) 2)).card ≤ 9 * 2 ^ (6 + 2) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 34) 2) ∨ (2 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 34)) := by
  left
  decide +kernel

theorem thetaCircuit_6_35 :
    128 * ((univ : Finset (ThetaCircuitFiber 1 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 35) 1)).card ≤ 9 * 2 ^ (6 + 1) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 35) 1) ∨ (1 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 35)) := by
  left
  decide +kernel

theorem thetaCircuit_6_36 :
    128 * ((univ : Finset (ThetaCircuitFiber 0 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 36) 0)).card ≤ 9 * 2 ^ (6 + 0) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 36) 0) ∨ (0 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 36)) := by
  left
  decide +kernel

theorem thetaCircuit_6_37 :
    128 * ((univ : Finset (ThetaCircuitFiber 2 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 37) 2)).card ≤ 9 * 2 ^ (6 + 2) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 37) 2) ∨ (2 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 37)) := by
  left
  decide +kernel

theorem thetaCircuit_6_38 :
    128 * ((univ : Finset (ThetaCircuitFiber 1 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 38) 1)).card ≤ 9 * 2 ^ (6 + 1) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 38) 1) ∨ (1 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 38)) := by
  left
  decide +kernel

theorem thetaCircuit_6_39 :
    128 * ((univ : Finset (ThetaCircuitFiber 0 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 39) 0)).card ≤ 9 * 2 ^ (6 + 0) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 39) 0) ∨ (0 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 39)) := by
  left
  decide +kernel

theorem thetaCircuit_6_40 :
    128 * ((univ : Finset (ThetaCircuitFiber 4 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 40) 4)).card ≤ 9 * 2 ^ (6 + 4) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 40) 4) ∨ (4 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 40)) := by
  left
  decide +kernel

theorem thetaCircuit_6_41 :
    128 * ((univ : Finset (ThetaCircuitFiber 3 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 41) 3)).card ≤ 9 * 2 ^ (6 + 3) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 41) 3) ∨ (3 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 41)) := by
  left
  decide +kernel

theorem thetaCircuit_6_42 :
    128 * ((univ : Finset (ThetaCircuitFiber 2 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 42) 2)).card ≤ 9 * 2 ^ (6 + 2) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 42) 2) ∨ (2 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 42)) := by
  left
  decide +kernel

theorem thetaCircuit_6_43 :
    128 * ((univ : Finset (ThetaCircuitFiber 2 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 43) 2)).card ≤ 9 * 2 ^ (6 + 2) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 43) 2) ∨ (2 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 43)) := by
  left
  decide +kernel

theorem thetaCircuit_6_44 :
    128 * ((univ : Finset (ThetaCircuitFiber 1 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 44) 1)).card ≤ 9 * 2 ^ (6 + 1) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 44) 1) ∨ (1 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 44)) := by
  left
  decide +kernel

theorem thetaCircuit_6_45 :
    128 * ((univ : Finset (ThetaCircuitFiber 0 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 45) 0)).card ≤ 9 * 2 ^ (6 + 0) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 45) 0) ∨ (0 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 45)) := by
  left
  decide +kernel

theorem thetaCircuit_6_46 :
    128 * ((univ : Finset (ThetaCircuitFiber 6 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 46) 6)).card ≤ 9 * 2 ^ (6 + 6) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 46) 6) ∨ (6 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 46)) := by
  left
  decide +kernel

theorem thetaCircuit_6_47 :
    128 * ((univ : Finset (ThetaCircuitFiber 5 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 47) 5)).card ≤ 9 * 2 ^ (6 + 5) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 47) 5) ∨ (5 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 47)) := by
  left
  decide +kernel

theorem thetaCircuit_6_48 :
    128 * ((univ : Finset (ThetaCircuitFiber 4 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 48) 4)).card ≤ 9 * 2 ^ (6 + 4) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 48) 4) ∨ (4 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 48)) := by
  left
  decide +kernel

theorem thetaCircuit_6_49 :
    128 * ((univ : Finset (ThetaCircuitFiber 4 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 49) 4)).card ≤ 9 * 2 ^ (6 + 4) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 49) 4) ∨ (4 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 49)) := by
  left
  decide +kernel

theorem thetaCircuit_6_50 :
    128 * ((univ : Finset (ThetaCircuitFiber 3 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 50) 3)).card ≤ 9 * 2 ^ (6 + 3) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 50) 3) ∨ (3 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 50)) := by
  left
  decide +kernel

theorem thetaCircuit_6_51 :
    128 * ((univ : Finset (ThetaCircuitFiber 2 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 51) 2)).card ≤ 9 * 2 ^ (6 + 2) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 51) 2) ∨ (2 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 51)) := by
  left
  decide +kernel

theorem thetaCircuit_6_52 :
    128 * ((univ : Finset (ThetaCircuitFiber 3 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 52) 3)).card ≤ 9 * 2 ^ (6 + 3) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 52) 3) ∨ (3 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 52)) := by
  left
  decide +kernel

theorem thetaCircuit_6_53 :
    128 * ((univ : Finset (ThetaCircuitFiber 2 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 53) 2)).card ≤ 9 * 2 ^ (6 + 2) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 53) 2) ∨ (2 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 53)) := by
  left
  decide +kernel

theorem thetaCircuit_6_54 :
    128 * ((univ : Finset (ThetaCircuitFiber 1 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 54) 1)).card ≤ 9 * 2 ^ (6 + 1) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 54) 1) ∨ (1 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 54)) := by
  left
  decide +kernel

theorem thetaCircuit_6_55 :
    128 * ((univ : Finset (ThetaCircuitFiber 0 → Bool)).filter (thetaCircuitPattern (thetaCircuitRep 55) 0)).card ≤ 9 * 2 ^ (6 + 0) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 55) 0) ∨ (0 = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 55)) := by
  right
  left
  refine ⟨(Sum.inl 0), (Sum.inl 1), by decide, true, ?_⟩
  decide +kernel

theorem thetaCircuit_4_0_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 0) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 0) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 0) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 0)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 0) = 6 := by decide
  rw [he] at hsum
  omega

theorem thetaCircuit_4_1_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 1) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 1) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 1) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 1)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 1) = 5 := by decide
  rw [he] at hsum
  omega

theorem thetaCircuit_4_2_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 2) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 2) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 2) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 2)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 2) = 6 := by decide
  rw [he] at hsum
  omega

theorem thetaCircuit_4_3_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 3) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 3) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 3) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 3)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 3) = 4 := by decide
  rw [he] at hsum
  have ht : t = 0 := by omega
  subst t
  exact thetaCircuit_4_3

theorem thetaCircuit_4_4_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 4) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 4) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 4) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 4)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 4) = 5 := by decide
  rw [he] at hsum
  omega

theorem thetaCircuit_4_5_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 5) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 5) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 5) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 5)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 5) = 6 := by decide
  rw [he] at hsum
  omega

theorem thetaCircuit_4_6_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 6) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 6) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 6) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 6)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 6) = 4 := by decide
  rw [he] at hsum
  have ht : t = 0 := by omega
  subst t
  exact thetaCircuit_4_6

theorem thetaCircuit_4_7_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 7) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 7) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 7) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 7)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 7) = 5 := by decide
  rw [he] at hsum
  omega

theorem thetaCircuit_4_8_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 8) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 8) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 8) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 8)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 8) = 3 := by decide
  rw [he] at hsum
  have ht : t = 1 := by omega
  subst t
  exact thetaCircuit_4_8

theorem thetaCircuit_4_9_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 9) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 9) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 9) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 9)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 9) = 4 := by decide
  rw [he] at hsum
  have ht : t = 0 := by omega
  subst t
  exact thetaCircuit_4_9

theorem thetaCircuit_4_10_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 10) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 10) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 10) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 10)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 10) = 5 := by decide
  rw [he] at hsum
  omega

theorem thetaCircuit_4_11_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 11) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 11) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 11) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 11)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 11) = 6 := by decide
  rw [he] at hsum
  omega

theorem thetaCircuit_4_12_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 12) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 12) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 12) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 12)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 12) = 4 := by decide
  rw [he] at hsum
  have ht : t = 0 := by omega
  subst t
  exact thetaCircuit_4_12

theorem thetaCircuit_4_13_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 13) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 13) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 13) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 13)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 13) = 5 := by decide
  rw [he] at hsum
  omega

theorem thetaCircuit_4_14_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 14) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 14) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 14) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 14)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 14) = 6 := by decide
  rw [he] at hsum
  omega

theorem thetaCircuit_4_15_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 15) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 15) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 15) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 15)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 15) = 2 := by decide
  rw [he] at hsum
  have ht : t = 2 := by omega
  subst t
  exact thetaCircuit_4_15

theorem thetaCircuit_4_16_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 16) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 16) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 16) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 16)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 16) = 3 := by decide
  rw [he] at hsum
  have ht : t = 1 := by omega
  subst t
  exact thetaCircuit_4_16

theorem thetaCircuit_4_17_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 17) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 17) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 17) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 17)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 17) = 4 := by decide
  rw [he] at hsum
  have ht : t = 0 := by omega
  subst t
  exact thetaCircuit_4_17

theorem thetaCircuit_4_18_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 18) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 18) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 18) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 18)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 18) = 4 := by decide
  rw [he] at hsum
  have ht : t = 0 := by omega
  subst t
  exact thetaCircuit_4_18

theorem thetaCircuit_4_19_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 19) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 19) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 19) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 19)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 19) = 5 := by decide
  rw [he] at hsum
  omega

theorem thetaCircuit_4_20_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 20) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 20) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 20) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 20)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 20) = 6 := by decide
  rw [he] at hsum
  omega

theorem thetaCircuit_4_21_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 21) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 21) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 21) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 21)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 21) = 3 := by decide
  rw [he] at hsum
  have ht : t = 1 := by omega
  subst t
  exact thetaCircuit_4_21

theorem thetaCircuit_4_22_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 22) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 22) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 22) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 22)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 22) = 4 := by decide
  rw [he] at hsum
  have ht : t = 0 := by omega
  subst t
  exact thetaCircuit_4_22

theorem thetaCircuit_4_23_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 23) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 23) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 23) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 23)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 23) = 2 := by decide
  rw [he] at hsum
  have ht : t = 2 := by omega
  subst t
  exact thetaCircuit_4_23

theorem thetaCircuit_4_24_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 24) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 24) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 24) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 24)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 24) = 3 := by decide
  rw [he] at hsum
  have ht : t = 1 := by omega
  subst t
  exact thetaCircuit_4_24

theorem thetaCircuit_4_25_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 25) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 25) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 25) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 25)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 25) = 4 := by decide
  rw [he] at hsum
  have ht : t = 0 := by omega
  subst t
  exact thetaCircuit_4_25

theorem thetaCircuit_4_26_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 26) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 26) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 26) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 26)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 26) = 5 := by decide
  rw [he] at hsum
  omega

theorem thetaCircuit_4_27_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 27) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 27) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 27) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 27)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 27) = 3 := by decide
  rw [he] at hsum
  have ht : t = 1 := by omega
  subst t
  exact thetaCircuit_4_27

theorem thetaCircuit_4_28_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 28) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 28) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 28) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 28)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 28) = 4 := by decide
  rw [he] at hsum
  have ht : t = 0 := by omega
  subst t
  exact thetaCircuit_4_28

theorem thetaCircuit_4_29_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 29) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 29) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 29) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 29)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 29) = 5 := by decide
  rw [he] at hsum
  omega

theorem thetaCircuit_4_30_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 30) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 30) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 30) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 30)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 30) = 1 := by decide
  rw [he] at hsum
  have ht : t = 3 := by omega
  subst t
  exact thetaCircuit_4_30

theorem thetaCircuit_4_31_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 31) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 31) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 31) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 31)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 31) = 2 := by decide
  rw [he] at hsum
  have ht : t = 2 := by omega
  subst t
  exact thetaCircuit_4_31

theorem thetaCircuit_4_32_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 32) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 32) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 32) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 32)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 32) = 3 := by decide
  rw [he] at hsum
  have ht : t = 1 := by omega
  subst t
  exact thetaCircuit_4_32

theorem thetaCircuit_4_33_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 33) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 33) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 33) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 33)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 33) = 3 := by decide
  rw [he] at hsum
  have ht : t = 1 := by omega
  subst t
  exact thetaCircuit_4_33

theorem thetaCircuit_4_34_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 34) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 34) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 34) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 34)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 34) = 4 := by decide
  rw [he] at hsum
  have ht : t = 0 := by omega
  subst t
  exact thetaCircuit_4_34

theorem thetaCircuit_4_35_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 35) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 35) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 35) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 35)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 35) = 5 := by decide
  rw [he] at hsum
  omega

theorem thetaCircuit_4_36_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 36) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 36) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 36) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 36)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 36) = 6 := by decide
  rw [he] at hsum
  omega

theorem thetaCircuit_4_37_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 37) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 37) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 37) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 37)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 37) = 4 := by decide
  rw [he] at hsum
  have ht : t = 0 := by omega
  subst t
  exact thetaCircuit_4_37

theorem thetaCircuit_4_38_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 38) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 38) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 38) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 38)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 38) = 5 := by decide
  rw [he] at hsum
  omega

theorem thetaCircuit_4_39_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 39) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 39) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 39) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 39)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 39) = 6 := by decide
  rw [he] at hsum
  omega

theorem thetaCircuit_4_40_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 40) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 40) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 40) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 40)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 40) = 2 := by decide
  rw [he] at hsum
  have ht : t = 2 := by omega
  subst t
  exact thetaCircuit_4_40

theorem thetaCircuit_4_41_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 41) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 41) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 41) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 41)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 41) = 3 := by decide
  rw [he] at hsum
  have ht : t = 1 := by omega
  subst t
  exact thetaCircuit_4_41

theorem thetaCircuit_4_42_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 42) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 42) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 42) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 42)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 42) = 4 := by decide
  rw [he] at hsum
  have ht : t = 0 := by omega
  subst t
  exact thetaCircuit_4_42

theorem thetaCircuit_4_43_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 43) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 43) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 43) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 43)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 43) = 4 := by decide
  rw [he] at hsum
  have ht : t = 0 := by omega
  subst t
  exact thetaCircuit_4_43

theorem thetaCircuit_4_44_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 44) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 44) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 44) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 44)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 44) = 5 := by decide
  rw [he] at hsum
  omega

theorem thetaCircuit_4_45_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 45) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 45) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 45) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 45)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 45) = 6 := by decide
  rw [he] at hsum
  omega

theorem thetaCircuit_4_46_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 46) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 46) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 46) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 46)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 46) = 0 := by decide
  rw [he] at hsum
  have ht : t = 4 := by omega
  subst t
  exact thetaCircuit_4_46

theorem thetaCircuit_4_47_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 47) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 47) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 47) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 47)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 47) = 1 := by decide
  rw [he] at hsum
  have ht : t = 3 := by omega
  subst t
  exact thetaCircuit_4_47

theorem thetaCircuit_4_48_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 48) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 48) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 48) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 48)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 48) = 2 := by decide
  rw [he] at hsum
  have ht : t = 2 := by omega
  subst t
  exact thetaCircuit_4_48

theorem thetaCircuit_4_49_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 49) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 49) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 49) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 49)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 49) = 2 := by decide
  rw [he] at hsum
  have ht : t = 2 := by omega
  subst t
  exact thetaCircuit_4_49

theorem thetaCircuit_4_50_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 50) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 50) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 50) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 50)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 50) = 3 := by decide
  rw [he] at hsum
  have ht : t = 1 := by omega
  subst t
  exact thetaCircuit_4_50

theorem thetaCircuit_4_51_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 51) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 51) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 51) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 51)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 51) = 4 := by decide
  rw [he] at hsum
  have ht : t = 0 := by omega
  subst t
  exact thetaCircuit_4_51

theorem thetaCircuit_4_52_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 52) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 52) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 52) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 52)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 52) = 3 := by decide
  rw [he] at hsum
  have ht : t = 1 := by omega
  subst t
  exact thetaCircuit_4_52

theorem thetaCircuit_4_53_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 53) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 53) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 53) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 53)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 53) = 4 := by decide
  rw [he] at hsum
  have ht : t = 0 := by omega
  subst t
  exact thetaCircuit_4_53

theorem thetaCircuit_4_54_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 54) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 54) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 54) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 54)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 54) = 5 := by decide
  rw [he] at hsum
  omega

theorem thetaCircuit_4_55_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 55) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 55) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 55) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 55)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 55) = 6 := by decide
  rw [he] at hsum
  omega

theorem thetaCircuit_rep_4_classify (a : Fin 56) (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep a) + t = 4) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep a) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep a) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep a)) := by
  fin_cases a
  · exact thetaCircuit_4_0_general t hsum
  · exact thetaCircuit_4_1_general t hsum
  · exact thetaCircuit_4_2_general t hsum
  · exact thetaCircuit_4_3_general t hsum
  · exact thetaCircuit_4_4_general t hsum
  · exact thetaCircuit_4_5_general t hsum
  · exact thetaCircuit_4_6_general t hsum
  · exact thetaCircuit_4_7_general t hsum
  · exact thetaCircuit_4_8_general t hsum
  · exact thetaCircuit_4_9_general t hsum
  · exact thetaCircuit_4_10_general t hsum
  · exact thetaCircuit_4_11_general t hsum
  · exact thetaCircuit_4_12_general t hsum
  · exact thetaCircuit_4_13_general t hsum
  · exact thetaCircuit_4_14_general t hsum
  · exact thetaCircuit_4_15_general t hsum
  · exact thetaCircuit_4_16_general t hsum
  · exact thetaCircuit_4_17_general t hsum
  · exact thetaCircuit_4_18_general t hsum
  · exact thetaCircuit_4_19_general t hsum
  · exact thetaCircuit_4_20_general t hsum
  · exact thetaCircuit_4_21_general t hsum
  · exact thetaCircuit_4_22_general t hsum
  · exact thetaCircuit_4_23_general t hsum
  · exact thetaCircuit_4_24_general t hsum
  · exact thetaCircuit_4_25_general t hsum
  · exact thetaCircuit_4_26_general t hsum
  · exact thetaCircuit_4_27_general t hsum
  · exact thetaCircuit_4_28_general t hsum
  · exact thetaCircuit_4_29_general t hsum
  · exact thetaCircuit_4_30_general t hsum
  · exact thetaCircuit_4_31_general t hsum
  · exact thetaCircuit_4_32_general t hsum
  · exact thetaCircuit_4_33_general t hsum
  · exact thetaCircuit_4_34_general t hsum
  · exact thetaCircuit_4_35_general t hsum
  · exact thetaCircuit_4_36_general t hsum
  · exact thetaCircuit_4_37_general t hsum
  · exact thetaCircuit_4_38_general t hsum
  · exact thetaCircuit_4_39_general t hsum
  · exact thetaCircuit_4_40_general t hsum
  · exact thetaCircuit_4_41_general t hsum
  · exact thetaCircuit_4_42_general t hsum
  · exact thetaCircuit_4_43_general t hsum
  · exact thetaCircuit_4_44_general t hsum
  · exact thetaCircuit_4_45_general t hsum
  · exact thetaCircuit_4_46_general t hsum
  · exact thetaCircuit_4_47_general t hsum
  · exact thetaCircuit_4_48_general t hsum
  · exact thetaCircuit_4_49_general t hsum
  · exact thetaCircuit_4_50_general t hsum
  · exact thetaCircuit_4_51_general t hsum
  · exact thetaCircuit_4_52_general t hsum
  · exact thetaCircuit_4_53_general t hsum
  · exact thetaCircuit_4_54_general t hsum
  · exact thetaCircuit_4_55_general t hsum

theorem thetaCircuit_6_0_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 0) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 0) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 0) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 0)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 0) = 6 := by decide
  rw [he] at hsum
  have ht : t = 0 := by omega
  subst t
  exact thetaCircuit_6_0

theorem thetaCircuit_6_1_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 1) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 1) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 1) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 1)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 1) = 5 := by decide
  rw [he] at hsum
  have ht : t = 1 := by omega
  subst t
  exact thetaCircuit_6_1

theorem thetaCircuit_6_2_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 2) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 2) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 2) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 2)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 2) = 6 := by decide
  rw [he] at hsum
  have ht : t = 0 := by omega
  subst t
  exact thetaCircuit_6_2

theorem thetaCircuit_6_3_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 3) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 3) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 3) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 3)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 3) = 4 := by decide
  rw [he] at hsum
  have ht : t = 2 := by omega
  subst t
  exact thetaCircuit_6_3

theorem thetaCircuit_6_4_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 4) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 4) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 4) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 4)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 4) = 5 := by decide
  rw [he] at hsum
  have ht : t = 1 := by omega
  subst t
  exact thetaCircuit_6_4

theorem thetaCircuit_6_5_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 5) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 5) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 5) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 5)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 5) = 6 := by decide
  rw [he] at hsum
  have ht : t = 0 := by omega
  subst t
  exact thetaCircuit_6_5

theorem thetaCircuit_6_6_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 6) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 6) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 6) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 6)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 6) = 4 := by decide
  rw [he] at hsum
  have ht : t = 2 := by omega
  subst t
  exact thetaCircuit_6_6

theorem thetaCircuit_6_7_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 7) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 7) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 7) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 7)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 7) = 5 := by decide
  rw [he] at hsum
  have ht : t = 1 := by omega
  subst t
  exact thetaCircuit_6_7

theorem thetaCircuit_6_8_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 8) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 8) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 8) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 8)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 8) = 3 := by decide
  rw [he] at hsum
  have ht : t = 3 := by omega
  subst t
  exact thetaCircuit_6_8

theorem thetaCircuit_6_9_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 9) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 9) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 9) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 9)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 9) = 4 := by decide
  rw [he] at hsum
  have ht : t = 2 := by omega
  subst t
  exact thetaCircuit_6_9

theorem thetaCircuit_6_10_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 10) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 10) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 10) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 10)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 10) = 5 := by decide
  rw [he] at hsum
  have ht : t = 1 := by omega
  subst t
  exact thetaCircuit_6_10

theorem thetaCircuit_6_11_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 11) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 11) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 11) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 11)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 11) = 6 := by decide
  rw [he] at hsum
  have ht : t = 0 := by omega
  subst t
  exact thetaCircuit_6_11

theorem thetaCircuit_6_12_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 12) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 12) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 12) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 12)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 12) = 4 := by decide
  rw [he] at hsum
  have ht : t = 2 := by omega
  subst t
  exact thetaCircuit_6_12

theorem thetaCircuit_6_13_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 13) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 13) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 13) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 13)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 13) = 5 := by decide
  rw [he] at hsum
  have ht : t = 1 := by omega
  subst t
  exact thetaCircuit_6_13

theorem thetaCircuit_6_14_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 14) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 14) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 14) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 14)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 14) = 6 := by decide
  rw [he] at hsum
  have ht : t = 0 := by omega
  subst t
  exact thetaCircuit_6_14

theorem thetaCircuit_6_15_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 15) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 15) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 15) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 15)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 15) = 2 := by decide
  rw [he] at hsum
  have ht : t = 4 := by omega
  subst t
  exact thetaCircuit_6_15

theorem thetaCircuit_6_16_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 16) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 16) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 16) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 16)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 16) = 3 := by decide
  rw [he] at hsum
  have ht : t = 3 := by omega
  subst t
  exact thetaCircuit_6_16

theorem thetaCircuit_6_17_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 17) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 17) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 17) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 17)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 17) = 4 := by decide
  rw [he] at hsum
  have ht : t = 2 := by omega
  subst t
  exact thetaCircuit_6_17

theorem thetaCircuit_6_18_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 18) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 18) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 18) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 18)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 18) = 4 := by decide
  rw [he] at hsum
  have ht : t = 2 := by omega
  subst t
  exact thetaCircuit_6_18

theorem thetaCircuit_6_19_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 19) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 19) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 19) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 19)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 19) = 5 := by decide
  rw [he] at hsum
  have ht : t = 1 := by omega
  subst t
  exact thetaCircuit_6_19

theorem thetaCircuit_6_20_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 20) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 20) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 20) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 20)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 20) = 6 := by decide
  rw [he] at hsum
  have ht : t = 0 := by omega
  subst t
  exact thetaCircuit_6_20

theorem thetaCircuit_6_21_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 21) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 21) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 21) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 21)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 21) = 3 := by decide
  rw [he] at hsum
  have ht : t = 3 := by omega
  subst t
  exact thetaCircuit_6_21

theorem thetaCircuit_6_22_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 22) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 22) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 22) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 22)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 22) = 4 := by decide
  rw [he] at hsum
  have ht : t = 2 := by omega
  subst t
  exact thetaCircuit_6_22

theorem thetaCircuit_6_23_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 23) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 23) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 23) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 23)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 23) = 2 := by decide
  rw [he] at hsum
  have ht : t = 4 := by omega
  subst t
  exact thetaCircuit_6_23

theorem thetaCircuit_6_24_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 24) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 24) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 24) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 24)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 24) = 3 := by decide
  rw [he] at hsum
  have ht : t = 3 := by omega
  subst t
  exact thetaCircuit_6_24

theorem thetaCircuit_6_25_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 25) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 25) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 25) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 25)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 25) = 4 := by decide
  rw [he] at hsum
  have ht : t = 2 := by omega
  subst t
  exact thetaCircuit_6_25

theorem thetaCircuit_6_26_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 26) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 26) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 26) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 26)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 26) = 5 := by decide
  rw [he] at hsum
  have ht : t = 1 := by omega
  subst t
  exact thetaCircuit_6_26

theorem thetaCircuit_6_27_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 27) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 27) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 27) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 27)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 27) = 3 := by decide
  rw [he] at hsum
  have ht : t = 3 := by omega
  subst t
  exact thetaCircuit_6_27

theorem thetaCircuit_6_28_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 28) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 28) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 28) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 28)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 28) = 4 := by decide
  rw [he] at hsum
  have ht : t = 2 := by omega
  subst t
  exact thetaCircuit_6_28

theorem thetaCircuit_6_29_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 29) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 29) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 29) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 29)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 29) = 5 := by decide
  rw [he] at hsum
  have ht : t = 1 := by omega
  subst t
  exact thetaCircuit_6_29

theorem thetaCircuit_6_30_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 30) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 30) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 30) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 30)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 30) = 1 := by decide
  rw [he] at hsum
  have ht : t = 5 := by omega
  subst t
  exact thetaCircuit_6_30

theorem thetaCircuit_6_31_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 31) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 31) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 31) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 31)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 31) = 2 := by decide
  rw [he] at hsum
  have ht : t = 4 := by omega
  subst t
  exact thetaCircuit_6_31

theorem thetaCircuit_6_32_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 32) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 32) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 32) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 32)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 32) = 3 := by decide
  rw [he] at hsum
  have ht : t = 3 := by omega
  subst t
  exact thetaCircuit_6_32

theorem thetaCircuit_6_33_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 33) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 33) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 33) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 33)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 33) = 3 := by decide
  rw [he] at hsum
  have ht : t = 3 := by omega
  subst t
  exact thetaCircuit_6_33

theorem thetaCircuit_6_34_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 34) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 34) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 34) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 34)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 34) = 4 := by decide
  rw [he] at hsum
  have ht : t = 2 := by omega
  subst t
  exact thetaCircuit_6_34

theorem thetaCircuit_6_35_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 35) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 35) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 35) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 35)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 35) = 5 := by decide
  rw [he] at hsum
  have ht : t = 1 := by omega
  subst t
  exact thetaCircuit_6_35

theorem thetaCircuit_6_36_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 36) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 36) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 36) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 36)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 36) = 6 := by decide
  rw [he] at hsum
  have ht : t = 0 := by omega
  subst t
  exact thetaCircuit_6_36

theorem thetaCircuit_6_37_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 37) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 37) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 37) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 37)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 37) = 4 := by decide
  rw [he] at hsum
  have ht : t = 2 := by omega
  subst t
  exact thetaCircuit_6_37

theorem thetaCircuit_6_38_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 38) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 38) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 38) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 38)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 38) = 5 := by decide
  rw [he] at hsum
  have ht : t = 1 := by omega
  subst t
  exact thetaCircuit_6_38

theorem thetaCircuit_6_39_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 39) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 39) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 39) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 39)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 39) = 6 := by decide
  rw [he] at hsum
  have ht : t = 0 := by omega
  subst t
  exact thetaCircuit_6_39

theorem thetaCircuit_6_40_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 40) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 40) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 40) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 40)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 40) = 2 := by decide
  rw [he] at hsum
  have ht : t = 4 := by omega
  subst t
  exact thetaCircuit_6_40

theorem thetaCircuit_6_41_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 41) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 41) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 41) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 41)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 41) = 3 := by decide
  rw [he] at hsum
  have ht : t = 3 := by omega
  subst t
  exact thetaCircuit_6_41

theorem thetaCircuit_6_42_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 42) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 42) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 42) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 42)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 42) = 4 := by decide
  rw [he] at hsum
  have ht : t = 2 := by omega
  subst t
  exact thetaCircuit_6_42

theorem thetaCircuit_6_43_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 43) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 43) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 43) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 43)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 43) = 4 := by decide
  rw [he] at hsum
  have ht : t = 2 := by omega
  subst t
  exact thetaCircuit_6_43

theorem thetaCircuit_6_44_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 44) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 44) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 44) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 44)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 44) = 5 := by decide
  rw [he] at hsum
  have ht : t = 1 := by omega
  subst t
  exact thetaCircuit_6_44

theorem thetaCircuit_6_45_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 45) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 45) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 45) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 45)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 45) = 6 := by decide
  rw [he] at hsum
  have ht : t = 0 := by omega
  subst t
  exact thetaCircuit_6_45

theorem thetaCircuit_6_46_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 46) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 46) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 46) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 46)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 46) = 0 := by decide
  rw [he] at hsum
  have ht : t = 6 := by omega
  subst t
  exact thetaCircuit_6_46

theorem thetaCircuit_6_47_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 47) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 47) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 47) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 47)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 47) = 1 := by decide
  rw [he] at hsum
  have ht : t = 5 := by omega
  subst t
  exact thetaCircuit_6_47

theorem thetaCircuit_6_48_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 48) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 48) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 48) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 48)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 48) = 2 := by decide
  rw [he] at hsum
  have ht : t = 4 := by omega
  subst t
  exact thetaCircuit_6_48

theorem thetaCircuit_6_49_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 49) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 49) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 49) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 49)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 49) = 2 := by decide
  rw [he] at hsum
  have ht : t = 4 := by omega
  subst t
  exact thetaCircuit_6_49

theorem thetaCircuit_6_50_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 50) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 50) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 50) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 50)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 50) = 3 := by decide
  rw [he] at hsum
  have ht : t = 3 := by omega
  subst t
  exact thetaCircuit_6_50

theorem thetaCircuit_6_51_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 51) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 51) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 51) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 51)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 51) = 4 := by decide
  rw [he] at hsum
  have ht : t = 2 := by omega
  subst t
  exact thetaCircuit_6_51

theorem thetaCircuit_6_52_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 52) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 52) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 52) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 52)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 52) = 3 := by decide
  rw [he] at hsum
  have ht : t = 3 := by omega
  subst t
  exact thetaCircuit_6_52

theorem thetaCircuit_6_53_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 53) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 53) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 53) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 53)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 53) = 4 := by decide
  rw [he] at hsum
  have ht : t = 2 := by omega
  subst t
  exact thetaCircuit_6_53

theorem thetaCircuit_6_54_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 54) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 54) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 54) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 54)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 54) = 5 := by decide
  rw [he] at hsum
  have ht : t = 1 := by omega
  subst t
  exact thetaCircuit_6_54

theorem thetaCircuit_6_55_general (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep 55) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep 55) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep 55) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep 55)) := by
  have he : thetaCircuitSupport (thetaCircuitRep 55) = 6 := by decide
  rw [he] at hsum
  have ht : t = 0 := by omega
  subst t
  exact thetaCircuit_6_55

theorem thetaCircuit_rep_6_classify (a : Fin 56) (t : ℕ)
    (hsum : thetaCircuitSupport (thetaCircuitRep a) + t = 6) :
    128 * ((univ : Finset (ThetaCircuitFiber t → Bool)).filter
      (thetaCircuitPattern (thetaCircuitRep a) t)).card ≤ 9 * 2 ^ (6 + t) ∨
      ForcesSignedPair (thetaCircuitPattern (thetaCircuitRep a) t) ∨
        (t = 0 ∧ ThetaCoefficientSpan (thetaCircuitRep a)) := by
  fin_cases a
  · exact thetaCircuit_6_0_general t hsum
  · exact thetaCircuit_6_1_general t hsum
  · exact thetaCircuit_6_2_general t hsum
  · exact thetaCircuit_6_3_general t hsum
  · exact thetaCircuit_6_4_general t hsum
  · exact thetaCircuit_6_5_general t hsum
  · exact thetaCircuit_6_6_general t hsum
  · exact thetaCircuit_6_7_general t hsum
  · exact thetaCircuit_6_8_general t hsum
  · exact thetaCircuit_6_9_general t hsum
  · exact thetaCircuit_6_10_general t hsum
  · exact thetaCircuit_6_11_general t hsum
  · exact thetaCircuit_6_12_general t hsum
  · exact thetaCircuit_6_13_general t hsum
  · exact thetaCircuit_6_14_general t hsum
  · exact thetaCircuit_6_15_general t hsum
  · exact thetaCircuit_6_16_general t hsum
  · exact thetaCircuit_6_17_general t hsum
  · exact thetaCircuit_6_18_general t hsum
  · exact thetaCircuit_6_19_general t hsum
  · exact thetaCircuit_6_20_general t hsum
  · exact thetaCircuit_6_21_general t hsum
  · exact thetaCircuit_6_22_general t hsum
  · exact thetaCircuit_6_23_general t hsum
  · exact thetaCircuit_6_24_general t hsum
  · exact thetaCircuit_6_25_general t hsum
  · exact thetaCircuit_6_26_general t hsum
  · exact thetaCircuit_6_27_general t hsum
  · exact thetaCircuit_6_28_general t hsum
  · exact thetaCircuit_6_29_general t hsum
  · exact thetaCircuit_6_30_general t hsum
  · exact thetaCircuit_6_31_general t hsum
  · exact thetaCircuit_6_32_general t hsum
  · exact thetaCircuit_6_33_general t hsum
  · exact thetaCircuit_6_34_general t hsum
  · exact thetaCircuit_6_35_general t hsum
  · exact thetaCircuit_6_36_general t hsum
  · exact thetaCircuit_6_37_general t hsum
  · exact thetaCircuit_6_38_general t hsum
  · exact thetaCircuit_6_39_general t hsum
  · exact thetaCircuit_6_40_general t hsum
  · exact thetaCircuit_6_41_general t hsum
  · exact thetaCircuit_6_42_general t hsum
  · exact thetaCircuit_6_43_general t hsum
  · exact thetaCircuit_6_44_general t hsum
  · exact thetaCircuit_6_45_general t hsum
  · exact thetaCircuit_6_46_general t hsum
  · exact thetaCircuit_6_47_general t hsum
  · exact thetaCircuit_6_48_general t hsum
  · exact thetaCircuit_6_49_general t hsum
  · exact thetaCircuit_6_50_general t hsum
  · exact thetaCircuit_6_51_general t hsum
  · exact thetaCircuit_6_52_general t hsum
  · exact thetaCircuit_6_53_general t hsum
  · exact thetaCircuit_6_54_general t hsum
  · exact thetaCircuit_6_55_general t hsum

end FiniteMath.NearFair.Analytic
