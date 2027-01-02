module

public import Review.NearFair.CircuitLabels
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! # A kernel-checked certificate for two four-circuits
The first relation has four positive coefficients. The second has
coefficients in {-1,0,1} on those rows and positive coefficients on
new rows. Unused coordinates pad the joint support to eight. -/

namespace FiniteMath.NearFair.Analytic

open Finset Tikhomirov
open _root_.NearFair

def canonicalCircuitPair (c : Fin 4 → Fin 3) (x : Fin 8 → Bool) : Prop :=
  (∑ i : Fin 4, signInt (x ⟨i.val, by omega⟩)) = 0 ∧
    (∑ i : Fin 4, ((c i).val - 1 : ℤ) * signInt (x ⟨i.val, by omega⟩)) +
      (∑ j : Fin 4, if j.val < ((univ : Finset (Fin 4)).filter (fun i => c i = 1)).card
        then signInt (x ⟨4 + j.val, by omega⟩) else 0) = 0

instance canonicalCircuitPairDecidable (c : Fin 4 → Fin 3) :
    DecidablePred (canonicalCircuitPair c) := fun _x =>
  inferInstanceAs (Decidable (_ = (0 : ℤ) ∧ _ = (0 : ℤ)))

def ForcedSignedPair (P : (Fin 8 → Bool) → Prop) : Prop :=
  ∃ i j : Fin 8, i ≠ j ∧ ∃ s : Bool, ∀ x, P x → x i = xor s (x j)


theorem circuit_pair_0001 : ForcedSignedPair (canonicalCircuitPair ![0, 0, 0, 1]) := by
  refine ⟨3, 4, by decide, true, ?_⟩
  intro x hx
  have hc : ((univ : Finset (Fin 4)).filter (fun i => (![0, 0, 0, 1] : Fin 4 → Fin 3) i = 1)).card = 1 := by decide
  simp only [canonicalCircuitPair, hc, Fin.sum_univ_succ] at hx
  norm_num at hx
  have hs : signInt (x 3) + signInt (x 4) = 0 := by linarith only [hx.1, hx.2]
  cases hi : x 3 <;> cases hj : x 4 <;> simp [hi, hj, signInt] at hs ⊢

theorem circuit_pair_0002 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![0, 0, 0, 2])).card ≤ 40 := by
  decide

theorem circuit_pair_0010 : ForcedSignedPair (canonicalCircuitPair ![0, 0, 1, 0]) := by
  refine ⟨2, 4, by decide, true, ?_⟩
  intro x hx
  have hc : ((univ : Finset (Fin 4)).filter (fun i => (![0, 0, 1, 0] : Fin 4 → Fin 3) i = 1)).card = 1 := by decide
  simp only [canonicalCircuitPair, hc, Fin.sum_univ_succ] at hx
  norm_num at hx
  have hs : signInt (x 2) + signInt (x 4) = 0 := by linarith only [hx.1, hx.2]
  cases hi : x 2 <;> cases hj : x 4 <;> simp [hi, hj, signInt] at hs ⊢

theorem circuit_pair_0011 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![0, 0, 1, 1])).card ≤ 40 := by
  decide

theorem circuit_pair_0012 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![0, 0, 1, 2])).card ≤ 40 := by
  decide

theorem circuit_pair_0020 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![0, 0, 2, 0])).card ≤ 40 := by
  decide

theorem circuit_pair_0021 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![0, 0, 2, 1])).card ≤ 40 := by
  decide

theorem circuit_pair_0022 : ForcedSignedPair (canonicalCircuitPair ![0, 0, 2, 2]) := by
  refine ⟨0, 1, by decide, true, ?_⟩
  intro x hx
  have hc : ((univ : Finset (Fin 4)).filter (fun i => (![0, 0, 2, 2] : Fin 4 → Fin 3) i = 1)).card = 0 := by decide
  simp only [canonicalCircuitPair, hc, Fin.sum_univ_succ] at hx
  norm_num at hx
  have hs : signInt (x 0) + signInt (x 1) = 0 := by linarith only [hx.1, hx.2]
  cases hi : x 0 <;> cases hj : x 1 <;> simp [hi, hj, signInt] at hs ⊢

theorem circuit_pair_0100 : ForcedSignedPair (canonicalCircuitPair ![0, 1, 0, 0]) := by
  refine ⟨1, 4, by decide, true, ?_⟩
  intro x hx
  have hc : ((univ : Finset (Fin 4)).filter (fun i => (![0, 1, 0, 0] : Fin 4 → Fin 3) i = 1)).card = 1 := by decide
  simp only [canonicalCircuitPair, hc, Fin.sum_univ_succ] at hx
  norm_num at hx
  have hs : signInt (x 1) + signInt (x 4) = 0 := by linarith only [hx.1, hx.2]
  cases hi : x 1 <;> cases hj : x 4 <;> simp [hi, hj, signInt] at hs ⊢

theorem circuit_pair_0101 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![0, 1, 0, 1])).card ≤ 40 := by
  decide

theorem circuit_pair_0102 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![0, 1, 0, 2])).card ≤ 40 := by
  decide

theorem circuit_pair_0110 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![0, 1, 1, 0])).card ≤ 40 := by
  decide

theorem circuit_pair_0111 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![0, 1, 1, 1])).card ≤ 40 := by
  decide

theorem circuit_pair_0112 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![0, 1, 1, 2])).card ≤ 40 := by
  decide

theorem circuit_pair_0120 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![0, 1, 2, 0])).card ≤ 40 := by
  decide

theorem circuit_pair_0121 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![0, 1, 2, 1])).card ≤ 40 := by
  decide

theorem circuit_pair_0122 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![0, 1, 2, 2])).card ≤ 40 := by
  decide

theorem circuit_pair_0200 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![0, 2, 0, 0])).card ≤ 40 := by
  decide

theorem circuit_pair_0201 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![0, 2, 0, 1])).card ≤ 40 := by
  decide

theorem circuit_pair_0202 : ForcedSignedPair (canonicalCircuitPair ![0, 2, 0, 2]) := by
  refine ⟨0, 2, by decide, true, ?_⟩
  intro x hx
  have hc : ((univ : Finset (Fin 4)).filter (fun i => (![0, 2, 0, 2] : Fin 4 → Fin 3) i = 1)).card = 0 := by decide
  simp only [canonicalCircuitPair, hc, Fin.sum_univ_succ] at hx
  norm_num at hx
  have hs : signInt (x 0) + signInt (x 2) = 0 := by linarith only [hx.1, hx.2]
  cases hi : x 0 <;> cases hj : x 2 <;> simp [hi, hj, signInt] at hs ⊢

theorem circuit_pair_0210 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![0, 2, 1, 0])).card ≤ 40 := by
  decide

theorem circuit_pair_0211 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![0, 2, 1, 1])).card ≤ 40 := by
  decide

theorem circuit_pair_0212 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![0, 2, 1, 2])).card ≤ 40 := by
  decide

theorem circuit_pair_0220 : ForcedSignedPair (canonicalCircuitPair ![0, 2, 2, 0]) := by
  refine ⟨0, 3, by decide, true, ?_⟩
  intro x hx
  have hc : ((univ : Finset (Fin 4)).filter (fun i => (![0, 2, 2, 0] : Fin 4 → Fin 3) i = 1)).card = 0 := by decide
  simp only [canonicalCircuitPair, hc, Fin.sum_univ_succ] at hx
  norm_num at hx
  have hs : signInt (x 0) + signInt (x 3) = 0 := by linarith only [hx.1, hx.2]
  cases hi : x 0 <;> cases hj : x 3 <;> simp [hi, hj, signInt] at hs ⊢

theorem circuit_pair_0221 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![0, 2, 2, 1])).card ≤ 40 := by
  decide

theorem circuit_pair_0222 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![0, 2, 2, 2])).card ≤ 40 := by
  decide

theorem circuit_pair_1000 : ForcedSignedPair (canonicalCircuitPair ![1, 0, 0, 0]) := by
  refine ⟨0, 4, by decide, true, ?_⟩
  intro x hx
  have hc : ((univ : Finset (Fin 4)).filter (fun i => (![1, 0, 0, 0] : Fin 4 → Fin 3) i = 1)).card = 1 := by decide
  simp only [canonicalCircuitPair, hc, Fin.sum_univ_succ] at hx
  norm_num at hx
  have hs : signInt (x 0) + signInt (x 4) = 0 := by linarith only [hx.1, hx.2]
  cases hi : x 0 <;> cases hj : x 4 <;> simp [hi, hj, signInt] at hs ⊢

theorem circuit_pair_1001 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![1, 0, 0, 1])).card ≤ 40 := by
  decide

theorem circuit_pair_1002 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![1, 0, 0, 2])).card ≤ 40 := by
  decide

theorem circuit_pair_1010 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![1, 0, 1, 0])).card ≤ 40 := by
  decide

theorem circuit_pair_1011 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![1, 0, 1, 1])).card ≤ 40 := by
  decide

theorem circuit_pair_1012 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![1, 0, 1, 2])).card ≤ 40 := by
  decide

theorem circuit_pair_1020 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![1, 0, 2, 0])).card ≤ 40 := by
  decide

theorem circuit_pair_1021 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![1, 0, 2, 1])).card ≤ 40 := by
  decide

theorem circuit_pair_1022 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![1, 0, 2, 2])).card ≤ 40 := by
  decide

theorem circuit_pair_1100 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![1, 1, 0, 0])).card ≤ 40 := by
  decide

theorem circuit_pair_1101 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![1, 1, 0, 1])).card ≤ 40 := by
  decide

theorem circuit_pair_1102 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![1, 1, 0, 2])).card ≤ 40 := by
  decide

theorem circuit_pair_1110 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![1, 1, 1, 0])).card ≤ 40 := by
  decide

theorem circuit_pair_1111 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![1, 1, 1, 1])).card ≤ 40 := by
  decide

theorem circuit_pair_1112 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![1, 1, 1, 2])).card ≤ 40 := by
  decide

theorem circuit_pair_1120 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![1, 1, 2, 0])).card ≤ 40 := by
  decide

theorem circuit_pair_1121 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![1, 1, 2, 1])).card ≤ 40 := by
  decide

theorem circuit_pair_1122 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![1, 1, 2, 2])).card ≤ 40 := by
  decide

theorem circuit_pair_1200 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![1, 2, 0, 0])).card ≤ 40 := by
  decide

theorem circuit_pair_1201 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![1, 2, 0, 1])).card ≤ 40 := by
  decide

theorem circuit_pair_1202 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![1, 2, 0, 2])).card ≤ 40 := by
  decide

theorem circuit_pair_1210 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![1, 2, 1, 0])).card ≤ 40 := by
  decide

theorem circuit_pair_1211 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![1, 2, 1, 1])).card ≤ 40 := by
  decide

theorem circuit_pair_1212 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![1, 2, 1, 2])).card ≤ 40 := by
  decide

theorem circuit_pair_1220 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![1, 2, 2, 0])).card ≤ 40 := by
  decide

theorem circuit_pair_1221 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![1, 2, 2, 1])).card ≤ 40 := by
  decide

theorem circuit_pair_1222 : ForcedSignedPair (canonicalCircuitPair ![1, 2, 2, 2]) := by
  refine ⟨0, 4, by decide, false, ?_⟩
  intro x hx
  have hc : ((univ : Finset (Fin 4)).filter (fun i => (![1, 2, 2, 2] : Fin 4 → Fin 3) i = 1)).card = 1 := by decide
  simp only [canonicalCircuitPair, hc, Fin.sum_univ_succ] at hx
  norm_num at hx
  have hs : signInt (x 0) - signInt (x 4) = 0 := by linarith only [hx.1, hx.2]
  cases hi : x 0 <;> cases hj : x 4 <;> simp [hi, hj, signInt] at hs ⊢

theorem circuit_pair_2000 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![2, 0, 0, 0])).card ≤ 40 := by
  decide

theorem circuit_pair_2001 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![2, 0, 0, 1])).card ≤ 40 := by
  decide

theorem circuit_pair_2002 : ForcedSignedPair (canonicalCircuitPair ![2, 0, 0, 2]) := by
  refine ⟨0, 3, by decide, true, ?_⟩
  intro x hx
  have hc : ((univ : Finset (Fin 4)).filter (fun i => (![2, 0, 0, 2] : Fin 4 → Fin 3) i = 1)).card = 0 := by decide
  simp only [canonicalCircuitPair, hc, Fin.sum_univ_succ] at hx
  norm_num at hx
  have hs : signInt (x 0) + signInt (x 3) = 0 := by linarith only [hx.1, hx.2]
  cases hi : x 0 <;> cases hj : x 3 <;> simp [hi, hj, signInt] at hs ⊢

theorem circuit_pair_2010 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![2, 0, 1, 0])).card ≤ 40 := by
  decide

theorem circuit_pair_2011 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![2, 0, 1, 1])).card ≤ 40 := by
  decide

theorem circuit_pair_2012 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![2, 0, 1, 2])).card ≤ 40 := by
  decide

theorem circuit_pair_2020 : ForcedSignedPair (canonicalCircuitPair ![2, 0, 2, 0]) := by
  refine ⟨0, 2, by decide, true, ?_⟩
  intro x hx
  have hc : ((univ : Finset (Fin 4)).filter (fun i => (![2, 0, 2, 0] : Fin 4 → Fin 3) i = 1)).card = 0 := by decide
  simp only [canonicalCircuitPair, hc, Fin.sum_univ_succ] at hx
  norm_num at hx
  have hs : signInt (x 0) + signInt (x 2) = 0 := by linarith only [hx.1, hx.2]
  cases hi : x 0 <;> cases hj : x 2 <;> simp [hi, hj, signInt] at hs ⊢

theorem circuit_pair_2021 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![2, 0, 2, 1])).card ≤ 40 := by
  decide

theorem circuit_pair_2022 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![2, 0, 2, 2])).card ≤ 40 := by
  decide

theorem circuit_pair_2100 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![2, 1, 0, 0])).card ≤ 40 := by
  decide

theorem circuit_pair_2101 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![2, 1, 0, 1])).card ≤ 40 := by
  decide

theorem circuit_pair_2102 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![2, 1, 0, 2])).card ≤ 40 := by
  decide

theorem circuit_pair_2110 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![2, 1, 1, 0])).card ≤ 40 := by
  decide

theorem circuit_pair_2111 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![2, 1, 1, 1])).card ≤ 40 := by
  decide

theorem circuit_pair_2112 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![2, 1, 1, 2])).card ≤ 40 := by
  decide

theorem circuit_pair_2120 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![2, 1, 2, 0])).card ≤ 40 := by
  decide

theorem circuit_pair_2121 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![2, 1, 2, 1])).card ≤ 40 := by
  decide

theorem circuit_pair_2122 : ForcedSignedPair (canonicalCircuitPair ![2, 1, 2, 2]) := by
  refine ⟨1, 4, by decide, false, ?_⟩
  intro x hx
  have hc : ((univ : Finset (Fin 4)).filter (fun i => (![2, 1, 2, 2] : Fin 4 → Fin 3) i = 1)).card = 1 := by decide
  simp only [canonicalCircuitPair, hc, Fin.sum_univ_succ] at hx
  norm_num at hx
  have hs : signInt (x 1) - signInt (x 4) = 0 := by linarith only [hx.1, hx.2]
  cases hi : x 1 <;> cases hj : x 4 <;> simp [hi, hj, signInt] at hs ⊢

theorem circuit_pair_2200 : ForcedSignedPair (canonicalCircuitPair ![2, 2, 0, 0]) := by
  refine ⟨0, 1, by decide, true, ?_⟩
  intro x hx
  have hc : ((univ : Finset (Fin 4)).filter (fun i => (![2, 2, 0, 0] : Fin 4 → Fin 3) i = 1)).card = 0 := by decide
  simp only [canonicalCircuitPair, hc, Fin.sum_univ_succ] at hx
  norm_num at hx
  have hs : signInt (x 0) + signInt (x 1) = 0 := by linarith only [hx.1, hx.2]
  cases hi : x 0 <;> cases hj : x 1 <;> simp [hi, hj, signInt] at hs ⊢

theorem circuit_pair_2201 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![2, 2, 0, 1])).card ≤ 40 := by
  decide

theorem circuit_pair_2202 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![2, 2, 0, 2])).card ≤ 40 := by
  decide

theorem circuit_pair_2210 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![2, 2, 1, 0])).card ≤ 40 := by
  decide

theorem circuit_pair_2211 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![2, 2, 1, 1])).card ≤ 40 := by
  decide

theorem circuit_pair_2212 : ForcedSignedPair (canonicalCircuitPair ![2, 2, 1, 2]) := by
  refine ⟨2, 4, by decide, false, ?_⟩
  intro x hx
  have hc : ((univ : Finset (Fin 4)).filter (fun i => (![2, 2, 1, 2] : Fin 4 → Fin 3) i = 1)).card = 1 := by decide
  simp only [canonicalCircuitPair, hc, Fin.sum_univ_succ] at hx
  norm_num at hx
  have hs : signInt (x 2) - signInt (x 4) = 0 := by linarith only [hx.1, hx.2]
  cases hi : x 2 <;> cases hj : x 4 <;> simp [hi, hj, signInt] at hs ⊢

theorem circuit_pair_2220 :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair ![2, 2, 2, 0])).card ≤ 40 := by
  decide

theorem circuit_pair_2221 : ForcedSignedPair (canonicalCircuitPair ![2, 2, 2, 1]) := by
  refine ⟨3, 4, by decide, false, ?_⟩
  intro x hx
  have hc : ((univ : Finset (Fin 4)).filter (fun i => (![2, 2, 2, 1] : Fin 4 → Fin 3) i = 1)).card = 1 := by decide
  simp only [canonicalCircuitPair, hc, Fin.sum_univ_succ] at hx
  norm_num at hx
  have hs : signInt (x 3) - signInt (x 4) = 0 := by linarith only [hx.1, hx.2]
  cases hi : x 3 <;> cases hj : x 4 <;> simp [hi, hj, signInt] at hs ⊢

theorem canonicalCircuitPair_bound (c : Fin 4 → Fin 3)
    (hneg : c ≠ fun _ => 0) (hpos : c ≠ fun _ => 2) :
    ((univ : Finset (Fin 8 → Bool)).filter (canonicalCircuitPair c)).card ≤ 40 ∨
      ForcedSignedPair (canonicalCircuitPair c) := by
  have hc : c = ![c 0, c 1, c 2, c 3] := by ext i; fin_cases i <;> rfl
  rw [hc] at hneg hpos ⊢
  generalize c 0 = a at *
  generalize c 1 = b at *
  generalize c 2 = e at *
  generalize c 3 = f at *
  fin_cases a <;> fin_cases b <;> fin_cases e <;> fin_cases f
  · exact False.elim (hneg (by ext i; fin_cases i <;> rfl))
  · exact Or.inr circuit_pair_0001
  · exact Or.inl circuit_pair_0002
  · exact Or.inr circuit_pair_0010
  · exact Or.inl circuit_pair_0011
  · exact Or.inl circuit_pair_0012
  · exact Or.inl circuit_pair_0020
  · exact Or.inl circuit_pair_0021
  · exact Or.inr circuit_pair_0022
  · exact Or.inr circuit_pair_0100
  · exact Or.inl circuit_pair_0101
  · exact Or.inl circuit_pair_0102
  · exact Or.inl circuit_pair_0110
  · exact Or.inl circuit_pair_0111
  · exact Or.inl circuit_pair_0112
  · exact Or.inl circuit_pair_0120
  · exact Or.inl circuit_pair_0121
  · exact Or.inl circuit_pair_0122
  · exact Or.inl circuit_pair_0200
  · exact Or.inl circuit_pair_0201
  · exact Or.inr circuit_pair_0202
  · exact Or.inl circuit_pair_0210
  · exact Or.inl circuit_pair_0211
  · exact Or.inl circuit_pair_0212
  · exact Or.inr circuit_pair_0220
  · exact Or.inl circuit_pair_0221
  · exact Or.inl circuit_pair_0222
  · exact Or.inr circuit_pair_1000
  · exact Or.inl circuit_pair_1001
  · exact Or.inl circuit_pair_1002
  · exact Or.inl circuit_pair_1010
  · exact Or.inl circuit_pair_1011
  · exact Or.inl circuit_pair_1012
  · exact Or.inl circuit_pair_1020
  · exact Or.inl circuit_pair_1021
  · exact Or.inl circuit_pair_1022
  · exact Or.inl circuit_pair_1100
  · exact Or.inl circuit_pair_1101
  · exact Or.inl circuit_pair_1102
  · exact Or.inl circuit_pair_1110
  · exact Or.inl circuit_pair_1111
  · exact Or.inl circuit_pair_1112
  · exact Or.inl circuit_pair_1120
  · exact Or.inl circuit_pair_1121
  · exact Or.inl circuit_pair_1122
  · exact Or.inl circuit_pair_1200
  · exact Or.inl circuit_pair_1201
  · exact Or.inl circuit_pair_1202
  · exact Or.inl circuit_pair_1210
  · exact Or.inl circuit_pair_1211
  · exact Or.inl circuit_pair_1212
  · exact Or.inl circuit_pair_1220
  · exact Or.inl circuit_pair_1221
  · exact Or.inr circuit_pair_1222
  · exact Or.inl circuit_pair_2000
  · exact Or.inl circuit_pair_2001
  · exact Or.inr circuit_pair_2002
  · exact Or.inl circuit_pair_2010
  · exact Or.inl circuit_pair_2011
  · exact Or.inl circuit_pair_2012
  · exact Or.inr circuit_pair_2020
  · exact Or.inl circuit_pair_2021
  · exact Or.inl circuit_pair_2022
  · exact Or.inl circuit_pair_2100
  · exact Or.inl circuit_pair_2101
  · exact Or.inl circuit_pair_2102
  · exact Or.inl circuit_pair_2110
  · exact Or.inl circuit_pair_2111
  · exact Or.inl circuit_pair_2112
  · exact Or.inl circuit_pair_2120
  · exact Or.inl circuit_pair_2121
  · exact Or.inr circuit_pair_2122
  · exact Or.inr circuit_pair_2200
  · exact Or.inl circuit_pair_2201
  · exact Or.inl circuit_pair_2202
  · exact Or.inl circuit_pair_2210
  · exact Or.inl circuit_pair_2211
  · exact Or.inr circuit_pair_2212
  · exact Or.inl circuit_pair_2220
  · exact Or.inr circuit_pair_2221
  · exact False.elim (hpos (by ext i; fin_cases i <;> rfl))

end FiniteMath.NearFair.Analytic
