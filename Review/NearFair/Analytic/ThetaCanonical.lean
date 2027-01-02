module

public import Review.NearFair.Analytic.ThetaExclusion
public import Review.NearFair.CopyCover

@[expose] public section

namespace FiniteMath.NearFair.Analytic

open Finset Tikhomirov
open _root_.NearFair

def pairIndex (j : Fin 3) (b : Bool) : Fin 6 :=
  ⟨2 * j.val + (if b then 1 else 0), by cases b <;> simp <;> omega⟩

def pairPartition (p : Fin 6 → Fin 6) : Finset (Finset (Fin 6)) :=
  univ.image (fun j : Fin 3 => {p (pairIndex j false), p (pairIndex j true)})

theorem matchingPartition_cons_0_0 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 0 (Fin.cons 0 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 0 (Fin.cons 0 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_0_1 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 0 (Fin.cons 1 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 0 (Fin.cons 1 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_0_2 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 0 (Fin.cons 2 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 0 (Fin.cons 2 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_0_3 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 0 (Fin.cons 3 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 0 (Fin.cons 3 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_0_4 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 0 (Fin.cons 4 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 0 (Fin.cons 4 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_0_5 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 0 (Fin.cons 5 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 0 (Fin.cons 5 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_1_0 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 1 (Fin.cons 0 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 1 (Fin.cons 0 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_1_1 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 1 (Fin.cons 1 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 1 (Fin.cons 1 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_1_2 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 1 (Fin.cons 2 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 1 (Fin.cons 2 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_1_3 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 1 (Fin.cons 3 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 1 (Fin.cons 3 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_1_4 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 1 (Fin.cons 4 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 1 (Fin.cons 4 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_1_5 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 1 (Fin.cons 5 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 1 (Fin.cons 5 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_2_0 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 2 (Fin.cons 0 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 2 (Fin.cons 0 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_2_1 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 2 (Fin.cons 1 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 2 (Fin.cons 1 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_2_2 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 2 (Fin.cons 2 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 2 (Fin.cons 2 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_2_3 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 2 (Fin.cons 3 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 2 (Fin.cons 3 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_2_4 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 2 (Fin.cons 4 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 2 (Fin.cons 4 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_2_5 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 2 (Fin.cons 5 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 2 (Fin.cons 5 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_3_0 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 3 (Fin.cons 0 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 3 (Fin.cons 0 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_3_1 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 3 (Fin.cons 1 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 3 (Fin.cons 1 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_3_2 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 3 (Fin.cons 2 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 3 (Fin.cons 2 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_3_3 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 3 (Fin.cons 3 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 3 (Fin.cons 3 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_3_4 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 3 (Fin.cons 4 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 3 (Fin.cons 4 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_3_5 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 3 (Fin.cons 5 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 3 (Fin.cons 5 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_4_0 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 4 (Fin.cons 0 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 4 (Fin.cons 0 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_4_1 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 4 (Fin.cons 1 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 4 (Fin.cons 1 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_4_2 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 4 (Fin.cons 2 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 4 (Fin.cons 2 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_4_3 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 4 (Fin.cons 3 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 4 (Fin.cons 3 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_4_4 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 4 (Fin.cons 4 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 4 (Fin.cons 4 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_4_5 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 4 (Fin.cons 5 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 4 (Fin.cons 5 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_5_0 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 5 (Fin.cons 0 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 5 (Fin.cons 0 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_5_1 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 5 (Fin.cons 1 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 5 (Fin.cons 1 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_5_2 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 5 (Fin.cons 2 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 5 (Fin.cons 2 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_5_3 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 5 (Fin.cons 3 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 5 (Fin.cons 3 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_5_4 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 5 (Fin.cons 4 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 5 (Fin.cons 4 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_5_5 (c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons 5 (Fin.cons 5 (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons 5 (Fin.cons 5 (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases c <;> revert v <;> decide +kernel

theorem matchingPartition_cons_complete (a b c : Fin 6) (v : Fin 3 → Fin 6) :
    Function.Bijective (Fin.cons a (Fin.cons b (Fin.cons c v))) →
    ∃ t : Fin 15, pairPartition (Fin.cons a (Fin.cons b (Fin.cons c v))) =
      pairPartition (matchingOrder t) := by
  fin_cases a <;> fin_cases b
  · exact matchingPartition_cons_0_0 c v
  · exact matchingPartition_cons_0_1 c v
  · exact matchingPartition_cons_0_2 c v
  · exact matchingPartition_cons_0_3 c v
  · exact matchingPartition_cons_0_4 c v
  · exact matchingPartition_cons_0_5 c v
  · exact matchingPartition_cons_1_0 c v
  · exact matchingPartition_cons_1_1 c v
  · exact matchingPartition_cons_1_2 c v
  · exact matchingPartition_cons_1_3 c v
  · exact matchingPartition_cons_1_4 c v
  · exact matchingPartition_cons_1_5 c v
  · exact matchingPartition_cons_2_0 c v
  · exact matchingPartition_cons_2_1 c v
  · exact matchingPartition_cons_2_2 c v
  · exact matchingPartition_cons_2_3 c v
  · exact matchingPartition_cons_2_4 c v
  · exact matchingPartition_cons_2_5 c v
  · exact matchingPartition_cons_3_0 c v
  · exact matchingPartition_cons_3_1 c v
  · exact matchingPartition_cons_3_2 c v
  · exact matchingPartition_cons_3_3 c v
  · exact matchingPartition_cons_3_4 c v
  · exact matchingPartition_cons_3_5 c v
  · exact matchingPartition_cons_4_0 c v
  · exact matchingPartition_cons_4_1 c v
  · exact matchingPartition_cons_4_2 c v
  · exact matchingPartition_cons_4_3 c v
  · exact matchingPartition_cons_4_4 c v
  · exact matchingPartition_cons_4_5 c v
  · exact matchingPartition_cons_5_0 c v
  · exact matchingPartition_cons_5_1 c v
  · exact matchingPartition_cons_5_2 c v
  · exact matchingPartition_cons_5_3 c v
  · exact matchingPartition_cons_5_4 c v
  · exact matchingPartition_cons_5_5 c v

theorem matchingPartition_complete (p : Fin 6 → Fin 6) (hp : Function.Bijective p) :
    ∃ t : Fin 15, pairPartition p = pairPartition (matchingOrder t) := by
  have he : p = Fin.cons (p 0) (Fin.cons (p 1) (Fin.cons (p 2)
      (fun i => p i.succ.succ.succ))) := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact matchingPartition_cons_complete _ _ _ _ (he ▸ hp)

end FiniteMath.NearFair.Analytic
