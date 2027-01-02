module

public import Review.ExpansionLinkProof.RankBridge
public import Review.ExpansionProof.LinkFiberFour

@[expose] public section

/-! # The five-by-five array and its extension to size six -/

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkRank

open Finset Module
open scoped Classical Matrix
open FiniteMath.Boundary FiniteMath.Boundary.Expansion FiniteMath.Boundary.Links

variable {m n : ℕ}

theorem five_eq : five = board Fiber.fourBoard := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [five, board, Fiber.fourBoard]

theorem same_board (x : Fin m → Fin n → Bool) (i j : Fin m) :
    Same (board x) i j ↔ (∀ l, x i l = x j l) ∨ (∀ l, x i l = !x j l) := by
  have h1 (a b : Bool) : ((if a then (1:ℝ) else -1) = if b then 1 else -1) ↔ a = b := by
    cases a <;> cases b <;> norm_num
  have h2 (a b : Bool) : ((if a then (1:ℝ) else -1) = -if b then 1 else -1) ↔ a = !b := by
    cases a <;> cases b <;> norm_num
  unfold Same
  rw [funext_iff, funext_iff]
  exact or_congr (forall_congr' fun l => h1 _ _) (forall_congr' fun l => h2 _ _)

theorem types_board (x : Fin m → Fin n → Bool) :
    types (board x) = (univ.filter fun i : Fin m => ∀ j < i,
      ¬((∀ l, x i l = x j l) ∨ (∀ l, x i l = !x j l))).card := by
  unfold types
  congr 1
  refine filter_congr fun i _ => ?_
  simp only [same_board]

def index : Fin 6 → Fin 5 := ![0,1,2,3,4,0]

def sixBoard (i j : Fin 6) : Bool := Fiber.fourBoard (index i) (index j)

theorem six_eq : five.submatrix index index = board sixBoard := by
  rw [five_eq]
  rfl

theorem six_rank : (board sixBoard).rank = 4 := by
  refine le_antisymm ?_ ?_
  · rw [← six_eq, five_eq]
    exact (Matrix.rank_submatrix_le _ _ _).trans Fiber.four_rank.le
  · have h : board Fiber.fourBoard =
        (board sixBoard).submatrix (Fin.castLE (by decide : 5 ≤ 6)) (Fin.castLE (by decide : 5 ≤ 6)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [show 4 = (board Fiber.fourBoard).rank from Fiber.four_rank.symm, h]
    exact Matrix.rank_submatrix_le _ _ _

theorem six_types : types (board sixBoard) = 5 := by
  rw [types_board]
  decide +kernel

theorem six_symm : types (board sixBoard)ᵀ = 5 := by
  rw [show (board sixBoard)ᵀ = board (fun j i => sixBoard i j) from rfl, types_board]
  decide +kernel

theorem five_distinct (i j : Fin 5) (h : i ≠ j) : ¬ Same five i j ∧ ¬ Same fiveᵀ i j := by
  rw [five_eq, show (board Fiber.fourBoard)ᵀ = board (fun j i => Fiber.fourBoard i j) from rfl,
    same_board, same_board]
  revert i j
  decide +kernel

theorem five_witness : ¬ Witness 1 five ∧ ¬ Witness 1 fiveᵀ := by
  rw [five_eq, witness_iff, witness_iff]
  exact ⟨Fiber.miss_of_separated Fiber.fourBoard (by decide +kernel),
    Fiber.miss_of_separated (fun i j => Fiber.fourBoard j i) (by decide +kernel)⟩

theorem six_neither : Neither (board sixBoard) := by
  have hr := six_rank
  have hr' : (board sixBoard)ᵀ.rank = 4 := (Matrix.rank_transpose _).trans hr
  unfold Neither
  rw [witness_types (by decide : 4 + 2 = 6) hr, witness_types (by decide : 4 + 2 = 6) hr',
    six_types, six_symm]
  decide

end FiniteMath.Verification.ExpansionLinkRank
end
