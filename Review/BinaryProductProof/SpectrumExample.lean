module

public import Review.BinaryProductProof.SpectrumTotal

@[expose] public section

noncomputable section
namespace SignProjection.Spectrum

open Finset Hierarchy Labels
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {e : ℕ}

private lemma nine (rows : Fintype.card I = 129) (cols : Fintype.card J = 15)
    (low : 1 ≤ e) (small : e ≤ 2) :
    (8:ℕ).factorial * 2^9 * (family I J 8 e).ncard =
      (129:ℕ).choose e * ((16:ℕ).descFactorial 15 * (128:ℕ).descFactorial (129-e) * 2^144) := by
  have c := (total_count (I := I) (J := J) (h := 8) (by decide)
    (by rw [cols]; decide) (by rw [rows,cols]; decide) low small (by omega)).2
  rw [rows,cols] at c
  exact c

-- At rank nine the double-deletion sector is 64 times the nonempty
-- single-deletion sector, for any labels on 129 rows and 15 columns.
theorem rank_nine_ratio (rows : Fintype.card I = 129) (cols : Fintype.card J = 15) :
    0 < (family I J 8 1).ncard ∧ (family I J 8 2).ncard = 64 * (family I J 8 1).ncard := by
  have c₁ := nine rows cols (e := 1) (by decide) (by decide)
  have c₂ := nine rows cols (e := 2) (by decide) (by decide)
  have same : (128:ℕ).descFactorial (129-1) = (128:ℕ).descFactorial (129-2) := by
    change (128:ℕ).descFactorial (127+1) = (128:ℕ).descFactorial 127
    rw [Nat.descFactorial_succ,show 128-127 = 1 by rfl,one_mul]
  rw [same,Nat.choose_one_right] at c₁
  constructor
  · apply Nat.pos_of_mul_pos_left (a := (8:ℕ).factorial * 2^9)
    rw [c₁]
    exact Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos
      (Nat.descFactorial_pos.mpr (by decide)) (Nat.descFactorial_pos.mpr (by decide)))
      (by positivity))
  · apply Nat.eq_of_mul_eq_mul_left (show 0 < (8:ℕ).factorial * 2^9 by positivity)
    have ratio : (129:ℕ).choose 2 = 64 * 129 := by rw [Nat.choose_two_right]
    rw [c₂,mul_left_comm _ 64,c₁,← mul_assoc 64,ratio]

end SignProjection.Spectrum
end
