module
public import Review.NearFair.General.WeightedRates
public import Review.NearFair.CopyPartitionBounds
@[expose] public section
namespace NearFair.General
open Finset Tikhomirov
open scoped Classical
noncomputable section

theorem structured_probability_le_firstMoment {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    prob (bernMat p (Fin n) (Fin n)) (copyLevelStructuredEvent n k) ≤
      copyLevelSquareFirstMoment p n k := by
  have hu := prob_exists_le (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).nonneg
    (univ : Finset (Bool × CopyLevelLabel n k))
    (twoSidedEvent (fun l : CopyLevelLabel n k => copyPartitionPattern l.val))
  rw [twoSidedFirstMoment_eq] at hu
  change prob (bernMat p (Fin n) (Fin n))
    (fun W => ∃ l : Bool × CopyLevelLabel n k,
      twoSidedEvent (fun t : CopyLevelLabel n k => copyPartitionPattern t.val) l W) ≤
    2 * ∑ l : CopyLevelLabel n k, columnMass p (copyPartitionPattern l.val) ^ n
  simpa only [mem_univ, true_and] using hu

theorem upperRate_firstMoment (k : ℕ) :
    UpperRate (fun n p => copyLevelSquareFirstMoment p n k) ((1 / 2 : ℝ) ^ k) := by
  have hbase : UpperRate (fun n p => (max p (1 - p)) ^ (k * n)) ((1 / 2 : ℝ) ^ k) :=
    fun _ hb => uniformExp_bias_power k hb
  have hpoly := upperRate_poly (show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity)
    (show (0 : ℝ) ≤ 2 ^ (k + 1) by positivity) (2 * k) hbase
  apply upperRate_of_le (N := 0) (by norm_num : (0 : ℝ) < 1 / 200) ?_ hpoly
  intro n _ p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  exact copyLevelSquareFirstMoment_le hp0 hp1 (hp0.trans (le_max_left _ _))
    (le_max_left _ _) (le_max_right _ _)

theorem upperRate_structured (k : ℕ) :
    UpperRate (fun n p => prob (bernMat p (Fin n) (Fin n)) (copyLevelStructuredEvent n k))
      ((1 / 2 : ℝ) ^ k) := by
  apply upperRate_of_le (N := 0) (by norm_num : (0 : ℝ) < 1 / 200) ?_ (upperRate_firstMoment k)
  intro n _ p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  exact structured_probability_le_firstMoment hp0 hp1 n k

end
end NearFair.General
