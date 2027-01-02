module

public import Review.NearFair.CopyCross
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-!
# Closed first-scale Bonferroni remainder at corank two

This file proves an explicit finite-size error for the union of the actual
row and column labels. The probability of additional, unstructured rank
defects is a different estimate and is not assumed here.
-/

namespace NearFair

open Finset Tikhomirov
open scoped Classical

noncomputable section

theorem prob_copy2Square_inter_le {n : ℕ} (hn : 4 ≤ n) {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (l l' : Copy2SquareLabel n) (hne : l ≠ l') :
    prob (bernMat p (Fin n) (Fin n))
      (fun M => copy2SquareEvent l M ∧ copy2SquareEvent l' M) ≤ h ^ (3 * n) := by
  have hrow (u v : Copy2Label n) (hne' : u ≠ v) :
      prob (bernMat p (Fin n) (Fin n))
        (fun M => columnEvent (copy2Pattern u) M ∧ columnEvent (copy2Pattern v) M) ≤ h ^ (3 * n) := by
    rw [prob_columnEvent_inter, Fintype.card_fin]
    calc columnMass p (fun x => copy2Pattern u x ∧ copy2Pattern v x) ^ n ≤ (h ^ 3) ^ n :=
        pow_le_pow_left₀ (prob_nonneg (isLaw_bernVec hp0 hp1 (Fin n)).nonneg _)
          (copy2Pattern_inter_le hp0 hp1 hh hp hpc u v hne') n
      _ = _ := (pow_mul h 3 n).symm
  have hcross (u v : Copy2Label n) :
      prob (bernMat p (Fin n) (Fin n)) (copy2CrossEvent u v) ≤ h ^ (3 * n) :=
    (prob_copy2Cross_le hp0 hp1 hh hp hpc u v).trans
      (pow_le_pow_of_le_one hh hh1 (by omega : 3 * n ≤ 4 * n - 4))
  rcases l with ⟨side, u⟩
  rcases l' with ⟨side', v⟩
  cases side <;> cases side'
  · exact hrow u v (fun he => hne (congrArg (fun x => (false, x)) he))
  · exact hcross u v
  · have he : prob (bernMat p (Fin n) (Fin n))
        (fun M => copy2SquareEvent (true, u) M ∧ copy2SquareEvent (false, v) M) =
          prob (bernMat p (Fin n) (Fin n)) (copy2CrossEvent v u) :=
      prob_congr _ (fun _ => and_comm)
    rw [he]
    exact hcross v u
  · change prob (bernMat p (Fin n) (Fin n))
      (fun M => (fun N => columnEvent (copy2Pattern u) N ∧ columnEvent (copy2Pattern v) N)
        (fun i j => M j i)) ≤ _
    have he := Tikhomirov.Reduction.prob_bernMat_swap p
      (fun N : Fin n → Fin n → Bool => columnEvent (copy2Pattern u) N ∧ columnEvent (copy2Pattern v) N)
    exact (le_of_eq he).trans (hrow u v (fun he => hne (congrArg (fun x => (true, x)) he)))

theorem copy2SquareOverlap_le_card {n : ℕ} (hn : 4 ≤ n) {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h) :
    copy2SquareOverlap p n ≤ (Fintype.card (Copy2SquareLabel n) : ℝ) ^ 2 * h ^ (3 * n) := by
  unfold copy2SquareOverlap
  calc (∑ l : Copy2SquareLabel n, ∑ l' ∈ (univ : Finset (Copy2SquareLabel n)).erase l,
        prob (bernMat p (Fin n) (Fin n))
          (fun M => copy2SquareEvent l M ∧ copy2SquareEvent l' M))
      ≤ ∑ l : Copy2SquareLabel n, ∑ l' ∈ (univ : Finset (Copy2SquareLabel n)).erase l,
          h ^ (3 * n) := by
        apply sum_le_sum
        intro l _
        apply sum_le_sum
        intro l' hl'
        exact prob_copy2Square_inter_le hn hp0 hp1 hh hh1 hp hpc l l' (Ne.symm (mem_erase.mp hl').1)
    _ ≤ ∑ _ : Copy2SquareLabel n, ∑ _ : Copy2SquareLabel n, h ^ (3 * n) := by
      apply sum_le_sum
      intro l _
      exact sum_le_sum_of_subset_of_nonneg (erase_subset l univ) (fun _ _ _ => pow_nonneg hh _)
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      ring

theorem card_copy2SquareLabel_le {n : ℕ} (hn : 1 ≤ n) :
    (Fintype.card (Copy2SquareLabel n) : ℝ) ≤ 32 * (n : ℝ) ^ 4 := by
  have h3 : (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast Nat.choose_le_pow n 3
  have h4 : (n.choose 4 : ℝ) ≤ (n : ℝ) ^ 4 := by exact_mod_cast Nat.choose_le_pow n 4
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h34 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
    nlinarith [mul_nonneg (pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) 3) (sub_nonneg.mpr hn')]
  simp only [Copy2SquareLabel, Fintype.card_prod, Fintype.card_bool, card_copy2Label]
  push_cast
  linarith

/-- A uniform, explicit error bound for the actual label union. -/
theorem copy2SquareOverlap_le {n : ℕ} (hn : 4 ≤ n) {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h) :
    copy2SquareOverlap p n ≤ 1024 * (n : ℝ) ^ 8 * h ^ (3 * n) := by
  have hc := card_copy2SquareLabel_le (n := n) (by omega)
  have hc2 := pow_le_pow_left₀ (Nat.cast_nonneg (Fintype.card (Copy2SquareLabel n))) hc 2
  have hb := copy2SquareOverlap_le_card hn hp0 hp1 hh hh1 hp hpc
  refine hb.trans ?_
  have he : (32 * (n : ℝ) ^ 4) ^ 2 = 1024 * (n : ℝ) ^ 8 := by ring
  rw [he] at hc2
  exact mul_le_mul_of_nonneg_right hc2 (pow_nonneg hh _)

def copy2StructuredEvent (n : ℕ) (M : Fin n → Fin n → Bool) : Prop :=
  ∃ l : Copy2SquareLabel n, copy2SquareEvent l M

theorem copy2Structured_probability_error {n : ℕ} (hn : 4 ≤ n) {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h) :
    |prob (bernMat p (Fin n) (Fin n)) (copy2StructuredEvent n) - copy2SquareFirstMoment p n| ≤
      1024 * (n : ℝ) ^ 8 * h ^ (3 * n) := by
  have hb := prob_firstMoment_error (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).nonneg
    (univ : Finset (Copy2SquareLabel n)) copy2SquareEvent
  have he : |prob (bernMat p (Fin n) (Fin n)) (copy2StructuredEvent n) -
      copy2SquareFirstMoment p n| ≤ copy2SquareOverlap p n := by
    unfold copy2StructuredEvent copy2SquareFirstMoment copy2SquareOverlap
    simpa only [mem_univ, true_and] using hb
  exact he.trans (copy2SquareOverlap_le hn hp0 hp1 hh hh1 hp hpc)

/-- On a fixed one-percent bias window, the first-scale structured-event
error has exponential base `0.132651`, times the displayed polynomial. -/
theorem copy2Structured_probability_error_near_fair {n : ℕ} (hn : 4 ≤ n)
    {p : ℝ} (hp : |p - 1 / 2| ≤ 1 / 100) :
    |prob (bernMat p (Fin n) (Fin n)) (copy2StructuredEvent n) - copy2SquareFirstMoment p n| ≤
      1024 * (n : ℝ) ^ 8 * (132651 / 1000000 : ℝ) ^ n := by
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hb := copy2Structured_probability_error (h := 51 / 100) hn hp0 hp1
    (by norm_num) (by norm_num) (by linarith [(abs_le.mp hp).2])
    (by linarith [(abs_le.mp hp).1])
  norm_num [pow_mul] at hb
  exact hb

end

end NearFair
