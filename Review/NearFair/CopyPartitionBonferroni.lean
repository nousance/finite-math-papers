module

public import Review.NearFair.CopyPartitionOverlap
public import Review.NearFair.MotifBonferroni

@[expose] public section

/-!
# Closed finite-size structured error at every corank

The first moment ranges over actual canonical signed partitions. Its
polynomial counting and overlap bounds have no analytic remainder input.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

def copyLevelStructuredEvent (n k : ℕ) : (Fin n → Fin n → Bool) → Prop :=
  twoSidedUnion (fun l : CopyLevelLabel n k => copyPartitionPattern l.val)

def copyLevelSquareFirstMoment (p : ℝ) (n k : ℕ) : ℝ :=
  2 * ∑ l : CopyLevelLabel n k, columnMass p (copyPartitionPattern l.val) ^ n

theorem copyLevelSquareFirstMoment_half (n k : ℕ) :
    copyLevelSquareFirstMoment (1 / 2) n k =
      2 * (Fintype.card (CopyLevelLabel n k) : ℝ) * (1 / 2 : ℝ) ^ (k * n) := by
  unfold copyLevelSquareFirstMoment
  simp_rw [copyLevel_mass_half]
  rw [← pow_mul]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring

theorem crossExponent_ge {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) :
    (k + 1) * n ≤ 2 * k * n - k * k := by
  apply Nat.le_sub_of_add_le
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hm := Nat.mul_le_mul_left (t + 1) hn
  nlinarith

theorem prob_copyLevelSquare_inter_le {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (l l' : Bool × CopyLevelLabel n k) (hne : l ≠ l') :
    prob (bernMat p (Fin n) (Fin n)) (fun M =>
      twoSidedEvent (fun t : CopyLevelLabel n k => copyPartitionPattern t.val) l M ∧
      twoSidedEvent (fun t : CopyLevelLabel n k => copyPartitionPattern t.val) l' M) ≤
      h ^ ((k + 1) * n) := by
  have hrow (u v : CopyLevelLabel n k) (hne' : u ≠ v) :
      prob (bernMat p (Fin n) (Fin n)) (fun M =>
        columnEvent (copyPartitionPattern u.val) M ∧ columnEvent (copyPartitionPattern v.val) M) ≤
        h ^ ((k + 1) * n) := by
    rw [prob_columnEvent_inter, Fintype.card_fin]
    calc
      columnMass p (fun x => copyPartitionPattern u.val x ∧ copyPartitionPattern v.val x) ^ n ≤
          (h ^ (k + 1)) ^ n :=
        pow_le_pow_left₀ (prob_nonneg (isLaw_bernVec hp0 hp1 (Fin n)).nonneg _)
          (copyLevelPattern_inter_le hp0 hp1 hh hh1 hp hpc u v hne') n
      _ = _ := (pow_mul h (k + 1) n).symm
  have hcross (u v : CopyLevelLabel n k) :
      prob (bernMat p (Fin n) (Fin n)) (fun M =>
        columnEvent (copyPartitionPattern u.val) M ∧
        columnEvent (copyPartitionPattern v.val) (fun i j => M j i)) ≤ h ^ ((k + 1) * n) :=
    (prob_copyLevelCross_le hp0 hp1 hh hp hpc u v).trans
      (pow_le_pow_of_le_one hh hh1 (crossExponent_ge hk hn))
  rcases l with ⟨side, u⟩
  rcases l' with ⟨side', v⟩
  cases side <;> cases side'
  · exact hrow u v (fun he => hne (congrArg (fun t => (false, t)) he))
  · exact hcross u v
  · exact (le_of_eq (prob_congr _ (fun _ => and_comm))).trans (hcross v u)
  · exact (le_of_eq (Tikhomirov.Reduction.prob_bernMat_swap p
      (fun M : Fin n → Fin n → Bool =>
        columnEvent (copyPartitionPattern u.val) M ∧ columnEvent (copyPartitionPattern v.val) M))).trans
      (hrow u v (fun he => hne (congrArg (fun t => (true, t)) he)))

theorem copyLevelStructured_probability_error_card {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h) :
    |prob (bernMat p (Fin n) (Fin n)) (copyLevelStructuredEvent n k) -
      copyLevelSquareFirstMoment p n k| ≤
      (2 * (Fintype.card (CopyLevelLabel n k) : ℝ)) ^ 2 * h ^ ((k + 1) * n) := by
  let P := fun l : CopyLevelLabel n k => copyPartitionPattern l.val
  have hb := prob_firstMoment_error (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).nonneg
    (univ : Finset (Bool × CopyLevelLabel n k)) (twoSidedEvent P)
  rw [twoSidedFirstMoment_eq] at hb
  simp only [mem_univ, true_and] at hb
  apply hb.trans
  calc
    (∑ l : Bool × CopyLevelLabel n k, ∑ l' ∈ (univ : Finset (Bool × CopyLevelLabel n k)).erase l,
      prob (bernMat p (Fin n) (Fin n)) (fun M => twoSidedEvent P l M ∧ twoSidedEvent P l' M))
      ≤ ∑ l : Bool × CopyLevelLabel n k,
          ∑ l' ∈ (univ : Finset (Bool × CopyLevelLabel n k)).erase l, h ^ ((k + 1) * n) := by
        apply sum_le_sum
        intro l _
        apply sum_le_sum
        intro l' hl'
        exact prob_copyLevelSquare_inter_le hk hn hp0 hp1 hh hh1 hp hpc
          l l' (Ne.symm (mem_erase.mp hl').1)
    _ ≤ ∑ _ : Bool × CopyLevelLabel n k, ∑ _ : Bool × CopyLevelLabel n k, h ^ ((k + 1) * n) := by
      apply sum_le_sum
      intro l _
      exact sum_le_sum_of_subset_of_nonneg (erase_subset l univ) (fun _ _ _ => pow_nonneg hh _)
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod,
        Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
      ring

theorem copyLevelStructured_probability_error {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h) :
    |prob (bernMat p (Fin n) (Fin n)) (copyLevelStructuredEvent n k) -
      copyLevelSquareFirstMoment p n k| ≤
      ((2 : ℝ) ^ (k + 1)) ^ 2 * (n : ℝ) ^ (4 * k) * h ^ ((k + 1) * n) := by
  have hb := copyLevelStructured_probability_error_card hk hn hp0 hp1 hh hh1 hp hpc
  have hc : (Fintype.card (CopyLevelLabel n k) : ℝ) ≤ (2 : ℝ) ^ k * (n : ℝ) ^ (2 * k) := by
    exact_mod_cast card_copyLevelLabel_le n k
  have hc2 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (Fintype.card (CopyLevelLabel n k) : ℝ))
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2)) 2
  have he : (2 * ((2 : ℝ) ^ k * (n : ℝ) ^ (2 * k))) ^ 2 =
      ((2 : ℝ) ^ (k + 1)) ^ 2 * (n : ℝ) ^ (4 * k) := by
    have hnexp : (n : ℝ) ^ (4 * k) = ((n : ℝ) ^ (2 * k)) ^ 2 := by
      rw [← pow_mul]
      congr 1
      omega
    rw [hnexp, pow_succ (2 : ℝ) k]
    ring
  rw [he] at hc2
  exact hb.trans (mul_le_mul_of_nonneg_right hc2 (pow_nonneg hh _))

theorem copyLevelStructuredEvent_forces_rank_defect {n k : ℕ}
    (M : Fin n → Fin n → Bool) (hM : copyLevelStructuredEvent n k M) :
    (signMatrixRect M).rank + k ≤ n := by
  obtain ⟨⟨side, l⟩, hl⟩ := hM
  cases side
  · exact copyLevel_event_forces_rank_defect l M hl
  · have h := copyLevel_event_forces_rank_defect l (fun i j => M j i) hl
    change (signMatrixRect M).transpose.rank + k ≤ n at h
    simpa only [rank_transpose] using h

end

end NearFair
