module
public import Review.NearFair.General.Stripping
public import Review.NearFair.General.StrippingShrink
public import Review.NearFair.CopyPartitionCount
public import Review.NearFair.CopyPartitionBonferroni
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
open scoped Classical
noncomputable section

def CopyDefectStratum {m n : ℕ} (a b : ℕ) (W : Fin m → Fin n → Bool) : Prop :=
  copyDefect (canonicalRowPartition W) = a ∧
    copyDefect (canonicalRowPartition (fun j i => W i j)) = b

theorem copyLevelStructured_iff_defects {n k : ℕ} (W : Fin n → Fin n → Bool) :
    copyLevelStructuredEvent n k W ↔
      k ≤ copyDefect (canonicalRowPartition W) ∨
        k ≤ copyDefect (canonicalRowPartition (fun j i => W i j)) := by
  constructor
  · rintro ⟨⟨side, l⟩, hW⟩
    cases side
    · exact Or.inl ((exists_level_iff_maximal_defect W).mp ⟨l, hW⟩)
    · exact Or.inr ((exists_level_iff_maximal_defect (fun j i => W i j)).mp ⟨l, hW⟩)
  · rintro (h | h)
    · obtain ⟨l, hl⟩ := (exists_level_iff_maximal_defect W).mpr h
      exact ⟨(false, l), hl⟩
    · obtain ⟨l, hl⟩ := (exists_level_iff_maximal_defect (fun j i => W i j)).mpr h
      exact ⟨(true, l), hl⟩

theorem outside_structured_stratum_cover {n k : ℕ} (W : Fin n → Fin n → Bool)
    (hW : (signMatrixRect W).rank + k ≤ n ∧ ¬copyLevelStructuredEvent n k W) :
    ∃ a ∈ range k, ∃ b ∈ range k,
      CopyDefectStratum a b W ∧ (signMatrixRect W).rank + k ≤ n := by
  rw [copyLevelStructured_iff_defects] at hW
  have ha : copyDefect (canonicalRowPartition W) < k := by omega
  have hb : copyDefect (canonicalRowPartition (fun j i => W i j)) < k := by omega
  exact ⟨_, mem_range.mpr ha, _, mem_range.mpr hb, ⟨rfl, rfl⟩, hW.1⟩

theorem prob_copyDefectStratum_rank_le {n k a b : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (ha : a ≤ k) :
    prob (bernMat p (Fin n) (Fin n))
      (fun W => CopyDefectStratum a b W ∧ (signMatrixRect W).rank + k ≤ n) ≤
      (2 : ℝ) ^ (a + b) * (n : ℝ) ^ (2 * (a + b)) *
        h ^ (n * n - (n - a) * (n - b)) * D p (k - a) (n - a) (n - b) := by
  let L := CopyLevelLabel n a × CopyLevelLabel n b
  let E : L → (Fin n → Fin n → Bool) → Prop := fun l W =>
    MaximalCopyStructure l.1.val l.2.val W ∧ (signMatrixRect W).rank + k ≤ n
  let B : ℝ := h ^ (n * n - (n - a) * (n - b)) * D p (k - a) (n - a) (n - b)
  have hB : 0 ≤ B := mul_nonneg (pow_nonneg hh _)
    ((isLaw_bernMat hp0 hp1 (Fin (n - a)) (Fin (n - b))).prob_nonneg _)
  have hpoint (l : L) : prob (bernMat p (Fin n) (Fin n)) (E l) ≤ B := by
    have ht := prob_maximal_structure_rank_le hp0 hp1 hh hp hpc l.1.val l.2.val
      (by simpa only [l.1.property] using ha)
    simpa only [l.1.property, l.2.property] using ht
  have hc : ∀ W, (CopyDefectStratum a b W ∧ (signMatrixRect W).rank + k ≤ n) →
      ∃ l ∈ (univ : Finset L), E l W := by
    intro W hW
    refine ⟨(⟨canonicalRowPartition W, hW.1.1⟩,
      ⟨canonicalRowPartition (fun j i => W i j), hW.1.2⟩), mem_univ _, ?_⟩
    exact ⟨canonical_maximal_structure W, hW.2⟩
  have hμ := (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).nonneg
  have hu := (prob_mono hμ hc).trans (prob_exists_le hμ univ E)
  have hs := sum_le_sum (fun l (_ : l ∈ (univ : Finset L)) => hpoint l)
  have hsum : (∑ l : L, prob (bernMat p (Fin n) (Fin n)) (E l)) ≤
      ((Fintype.card (CopyLevelLabel n a) : ℝ) * Fintype.card (CopyLevelLabel n b)) * B := by
    simpa only [sum_const, card_univ, nsmul_eq_mul, L, Fintype.card_prod, Nat.cast_mul] using hs
  have hca : (Fintype.card (CopyLevelLabel n a) : ℝ) ≤ (2 : ℝ) ^ a * (n : ℝ) ^ (2 * a) :=
    by exact_mod_cast card_copyLevelLabel_le n a
  have hcb : (Fintype.card (CopyLevelLabel n b) : ℝ) ≤ (2 : ℝ) ^ b * (n : ℝ) ^ (2 * b) :=
    by exact_mod_cast card_copyLevelLabel_le n b
  have hcard : (Fintype.card (CopyLevelLabel n a) : ℝ) * Fintype.card (CopyLevelLabel n b) ≤
      (2 : ℝ) ^ (a + b) * (n : ℝ) ^ (2 * (a + b)) := by
    calc _ ≤ ((2 : ℝ) ^ a * (n : ℝ) ^ (2 * a)) *
          ((2 : ℝ) ^ b * (n : ℝ) ^ (2 * b)) := mul_le_mul hca hcb (by positivity) (by positivity)
      _ = _ := by simp only [Nat.mul_add, pow_add]; ring
  have ht := (hu.trans hsum).trans (mul_le_mul_of_nonneg_right hcard hB)
  exact ht.trans_eq (by dsimp [B]; ring)

end
end NearFair.General
