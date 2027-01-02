module
public import Review.NearFair.General.StrippingStrata
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
open scoped Classical
noncomputable section

/-- Simultaneous copy stripping with an arbitrary actual core predicate. -/
theorem prob_copyDefectStratum_event_le {n a b : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (E : (Fin n → Fin n → Bool) → Prop)
    (H : ∀ m q : ℕ, (Fin m → Fin q → Bool) → Prop)
    (hcore : ∀ r : CopyLevelLabel n a, ∀ c : CopyLevelLabel n b,
      ∀ W : Fin n → Fin n → Bool, MaximalCopyStructure r.val c.val W → E W →
        H (n - copyDefect r.val) (n - copyDefect c.val) (retainedCore r.val c.val W)) :
    prob (bernMat p (Fin n) (Fin n)) (fun W => CopyDefectStratum a b W ∧ E W) ≤
      (2 : ℝ) ^ (a + b) * (n : ℝ) ^ (2 * (a + b)) *
        h ^ (n * n - (n - a) * (n - b)) *
          prob (bernMat p (Fin (n - a)) (Fin (n - b))) (H (n - a) (n - b)) := by
  let L := CopyLevelLabel n a × CopyLevelLabel n b
  let G : L → (Fin n → Fin n → Bool) → Prop := fun l W =>
    MaximalCopyStructure l.1.val l.2.val W ∧ E W
  let B : ℝ := h ^ (n * n - (n - a) * (n - b)) *
    prob (bernMat p (Fin (n - a)) (Fin (n - b))) (H (n - a) (n - b))
  have hB : 0 ≤ B := mul_nonneg (pow_nonneg hh _)
    ((isLaw_bernMat hp0 hp1 (Fin (n - a)) (Fin (n - b))).prob_nonneg _)
  have hpoint (l : L) : prob (bernMat p (Fin n) (Fin n)) (G l) ≤ B := by
    have hsub := prob_mono (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).nonneg
      (fun W (hW : G l W) =>
        show CopyStructure l.1.val l.2.val W ∧
          H (n - copyDefect l.1.val) (n - copyDefect l.2.val) (retainedCore l.1.val l.2.val W)
          from ⟨hW.1.1, hcore l.1 l.2 W hW.1 hW.2⟩)
    have ht := prob_retainedCore_completion_le hp0 hp1 hh hp hpc l.1.val l.2.val
      (H (n - copyDefect l.1.val) (n - copyDefect l.2.val))
    have he := congrArg₂ (fun a b : ℕ =>
      prob (bernMat p (Fin (n - a)) (Fin (n - b))) (H (n - a) (n - b)))
      l.1.property l.2.property
    have hf := hsub.trans ht
    rw [he] at hf
    simpa only [l.1.property, l.2.property, B] using hf
  have hc : ∀ W, (CopyDefectStratum a b W ∧ E W) →
      ∃ l ∈ (univ : Finset L), G l W := by
    intro W hW
    refine ⟨(⟨canonicalRowPartition W, hW.1.1⟩,
      ⟨canonicalRowPartition (fun j i => W i j), hW.1.2⟩), mem_univ _, ?_⟩
    exact ⟨canonical_maximal_structure W, hW.2⟩
  have hμ := (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).nonneg
  have hu := (prob_mono hμ hc).trans (prob_exists_le hμ univ G)
  have hs := sum_le_sum (fun l (_ : l ∈ (univ : Finset L)) => hpoint l)
  have hsum : (∑ l : L, prob (bernMat p (Fin n) (Fin n)) (G l)) ≤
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
  exact ((hu.trans hsum).trans (mul_le_mul_of_nonneg_right hcard hB)).trans_eq (by dsimp [B]; ring)

end
end NearFair.General
