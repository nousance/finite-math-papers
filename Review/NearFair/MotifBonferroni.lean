module

public import Review.NearFair.RelationIntersections
public import Review.NearFair.CopyRelative

@[expose] public section

/-!
# Bonferroni assembly for two-relation motifs on either side

This is the finite probability assembly shared by the scale families.
Its hypotheses are the explicitly checked one-column motif facts.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

def twoSidedEvent {n : ℕ} {Λ : Type*} (P : Λ → (Fin n → Bool) → Prop)
    (l : Bool × Λ) (M : Fin n → Fin n → Bool) : Prop :=
  if l.1 then columnEvent (P l.2) (fun i j => M j i) else columnEvent (P l.2) M

def twoSidedUnion {n : ℕ} {Λ : Type*} (P : Λ → (Fin n → Bool) → Prop)
    (M : Fin n → Fin n → Bool) : Prop := ∃ l : Bool × Λ, twoSidedEvent P l M

theorem prob_twoSidedEvent {n : ℕ} {Λ : Type*} (p : ℝ)
    (P : Λ → (Fin n → Bool) → Prop) (l : Bool × Λ) :
    prob (bernMat p (Fin n) (Fin n)) (twoSidedEvent P l) = columnMass p (P l.2) ^ n := by
  rcases l with ⟨side, l⟩
  cases side
  · change prob (bernMat p (Fin n) (Fin n)) (columnEvent (P l)) = _
    simpa only [Fintype.card_fin] using prob_columnEvent (κ := Fin n) p (P l)
  · exact (Tikhomirov.Reduction.prob_bernMat_swap p (columnEvent (P l))).trans
      (by simpa only [Fintype.card_fin] using prob_columnEvent (κ := Fin n) p (P l))

theorem twoSidedFirstMoment_eq {n : ℕ} {Λ : Type*} [Fintype Λ] (p : ℝ)
    (P : Λ → (Fin n → Bool) → Prop) :
    (∑ l : Bool × Λ, prob (bernMat p (Fin n) (Fin n)) (twoSidedEvent P l)) =
      2 * ∑ l : Λ, columnMass p (P l) ^ n := by
  simp only [prob_twoSidedEvent, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

theorem prob_twoSided_inter_le {n : ℕ} {Λ : Type*} (hn : 4 ≤ n)
    {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (P : Λ → (Fin n → Bool) → Prop) (R : Λ → Fin 2 → Fin n → ℝ)
    (hR : ∀ l, LinearIndependent ℝ (R l))
    (hPR : ∀ l x, P l x → relationPattern (R l) x)
    (hPP : ∀ l l', l ≠ l' → columnMass p (fun x => P l x ∧ P l' x) ≤ h ^ 3)
    (l l' : Bool × Λ) (hne : l ≠ l') :
    prob (bernMat p (Fin n) (Fin n))
      (fun M => twoSidedEvent P l M ∧ twoSidedEvent P l' M) ≤ h ^ (3 * n) := by
  have hrow (u v : Λ) (huv : u ≠ v) :
      prob (bernMat p (Fin n) (Fin n))
        (fun M => columnEvent (P u) M ∧ columnEvent (P v) M) ≤ h ^ (3 * n) := by
    rw [prob_columnEvent_inter, Fintype.card_fin]
    calc
      columnMass p (fun x => P u x ∧ P v x) ^ n ≤ (h ^ 3) ^ n :=
        pow_le_pow_left₀ (prob_nonneg (isLaw_bernVec hp0 hp1 (Fin n)).nonneg _) (hPP u v huv) n
      _ = _ := (pow_mul h 3 n).symm
  have hcross (u v : Λ) :
      prob (bernMat p (Fin n) (Fin n)) (fun M =>
        columnEvent (P u) M ∧ columnEvent (P v) (fun i j => M j i)) ≤ h ^ (3 * n) := by
    have hm : prob (bernMat p (Fin n) (Fin n)) (fun M =>
        columnEvent (P u) M ∧ columnEvent (P v) (fun i j => M j i)) ≤
        prob (bernMat p (Fin n) (Fin n)) (twoRelationCrossEvent (R u) (R v)) := by
      apply prob_mono (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).nonneg
      exact fun M hM => ⟨fun j => hPR u _ (hM.1 j), fun j => hPR v _ (hM.2 j)⟩
    exact hm.trans ((prob_twoRelationCross_le hp0 hp1 hh hp hpc _ _ (hR u) (hR v)).trans
      (pow_le_pow_of_le_one hh hh1 (by omega : 3 * n ≤ 4 * n - 4)))
  rcases l with ⟨side, u⟩
  rcases l' with ⟨side', v⟩
  cases side <;> cases side'
  · exact hrow u v (fun he => hne (congrArg (fun x => (false, x)) he))
  · exact hcross u v
  · exact (le_of_eq (prob_congr _ (fun _ => and_comm))).trans (hcross v u)
  · change prob (bernMat p (Fin n) (Fin n))
      (fun M => (fun N => columnEvent (P u) N ∧ columnEvent (P v) N) (fun i j => M j i)) ≤ _
    exact (le_of_eq (Tikhomirov.Reduction.prob_bernMat_swap p
      (fun N : Fin n → Fin n → Bool => columnEvent (P u) N ∧ columnEvent (P v) N))).trans
      (hrow u v (fun he => hne (congrArg (fun x => (true, x)) he)))

theorem twoSidedUnion_probability_error {n : ℕ} {Λ : Type*} [Fintype Λ]
    (hn : 4 ≤ n) {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (P : Λ → (Fin n → Bool) → Prop) (R : Λ → Fin 2 → Fin n → ℝ)
    (hR : ∀ l, LinearIndependent ℝ (R l))
    (hPR : ∀ l x, P l x → relationPattern (R l) x)
    (hPP : ∀ l l', l ≠ l' → columnMass p (fun x => P l x ∧ P l' x) ≤ h ^ 3) :
    |prob (bernMat p (Fin n) (Fin n)) (twoSidedUnion P) -
      2 * ∑ l : Λ, columnMass p (P l) ^ n| ≤
      (2 * (Fintype.card Λ : ℝ)) ^ 2 * h ^ (3 * n) := by
  have hb := prob_firstMoment_error (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).nonneg
    (univ : Finset (Bool × Λ)) (twoSidedEvent P)
  rw [twoSidedFirstMoment_eq] at hb
  simp only [mem_univ, true_and] at hb
  apply hb.trans
  calc
    (∑ l : Bool × Λ, ∑ l' ∈ (univ : Finset (Bool × Λ)).erase l,
      prob (bernMat p (Fin n) (Fin n)) (fun M => twoSidedEvent P l M ∧ twoSidedEvent P l' M))
      ≤ ∑ l : Bool × Λ, ∑ l' ∈ (univ : Finset (Bool × Λ)).erase l, h ^ (3 * n) := by
        apply sum_le_sum
        intro l _
        apply sum_le_sum
        intro l' hl'
        exact prob_twoSided_inter_le hn hp0 hp1 hh hh1 hp hpc P R hR hPR hPP
          l l' (Ne.symm (mem_erase.mp hl').1)
    _ ≤ ∑ _ : Bool × Λ, ∑ _ : Bool × Λ, h ^ (3 * n) := by
      apply sum_le_sum
      intro l _
      exact sum_le_sum_of_subset_of_nonneg (erase_subset l univ) (fun _ _ _ => pow_nonneg hh _)
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod,
        Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
      ring

end

end NearFair
