module

public import Review.NearFair.HigherRelationIntersections
public import Review.NearFair.CopyPartitionBonferroni

@[expose] public section

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

theorem prob_higherTwoSided_inter_le {n k : ℕ} {Λ : Type*}
    (κ : Λ → Type*) [∀ l, Fintype (κ l)] (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (P : Λ → (Fin n → Bool) → Prop) (R : ∀ l, κ l → Fin n → ℝ)
    (hR : ∀ l, LinearIndependent ℝ (R l)) (hκ : ∀ l, Fintype.card (κ l) = k)
    (hPR : ∀ l x, P l x → relationPattern (R l) x)
    (hneq : ∀ l l', l ≠ l' → relationSpace (R l) ≠ relationSpace (R l'))
    (l l' : Bool × Λ) (hne : l ≠ l') :
    prob (bernMat p (Fin n) (Fin n))
      (fun M => twoSidedEvent P l M ∧ twoSidedEvent P l' M) ≤ h ^ ((k + 1) * n) := by
  have hrow (u v : Λ) (huv : u ≠ v) :
      prob (bernMat p (Fin n) (Fin n))
        (fun M => columnEvent (P u) M ∧ columnEvent (P v) M) ≤ h ^ ((k + 1) * n) := by
    rw [prob_columnEvent_inter, Fintype.card_fin]
    have hmass : columnMass p (fun x => P u x ∧ P v x) ≤ h ^ (k + 1) := by
      apply (prob_mono (isLaw_bernVec hp0 hp1 (Fin n)).nonneg
        (fun x hx => And.intro (hPR u x hx.1) (hPR v x hx.2))).trans
      exact higherRelation_inter_mass_le hp0 hp1 hh hh1 hp hpc _ _
        (hR u) (hR v) (hκ u) (hκ v) (hneq u v huv)
    calc
      columnMass p (fun x => P u x ∧ P v x) ^ n ≤ (h ^ (k + 1)) ^ n :=
        pow_le_pow_left₀ (prob_nonneg (isLaw_bernVec hp0 hp1 (Fin n)).nonneg _) hmass n
      _ = _ := (pow_mul h (k + 1) n).symm
  have hcross (u v : Λ) :
      prob (bernMat p (Fin n) (Fin n)) (fun M =>
        columnEvent (P u) M ∧ columnEvent (P v) (fun i j => M j i)) ≤ h ^ ((k + 1) * n) := by
    have hm : prob (bernMat p (Fin n) (Fin n)) (fun M =>
        columnEvent (P u) M ∧ columnEvent (P v) (fun i j => M j i)) ≤
        prob (bernMat p (Fin n) (Fin n)) (higherRelationCrossEvent (R u) (R v)) := by
      apply prob_mono (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).nonneg
      exact fun M hM => ⟨fun j => hPR u _ (hM.1 j), fun j => hPR v _ (hM.2 j)⟩
    exact hm.trans ((prob_higherRelationCross_le hp0 hp1 hh hp hpc _ _
      (hR u) (hR v) (hκ u) (hκ v)).trans
        (pow_le_pow_of_le_one hh hh1 (crossExponent_ge hk hn)))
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

theorem higherTwoSidedUnion_probability_error {n k : ℕ} {Λ : Type*} [Fintype Λ]
    (κ : Λ → Type*) [∀ l, Fintype (κ l)] (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (P : Λ → (Fin n → Bool) → Prop) (R : ∀ l, κ l → Fin n → ℝ)
    (hR : ∀ l, LinearIndependent ℝ (R l)) (hκ : ∀ l, Fintype.card (κ l) = k)
    (hPR : ∀ l x, P l x → relationPattern (R l) x)
    (hneq : ∀ l l', l ≠ l' → relationSpace (R l) ≠ relationSpace (R l')) :
    |prob (bernMat p (Fin n) (Fin n)) (twoSidedUnion P) -
      2 * ∑ l : Λ, columnMass p (P l) ^ n| ≤
      (2 * (Fintype.card Λ : ℝ)) ^ 2 * h ^ ((k + 1) * n) := by
  have hb := prob_firstMoment_error (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).nonneg
    (univ : Finset (Bool × Λ)) (twoSidedEvent P)
  rw [twoSidedFirstMoment_eq] at hb
  simp only [mem_univ, true_and] at hb
  apply hb.trans
  calc
    (∑ l : Bool × Λ, ∑ l' ∈ (univ : Finset (Bool × Λ)).erase l,
      prob (bernMat p (Fin n) (Fin n)) (fun M => twoSidedEvent P l M ∧ twoSidedEvent P l' M))
      ≤ ∑ l : Bool × Λ, ∑ l' ∈ (univ : Finset (Bool × Λ)).erase l, h ^ ((k + 1) * n) := by
        apply sum_le_sum
        intro l _
        apply sum_le_sum
        intro l' hl'
        exact prob_higherTwoSided_inter_le κ hk hn hp0 hp1 hh hh1 hp hpc P R hR hκ hPR hneq
          l l' (Ne.symm (mem_erase.mp hl').1)
    _ ≤ ∑ _ : Bool × Λ, ∑ _ : Bool × Λ, h ^ ((k + 1) * n) := by
      apply sum_le_sum
      intro l _
      exact sum_le_sum_of_subset_of_nonneg (erase_subset l univ) (fun _ _ _ => pow_nonneg hh _)
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod,
        Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
      ring

end

end NearFair
