module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! # A greedy count for ordered lists under a relation

The allowed values at each step have at most `N` elements. At most `h` of
them keep more than an `η` fraction of any candidate set. -/

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical

variable {α : Type} [Fintype α]

/-- Lists with entry `i` in `X` and `P i`, and every earlier entry related to every later one. -/
def chains (r : α → α → Prop) (R : ℕ) (P : Fin R → Finset α) (X : Finset α) :
    Finset (Fin R → α) :=
  univ.filter fun z => (∀ i, z i ∈ X ∧ z i ∈ P i) ∧ ∀ i j, i < j → r (z i) (z j)

theorem chains_succ (r : α → α → Prop) (R : ℕ) (P : Fin (R+1) → Finset α) (X : Finset α) :
    (chains r (R+1) P X).card ≤
      ∑ a ∈ X ∩ P 0, (chains r R (fun i => P i.succ) (X.filter (r a))).card := by
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun z => ⟨z 0, fun i => z i.succ⟩) ?_ ?_
  · intro z hz
    simp only [chains, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_inter, chains, mem_filter, mem_univ,
      true_and]
    exact ⟨hz.1 0, fun i => ⟨⟨(hz.1 _).1, hz.2 _ _ (Fin.succ_pos i)⟩, (hz.1 _).2⟩,
      fun i j h => hz.2 _ _ (Fin.succ_lt_succ_iff.2 h)⟩
  · intro z _ w _ h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    funext i
    refine Fin.cases h.1 (fun j => congrFun h.2 j) i

theorem chains_card_le (r : α → α → Prop) (η : ℝ) (h0 : 0 < η) (N h : ℕ)
    (hN : 1 ≤ N) (hh : 1 ≤ h) (R : ℕ) : ∀ (P : Fin R → Finset α) (_ : ∀ i, (P i).card ≤ N)
    (_ : ∀ i (X : Finset α), ((X ∩ P i).filter
      fun a => η * X.card < ((X.filter (r a)).card : ℝ)).card ≤ h)
    (X : Finset α) (l : ℕ), (X.card : ℝ) * η ^ l < 1 →
    (chains r R P X).card ≤ 2 ^ R * h ^ R * N ^ l := by
  induction R with
  | zero =>
    intro P _ _ X l _
    calc (chains r 0 P X).card ≤ (univ : Finset (Fin 0 → α)).card := card_le_card (filter_subset _ _)
      _ = 1 := by simp
      _ ≤ _ := by simpa using Nat.one_le_pow l N hN
  | succ R ih =>
    intro P hP hH X l hX
    refine (chains_succ r R P X).trans ?_
    rw [← sum_filter_add_sum_filter_not (X ∩ P 0)
      (fun a => η * X.card < ((X.filter (r a)).card : ℝ))]
    have A : ∑ a ∈ (X ∩ P 0).filter (fun a => η * X.card < ((X.filter (r a)).card : ℝ)),
        (chains r R (fun i => P i.succ) (X.filter (r a))).card ≤ h * (2^R * h^R * N^l) := by
      refine (sum_le_card_nsmul _ _ (2^R * h^R * N^l) fun a _ => ?_).trans ?_
      · refine ih _ (fun i => hP _) (fun i => hH _) _ l (lt_of_le_of_lt ?_ hX)
        have : ((X.filter (r a)).card : ℝ) ≤ X.card := by exact_mod_cast card_filter_le _ _
        gcongr
      · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (hH 0 X)
    have B : ∑ a ∈ (X ∩ P 0).filter (fun a => ¬ η * X.card < ((X.filter (r a)).card : ℝ)),
        (chains r R (fun i => P i.succ) (X.filter (r a))).card ≤ h * (2^R * h^R * N^l) := by
      rcases X.eq_empty_or_nonempty with rfl | hne
      · simp
      cases l with
      | zero =>
        have : (1:ℝ) ≤ X.card := by exact_mod_cast hne.card_pos
        rw [pow_zero, mul_one] at hX; linarith
      | succ l =>
        refine (sum_le_card_nsmul _ _ (2^R * h^R * N^l) fun a ha => ?_).trans ?_
        · refine ih _ (fun i => hP _) (fun i => hH _) _ l (lt_of_le_of_lt ?_ hX)
          have := not_lt.1 (mem_filter.1 ha).2
          calc ((X.filter (r a)).card : ℝ) * η^l ≤ (η * X.card) * η^l := by gcongr
            _ = _ := by ring
        · rw [smul_eq_mul]
          calc _ ≤ N * (2^R * h^R * N^l) := Nat.mul_le_mul_right _
                ((card_filter_le _ _).trans ((card_le_card inter_subset_right).trans (hP 0)))
            _ = 1 * (2^R * h^R * N^(l+1)) := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ hh
    calc _ ≤ h * (2^R * h^R * N^l) + h * (2^R * h^R * N^l) := Nat.add_le_add A B
      _ = _ := by ring

end FiniteMath.SymmCount
