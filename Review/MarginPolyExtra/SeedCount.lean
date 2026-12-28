module

public import Review.MarginPolyExtra.Bad

@[expose] public section

/-! # Simultaneous control of the starting arrays -/

noncomputable section
namespace MarginPoly.Start
open Finset MarginGood MarginLowRank MarginSingle
open scoped Classical

variable {n t L d : ℕ} {ξ p Q η : ℝ}

def Seed (η p : ℝ) (d t : ℕ) (w : Lift n) : Prop :=
  ∃ (I : Finset (Fin n)) (E : (Fin n → Bool) → Prop),
    (∀ x, (∑ i, (x i).toNat) = d → E x) ∧
    Separated I (11 / η * Real.log n) (array w t) ∧ Good p E ((n : ℝ) ^ 10)⁻¹ (array w t)

lemma seed_of_ready {w : Lift n} {l : Layout n} (leg : Legal ξ l)
    (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η) (hd : (d : ℝ) = p * n)
    (large : 16 ≤ ξ * n) (hQ : 11 / η ≤ Q) (h : Ready ξ p Q l w t) :
    Seed η p d t w := by
  refine ⟨J₂ l, window p (4 * ξ * n) (J₁ l), ?_, ?_, h.2⟩
  · intro x hx
    have tot : ∑ i, (if x i then (1 : ℝ) else 0) = p * n := by
      rw [← hd, ← hx, Nat.cast_sum]
      apply sum_congr rfl
      intro i _
      cases x i <;> simp
    have split := sum_add_sum_compl (J₁ l) fun i => if x i then (1 : ℝ) else 0
    have cc : (#(J₁ l)ᶜ : ℝ) = (n : ℝ) - #(J₁ l) := by
      rw [card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using card_le_univ (J₁ l))]
    have lo : 0 ≤ ∑ i ∈ (J₁ l)ᶜ, (if x i then (1 : ℝ) else 0) :=
      sum_nonneg fun i _ => by split_ifs <;> norm_num
    have hi : ∑ i ∈ (J₁ l)ᶜ, (if x i then (1 : ℝ) else 0) ≤ #(J₁ l)ᶜ := by
      calc _ ≤ ∑ _ ∈ (J₁ l)ᶜ, (1 : ℝ) := sum_le_sum fun i _ => by split_ifs <;> norm_num
        _ = _ := by simp
    have cn : (0 : ℝ) ≤ #(J₁ l)ᶜ := Nat.cast_nonneg _
    rw [cc] at hi cn
    obtain ⟨-, -, -, s₂, s₃, sum⟩ := leg
    rw [s₂, s₃] at sum
    have sum' : (#(J₁ l) : ℝ) + ⌊ξ * n⌋₊ + ⌊ξ * n⌋₊ + 2 = n := by exact_mod_cast sum
    have sz := Nat.floor_le (show 0 ≤ ξ * (n : ℝ) by linarith)
    have q₁ := mul_le_of_le_one_left cn (show p ≤ 1 by linarith)
    have q₂ := mul_nonneg (hη.le.trans p1) cn
    unfold window
    rw [abs_le]
    constructor <;> linarith
  · intro z hz u
    refine le_trans ?_ (h.1 z hz u)
    have log0 := Real.log_natCast_nonneg n
    have e : rho 1 n = 1 + Real.log n := by simp [rho]
    rw [e]
    exact mul_le_mul hQ (by linarith) log0 (by linarith [show 0 < 11 / η by positivity])

lemma digit_bad {l : Layout n} {W : ℕ} (hL : 12 ≤ L) (lt : L ≤ t) (tn : t ≤ n)
    (size : 4 ≤ #(J₂ l)) (room : 4 * W ≤ #(J₂ l)) (small : 4 * (Q * rho 1 n) * 4 ^ L ≤ W)
    (large : 8 * 16 * (n : ℝ) ≤ L * #(J₂ l)) :
    (#{u : Row n t | FailsAll (J₂ l) (4 * (Q * rho 1 n)) u} : ℝ) ≤
      Real.exp (-(15 * n)) * ((2 : ℝ) ^ t) ^ n := by
  have f := fails_count (t := fun _ : Fin 1 => t) (L := L) (b := W) (S := 4 * (Q * rho 1 n))
    (by omega) (fun _ => lt) (by linarith) ∅ (J₂ l) (by simp) (by omega) 0
  simp only [notMem_empty, false_implies, forall_true_iff, true_and, card_empty, Nat.sub_zero,
    pow_one, gr_one] at f
  have sub := digit_loss hL size room (by norm_num : (0 : ℝ) ≤ 16) large
  have a : (2 : ℝ) ^ t ≤ Real.exp n := (pow_two_exp t).trans (Real.exp_le_exp.2 (Nat.cast_le.2 tn))
  calc _ ≤ _ := f
    _ ≤ Real.exp n * ((2 : ℝ) ^ t) ^ n * Real.exp (-(16 * n)) := by gcongr
    _ = _ := by rw [mul_right_comm, ← Real.exp_add, show (n : ℝ) + -(16 * n) = -(15 * n) by ring]

lemma split_bad {l : Layout n} (hn : 1 ≤ n)
    (digits : (#{u : Row n t | FailsAll (J₂ l) (4 * (Q * rho 1 n)) u} : ℝ) ≤
      Real.exp (-(15 * n)) * ((2 : ℝ) ^ t) ^ n)
    (arrays : (#{u : Row n t | (∀ i, i ∉ J₁ l → i ∉ J₂ l → i ∉ J₃ l →
      u i = pt (fun _ => t) (pat l.1) i) ∧ Separated (J₂ l) (Q * rho 1 n) u ∧
        ¬ Good p (window p (4 * ξ * n) (J₁ l)) ((n : ℝ) ^ 10)⁻¹ u} : ℝ) ≤
          Real.exp (-(15 * n * rho 1 n)) * gr (fun _ : Fin 1 => t) ^ (n - (1 + 1))) :
    (#(bad ξ p Q l t) : ℝ) ≤ Real.exp (-(12 * n)) * ((2 : ℝ) ^ t) ^ n := by
  have count := add_le_add digits arrays
  rw [← Nat.cast_add, gr_one] at count
  refine le_trans ((Nat.cast_le.2 ((card_le_card ?_).trans (card_union_le _ _))).trans count) ?_
  swap
  · have a : 1 ≤ rho 1 n := by
      simp only [rho, Nat.cast_one]; linarith [Real.log_natCast_nonneg n]
    have b : Real.exp (-(15 * n * rho 1 n)) ≤ Real.exp (-(15 * n)) :=
      Real.exp_le_exp.2 (neg_le_neg (le_mul_of_one_le_right (by positivity) a))
    have c : ((2 : ℝ) ^ t) ^ (n - (1 + 1)) ≤ ((2 : ℝ) ^ t) ^ n :=
      pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have two : (2 : ℝ) ≤ Real.exp (3 * n) := by linarith [Real.add_one_le_exp (3 * n)]
    calc _ ≤ 2 * (Real.exp (-(15 * n)) * ((2 : ℝ) ^ t) ^ n) := by
            rw [two_mul]; gcongr
      _ ≤ Real.exp (3 * n) * (Real.exp (-(15 * n)) * ((2 : ℝ) ^ t) ^ n) := by gcongr
      _ = _ := by rw [← mul_assoc, ← Real.exp_add, show (3 : ℝ) * n + -(15 * n) = -(12 * n) by ring]
  · intro u hu
    obtain ⟨-, fix, rej | ok⟩ := mem_filter.1 hu
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, rej⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _,
        fun i h₁ h₂ h₃ => fix i (by simp [free, h₁, h₂, h₃]), ok⟩)

end MarginPoly.Start
