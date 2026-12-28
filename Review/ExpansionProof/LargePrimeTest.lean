module

public import Review.ExpansionProof.BorderDet
public import Review.ExpansionProof.CoarseRank

@[expose] public section

/-! # Testing a fresh word against deficient primes

The old square determines both the list of candidate primes and a normal for
each deficient prime. Failure to escape forces this single normal to vanish
on the fresh word, regardless of how many other normals exist.
-/

noncomputable section
namespace FiniteMath.Boundary.Large

open Finset
open scoped Classical

variable {j m l : ℕ} {r p b c z : ℝ}

theorem mat_abs_le_one (x : Sample m l) (i : Fin m) (k : Fin l) : |mat x i k| ≤ 1 :=
  (show ∀ a : Fin 3, |letter a| ≤ 1 by decide) (x k i)

/-- A deficient prime at which the next column fails to escape. -/
def missed (z : ℝ) (A : ZMatrix j j) (u : Fin j → ℤ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ z < (q : ℝ) ∧ deficient q A ∧ ¬ escapes q A u

private lemma single_prime_le {x : Sample j j} (hfull : full (mat x))
    (hgood : ¬ modularBad r p b c x) (hμ : ∀ y : Word j, 0 ≤ colMass r p b y)
    (hz : 0 < z) {q : ℕ} (hq : q.Prime) :
    (∑ y : Word j, if z < (q : ℝ) ∧ deficient q (mat x) ∧ ¬ escapes q (mat x) (vector y)
      then colMass r p b y else 0) ≤ max (16 / z) (Real.exp (-(c * j))) := by
  by_cases hdef : z < (q : ℝ) ∧ deficient q (mat x)
  · obtain ⟨hqz, v, hv, hk⟩ := hdef
    calc
      _ ≤ atom r p b q v := by
        apply sum_le_sum
        intro y _
        split
        · next hy =>
          have hdiv : (q : ℤ) ∣ ∑ i, v i * vector y i := by
            by_contra h
            exact hy.2.2 ⟨v, hv, hk, h⟩
          rw [ite_eq_left hdiv]
        · split
          · exact hμ y
          · exact le_rfl
      _ ≤ max (16 / (q : ℝ)) (Real.exp (-(c * j))) :=
        le_of_not_gt fun h => hgood ⟨hfull, q, hq.two_le, v, hv, hk, h⟩
      _ ≤ _ := max_le_max_right _ (div_le_div_of_nonneg_left (by norm_num) hz hqz.le)
  · have hempty (y : Word j) :
        ¬ (z < (q : ℝ) ∧ deficient q (mat x) ∧ ¬ escapes q (mat x) (vector y)) :=
      fun hy => hdef ⟨hy.1, hy.2.1⟩
    simp only [ite_eq_right (hempty _), sum_const_zero]
    exact le_max_of_le_right (Real.exp_pos _).le

/-- Condition only on the old square. The union has at most j² candidates,
all fixed before the new column or row is sampled. -/
theorem missed_mass_le {x : Sample j j} (hfull : full (mat x))
    (hgood : ¬ modularBad r p b c x) (hμ : ∀ y : Word j, 0 ≤ colMass r p b y)
    (hz : 0 < z) :
    (∑ y : Word j, if missed z (mat x) (vector y) then colMass r p b y else 0) ≤
      (j : ℝ) ^ 2 * max (16 / z) (Real.exp (-(c * j))) := by
  let S := (mat x).det.natAbs.primeFactors
  let test (q : ℕ) (y : Word j) :=
    if z < (q : ℝ) ∧ deficient q (mat x) ∧ ¬ escapes q (mat x) (vector y)
    then colMass r p b y else 0
  have hdet := (full_iff_det_ne_zero _).mp hfull
  have hn (y : Word j) (q : ℕ) (_ : q ∈ S) : 0 ≤ test q y := by
    unfold test
    split
    · exact hμ y
    · exact le_rfl
  have hcard : (S.card : ℝ) ≤ (j : ℝ) ^ 2 := by
    exact_mod_cast card_det_primes (mat_abs_le_one x)
  calc
    _ ≤ ∑ y, ∑ q ∈ S, test q y := by
      apply sum_le_sum
      intro y _
      split
      · next hy =>
        obtain ⟨q, hq, hqz, hd, he⟩ := hy
        have hmem : q ∈ S := Nat.mem_primeFactors.mpr
          ⟨hq, deficient_dvd_det hq hd, Int.natAbs_ne_zero.mpr hdet⟩
        refine le_trans ?_ (single_le_sum (hn y) hmem)
        exact le_of_eq (ite_eq_left (And.intro hqz (And.intro hd he))).symm
      · exact sum_nonneg (hn y)
    _ = ∑ q ∈ S, ∑ y, test q y := sum_comm
    _ ≤ S.card • max (16 / z) (Real.exp (-(c * j))) :=
      sum_le_card_nsmul S _ _ fun _ hq =>
        single_prime_le hfull hgood hμ hz (Nat.prime_of_mem_primeFactors hq)
    _ ≤ _ := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (le_max_of_le_right (Real.exp_pos _).le)

end FiniteMath.Boundary.Large
end
