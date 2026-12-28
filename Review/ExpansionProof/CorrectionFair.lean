module

public import Review.ExpansionProof.CorrectionProbability
public import Review.ExpansionProof.Partition
public import Review.ExpansionProof.LiftFormulaDefs

@[expose] public section

/-! # The fair coefficient at every fixed defect

At zero mass and zero bias, each nonbinary extension cancels its copy
system exactly. The signed copy and incidence counts are the two weighted
partition numbers A and I. Only the sign-spanned family remains to be
counted by the six core types.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Correction

open Finset Filter Core
open scoped Classical

variable {m n d j : ℕ}

theorem power_fair (n : ℕ) (V : Space m) : power n 0 0 V = fair V ^ n := by
  rw [power, show pos 0 0 = 1/2 by norm_num [pos],
    show neg 0 0 = 1/2 by norm_num [neg]]
  exact congrArg (· ^ n) (Core.column_fair V)

theorem sum_spanned_fair (m d n : ℕ) :
    (∑ V ∈ spanned m d, power n 0 0 V) = (spanned m d).card * cutoff d ^ n := by
  rw [sum_eq_card_nsmul (b := cutoff d ^ n) (fun V hV => by
    rw [power_fair, (mem_spanned.mp hV).2.2]), nsmul_eq_mul]

theorem sum_extra_fair (m d n : ℕ) :
    (∑ W ∈ copies m d, ∑ V ∈ extra W, (power n 0 0 V - power n 0 0 W)) = 0 := by
  apply sum_eq_zero
  intro W hW
  apply sum_eq_zero
  intro V hV
  rw [power_fair, power_fair, extra_fair hW hV, fair_copies hW, sub_self]

theorem sum_copies_fair (m d n : ℕ) :
    (∑ W ∈ copies m d, power n 0 0 W) = Partition.A (d+1) m * cutoff d ^ n := by
  rw [sum_eq_card_nsmul (b := cutoff d ^ n) (fun W hW => by
    rw [power_fair, fair_copies hW]), nsmul_eq_mul, Partition.card_copies]

theorem sum_incidence_fair (m d n : ℕ) (e : ℝ) :
    (∑ W ∈ copies m d, (e - r W) * power n 0 0 W) =
      ((Partition.A (d+1) m : ℝ) * e - Partition.I d m) * cutoff d ^ n := by
  rw [← Partition.card_copies, ← Partition.sum_r, Nat.cast_sum, ← nsmul_eq_mul,
    ← sum_const, ← sum_sub_distrib, sum_mul]
  exact sum_congr rfl fun W hW => by rw [power_fair, fair_copies hW]

theorem sum_opposite_fair (h : m + j = n) (d : ℕ) :
    (if j = 1 then ∑ W ∈ copies n d, power m 0 0 W else 0) =
      cutoff d ^ n *
        (if j = 1 then (2:ℝ)^(d+1) * Partition.A (d+1) (m+1) else 0) := by
  by_cases hj : j = 1
  · subst j
    subst n
    have he : cutoff d * (2:ℝ)^(d+1) = 1 := by
      rw [cutoff, ← mul_pow]
      norm_num
    rw [ite_eq_left rfl, ite_eq_left rfl, sum_copies_fair, pow_succ, mul_assoc, ← mul_assoc (cutoff d),
      he, one_mul, mul_comm]
  · simp [hj]

/-- The fair coefficient with B, the sign-spanned count, left explicit. -/
def coeff (B d j m : ℕ) (e : ℝ) : ℝ :=
  c j * ((B : ℝ) - Partition.I d m + e * Partition.A (d+1) m) +
    if j = 1 then (2:ℝ)^(d+1) * Partition.A (d+1) (m+1) else 0

/-- The polynomial in §17 with the six rows of Proposition 12 substituted. -/
def polynomial (d j m : ℕ) (e : ℝ) : ℝ :=
  coeff (Lift.sixRows m d) d j m e

theorem correction_fair (h : m + j = n) (d : ℕ) (e : ℝ) :
    correction d j m n 0 0 e = cutoff d ^ n * coeff (spanned m d).card d j m e := by
  rw [correction, sum_spanned_fair, sum_opposite_fair h, sum_incidence_fair, sum_extra_fair, coeff]
  ring

/-- The count reduction is independent of the probabilistic estimates. -/
theorem correction_polynomial (h : m + j = n)
    (hc : (spanned m d).card = Lift.sixRows m d) (e : ℝ) :
    correction d j m n 0 0 e = cutoff d ^ n * polynomial d j m e := by
  rw [correction_fair h, hc, polynomial]

/-- Fair formula in terms of actual sign-spanned spaces, without classification. -/
theorem fair_counts (hexp : FiniteExpansion) (hd : 0 < d) (hj : 2 ≤ d+j) :
    ∃ θ : ℝ, 0 < θ ∧ θ < cutoff d ∧ ∀ᶠ n : ℕ in atTop,
      |tailR d j n 0 0 - cutoff d ^ n * coeff (spanned (n-j) d).card d j (n-j) 1| ≤ θ ^ n ∧
      |pointR d j n 0 0 - cutoff d ^ n * coeff (spanned (n-j) d).card d j (n-j) 0| ≤ θ ^ n := by
  obtain ⟨θ, ρ₀, hθ, hθ', hρ, he⟩ := corollary_thirteen hexp hd hj 0
  refine ⟨θ, hθ, hθ', ?_⟩
  filter_upwards [he, eventually_ge_atTop j] with n hn hjn
  have h := hn 0 0 le_rfl hρ.le (by simp)
  rw [estimate, correction_fair (Nat.sub_add_cancel hjn), correction_fair (Nat.sub_add_cancel hjn)] at h
  exact h

def FairPolynomial (d j : ℕ) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ θ < cutoff d ∧ ∀ᶠ n : ℕ in atTop,
    |tailR d j n 0 0 - cutoff d ^ n * polynomial d j (n-j) 1| ≤ θ ^ n ∧
    |pointR d j n 0 0 - cutoff d ^ n * polynomial d j (n-j) 0| ≤ θ ^ n

theorem fair_of_counts (hexp : FiniteExpansion) (hd : 0 < d) (hj : 2 ≤ d+j)
    (hc : ∀ m, d ≤ m → (spanned m d).card = Lift.sixRows m d) : FairPolynomial d j := by
  obtain ⟨θ, hθ, hθ', he⟩ := fair_counts hexp hd hj
  refine ⟨θ, hθ, hθ', ?_⟩
  filter_upwards [he, eventually_ge_atTop (d+j)] with n hn hdn
  rw [hc (n-j) (by omega)] at hn
  exact hn

end FiniteMath.Boundary.Expansion.Correction
end
