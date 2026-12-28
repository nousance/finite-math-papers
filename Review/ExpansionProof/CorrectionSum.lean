module

public import Review.ExpansionProof.CorrectionWeight
public import Review.ExpansionProof.DirectionNormalize

@[expose] public section

/-! # The full correction in a rectangle

Incidence produces the formula for any test function on the allowed
spaces. We then use the actual probabilities in both orientations. In
particular the bias is applied before any change of signs.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Correction

open Module Finset Core
open scoped Classical

variable {m n d j k : ℕ}

theorem extra_copy (C : SignedCopy m k) : extra C.space = C.extra := by
  ext V
  rw [mem_extra, C.dim, C.extra_iff]

/-- The next tail is multiplied by 1 - e. For the tail set e to one,
and for the point set e to zero. -/
theorem sum_combination (m d : ℕ) (e : ℝ) (f : Space m → ℝ) :
    (∑ i : ListAt m d d, w i * f (space i)) -
      (1-e) * ∑ i : ListAt m d (d+1), w i * f (space i) =
      (∑ V ∈ strict m d, f V) + (∑ V ∈ spanned m d, f V) +
      (∑ W ∈ copies m d, (e - r W) * f W) +
      ∑ W ∈ copies m d, ∑ V ∈ extra W, (f V - f W) := by
  have he : (∑ W ∈ copies m d, (1 - r W - (extra W).card : ℝ) * f W) =
      (∑ W ∈ copies m d, (e - r W) * f W) -
      (∑ W ∈ copies m d, ∑ _ ∈ extra W, f W) +
      (1-e) * ∑ W ∈ copies m d, f W := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro W _
    rw [sum_const, nsmul_eq_mul]
    ring
  rw [sum_tail, sum_next, principal_sum, he]
  simp only [sum_sub_distrib]
  ring

/-- Probability raised to the number of columns, on the actual law. -/
def power (n : ℕ) (ρ δ : ℝ) (V : Space m) : ℝ :=
  (actual ρ (pos ρ δ) (neg ρ δ) V) ^ n

theorem Z_main (m d n : ℕ) (ρ δ e : ℝ) :
    Z true (cutoff d) m d n ρ (pos ρ δ) (neg ρ δ) -
      (1-e) * Z true (cutoff d) m (d+1) n ρ (pos ρ δ) (neg ρ δ) =
      (∑ V ∈ strict m d, power n ρ δ V) + (∑ V ∈ spanned m d, power n ρ δ V) +
      (∑ W ∈ copies m d, (e - r W) * power n ρ δ W) +
      ∑ W ∈ copies m d, ∑ V ∈ extra W, (power n ρ δ V - power n ρ δ W) :=
  sum_combination m d e (power n ρ δ)

theorem Z_next (m d n : ℕ) (ρ δ : ℝ) :
    Z true (cutoff d) m (d+1) n ρ (pos ρ δ) (neg ρ δ) =
      ∑ W ∈ copies m d, power n ρ δ W :=
  sum_next m d (power n ρ δ)

/-- Multiplicity of the principal side. -/
def c (j : ℕ) : ℝ := if j = 0 then 2 else 1

def strictTerms (d j m n : ℕ) (ρ δ : ℝ) : ℝ :=
  c j * ∑ V ∈ strict m d, power n ρ δ V

/-- The four sums in Corollary 13. The opposite copies use m columns. -/
def correction (d j m n : ℕ) (ρ δ e : ℝ) : ℝ :=
  c j * (∑ V ∈ spanned m d, power n ρ δ V) +
  (if j = 1 then ∑ W ∈ copies n d, power m ρ δ W else 0) +
  c j * (∑ W ∈ copies m d, (e - r W) * power n ρ δ W) +
  c j * (∑ W ∈ copies m d, ∑ V ∈ extra W, (power n ρ δ V - power n ρ δ W))

theorem sides_eq (h : m + j = n) (d : ℕ) (ρ δ e : ℝ) :
    sides true (cutoff d) m n d (d+j) ρ δ -
      (1-e) * sides true (cutoff d) m n (d+1) (d+j+1) ρ δ =
      strictTerms d j m n ρ δ + correction d j m n ρ δ e := by
  rw [sides, sides, mul_add, add_sub_add_comm, Z_main, strictTerms, correction]
  match j with
  | 0 =>
    rw [Nat.add_zero] at h
    subst n
    rw [Nat.add_zero, Z_main]
    norm_num [c]
    ring
  | 1 =>
    rw [Z_next, Z_zero (by omega : d + 1 < d + 1 + 1)]
    norm_num [c]
    ring
  | j + 2 =>
    rw [Z_zero (by omega : d + 1 < d + (j+2)), Z_zero (by omega : d + 1 < d + (j+2) + 1)]
    simp [c, add_assoc]

theorem sides_tail (h : m + j = n) (d : ℕ) (ρ δ : ℝ) :
    sides true (cutoff d) m n d (d+j) ρ δ =
      strictTerms d j m n ρ δ + correction d j m n ρ δ 1 := by
  simpa only [sub_self, zero_mul, sub_zero] using sides_eq h d ρ δ 1

theorem sides_point (h : m + j = n) (d : ℕ) (ρ δ : ℝ) :
    sides true (cutoff d) m n d (d+j) ρ δ -
      sides true (cutoff d) m n (d+1) (d+j+1) ρ δ =
      strictTerms d j m n ρ δ + correction d j m n ρ δ 0 := by
  simpa only [sub_zero, one_mul] using sides_eq h d ρ δ 0

end FiniteMath.Boundary.Expansion.Correction
end
