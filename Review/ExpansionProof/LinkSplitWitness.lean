module

public import Review.ExpansionProof.LinkSplitPlace
public import Review.ExpansionProof.LinkMass

@[expose] public section

/-! # Restricting the quarter-mass witness sum by support -/

noncomputable section
namespace FiniteMath.Boundary.Links

open Finset Core Expansion Expansion.Partition
open scoped Classical

variable {r p b : ℝ}

theorem quarter_at (D : Bool) (m s : ℕ) (f : Space m → ℝ) :
    (∑ i : Witness D (1/4) m 2 with (active (space i)).card = s, w i * f (space i)) =
      ∑ V ∈ family m 2 with (active V).card = s, f V := by
  rw [show (1/4:ℝ) = (1/2)^2 by norm_num]
  simpa only [sum_filter, mul_ite, mul_zero] using
    Z_family_sum D m 2 (fun V => if (active V).card = s then f V else 0)

/-- Each witness occurs in exactly one of the two sums, even before
normalizing the entry law. -/
theorem quarter_supports (D : Bool) (m n : ℕ) (r p b : ℝ) :
    Z D (1/4) m 2 n r p b =
      (∑ i : Witness D (1/4) m 2 with (active (space i)).card = 3,
        w i * actual r p b (space i)^n) +
      (∑ i : Witness D (1/4) m 2 with (active (space i)).card = 4,
        w i * actual r p b (space i)^n) := by
  rw [quarter_at D m 3 (fun V => actual r p b V ^ n),
    quarter_at D m 4 (fun V => actual r p b V ^ n), show (1/4:ℝ) = (1/2)^2 by norm_num,
    Z_family, family_two_split]

theorem quarter_placement (D : Bool) (m n : ℕ) (hlaw : r+p+b = 1) :
    Z D (1/4) m 2 n r p b =
      (m.choose 3 : ℝ) * (∑ U ∈ fullFamily 3 2, actual r p b U ^ n) +
      (m.choose 4 : ℝ) * (∑ U ∈ fullFamily 4 2, actual r p b U ^ n) := by
  rw [show (1/4:ℝ) = (1/2)^2 by norm_num, Z_family]
  exact family_two_placement m hlaw (fun a => a^n)

/-- Arbitrary support weights allow the two contributions to be read
off independently. -/
theorem quarter_weighted_placement (D : Bool) (m n : ℕ) (hlaw : r+p+b = 1) (q : ℕ → ℝ) :
    (∑ i : Witness D (1/4) m 2,
      w i * (q (active (space i)).card * actual r p b (space i)^n)) =
      q 3 * ((m.choose 3 : ℝ) * ∑ U ∈ fullFamily 3 2, actual r p b U ^ n) +
      q 4 * ((m.choose 4 : ℝ) * ∑ U ∈ fullFamily 4 2, actual r p b U ^ n) := by
  rw [show (1/4:ℝ) = (1/2)^2 by norm_num,
    Z_family_sum D m 2 (fun V => q (active V).card * actual r p b V ^ n), family_two_split]
  have h (s : ℕ) :
      (∑ V ∈ family m 2 with (active V).card = s, q (active V).card * actual r p b V ^ n) =
      q s * ((m.choose s : ℝ) * ∑ U ∈ fullFamily s 2, actual r p b U ^ n) := by
    rw [← family_mass_at m 2 s hlaw (fun a => a^n), mul_sum]
    exact sum_congr rfl fun V hv => by rw [(mem_filter.mp hv).2]
  exact congrArg₂ (· + ·) (h 3) (h 4)

end FiniteMath.Boundary.Links
end
