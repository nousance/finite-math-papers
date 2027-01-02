module

public import Review.ExpansionProof.LinkSplitWitness
public import Review.ExpansionProof.LinkSmall
public import Review.ExpansionProof.LinkWindowDefs
public import Review.ExpansionProof.Law

@[expose] public section

/-! # The two contributions at fair mass one quarter

There are four signed triples on each three-set. On a four-set there
are three perfect matchings, each with two independent sign choices.
The formulas hold for arbitrary normalized real entry weights.
-/

noncomputable section
namespace FiniteMath.Boundary.Links

open Finset Expansion Expansion.Partition
open scoped Classical

variable {r p b : ℝ}

theorem family_three (m n : ℕ) (hlaw : r+p+b = 1) :
    (∑ V ∈ family m 2 with (active V).card = 3, actual r p b V ^ n) =
      (m.choose 3 : ℝ) * ((r^3+p^3+b^3)^n + 3*(r^3+p*b*(p+b))^n) := by
  rw [family_mass_at m 2 3 hlaw (fun a => a^n), small_three]

theorem family_four (m n : ℕ) (hlaw : r+p+b = 1) :
    (∑ V ∈ family m 2 with (active V).card = 4, actual r p b V ^ n) =
      3 * (m.choose 4 : ℝ) * ((r^2+p^2+b^2)^n + (r^2+2*p*b)^n)^2 := by
  rw [family_mass_at m 2 4 hlaw (fun a => a^n), small_four,
    mul_left_comm (m.choose 4 : ℝ), mul_assoc (3:ℝ) (m.choose 4 : ℝ)]

theorem quarter_three (D : Bool) (m n : ℕ) (hlaw : r+p+b = 1) :
    (∑ i : Witness D (1/4) m 2 with (active (space i)).card = 3,
        w i * actual r p b (space i)^n) =
      (m.choose 3 : ℝ) * ((r^3+p^3+b^3)^n + 3*(r^3+p*b*(p+b))^n) := by
  rw [quarter_at D m 3 (fun V => actual r p b V ^ n), family_three m n hlaw]

theorem quarter_four (D : Bool) (m n : ℕ) (hlaw : r+p+b = 1) :
    (∑ i : Witness D (1/4) m 2 with (active (space i)).card = 4,
        w i * actual r p b (space i)^n) =
      3 * (m.choose 4 : ℝ) * ((r^2+p^2+b^2)^n + (r^2+2*p*b)^n)^2 := by
  rw [quarter_at D m 4 (fun V => actual r p b V ^ n), family_four m n hlaw]

theorem quarter_weighted (D : Bool) (m n : ℕ) (hlaw : r+p+b = 1) (q : ℕ → ℝ) :
    (∑ i : Witness D (1/4) m 2,
      w i * (q (active (space i)).card * actual r p b (space i)^n)) =
      q 3 * ((m.choose 3 : ℝ) * ((r^3+p^3+b^3)^n + 3*(r^3+p*b*(p+b))^n)) +
      q 4 * (3 * (m.choose 4 : ℝ) * ((r^2+p^2+b^2)^n + (r^2+2*p*b)^n)^2) := by
  rw [quarter_weighted_placement D m n hlaw, small_three, small_four, mul_left_comm (m.choose 4 : ℝ),
    mul_assoc (3:ℝ) (m.choose 4 : ℝ)]

theorem quarter_split_grid (D : Bool) (m n : ℕ) (hlaw : r+p+b = 1) :
    Z D (1/4) m 2 n r p b =
      (m.choose 3 : ℝ) * ((r^3+p^3+b^3)^n + 3*(r^3+p*b*(p+b))^n) +
      3 * (m.choose 4 : ℝ) * ((r^2+p^2+b^2)^n + (r^2+2*p*b)^n)^2 := by
  rw [quarter_supports, quarter_three D m n hlaw, quarter_four D m n hlaw]

theorem quarter_split (m n : ℕ) (hlaw : r+p+b = 1) :
    Z true (1/4) m 2 n r p b =
      (m.choose 3 : ℝ) * ((r^3+p^3+b^3)^n + 3*(r^3+p*b*(p+b))^n) +
      3 * (m.choose 4 : ℝ) * ((r^2+p^2+b^2)^n + (r^2+2*p*b)^n)^2 :=
  quarter_split_grid true m n hlaw

/-- The factor two places the same signed triples on either side of a square. -/
theorem triple_square (n : ℕ) (ρ δ : ℝ) :
    2 * (∑ V ∈ family n 2 with (active V).card = 3,
      actual ρ (pos ρ δ) (neg ρ δ) V ^ n) = tripleTerm n ρ δ := by
  rw [family_three n n (pos_neg_sum ρ δ), tripleTerm]
  exact (mul_assoc ..).symm

/-- The other square contribution comes from two disjoint signed pairs. -/
theorem pairs_square (n : ℕ) (ρ δ : ℝ) :
    2 * (∑ V ∈ family n 2 with (active V).card = 4,
      actual ρ (pos ρ δ) (neg ρ δ) V ^ n) = pairsTerm n ρ δ := by
  rw [family_four n n (pos_neg_sum ρ δ), pairsTerm]
  dsimp only
  ring

theorem quarter_square (n : ℕ) (ρ δ : ℝ) :
    2 * Z true (1/4) n 2 n ρ (pos ρ δ) (neg ρ δ) = tripleTerm n ρ δ + pairsTerm n ρ δ := by
  rw [quarter_supports,
    quarter_at true n 3 (fun V => actual ρ (pos ρ δ) (neg ρ δ) V ^ n),
    quarter_at true n 4 (fun V => actual ρ (pos ρ δ) (neg ρ δ) V ^ n),
    mul_add, triple_square, pairs_square]

end FiniteMath.Boundary.Links
end
