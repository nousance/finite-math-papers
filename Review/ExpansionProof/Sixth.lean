module

public import Review.ExpansionProof.Class
public import Review.ExpansionProof.SevenLabel
public import Review.ExpansionProof.SixthAsymptotic
public import Review.ExpansionProof.Triples

@[expose] public section

/-! # The corank-two part of Theorem 1

The finite identities hold for every size. The probability statement and
the common asymptotic equivalent use the finite expansion of Theorem 2.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth

open Filter Asymptotics

theorem counts : Counts :=
  ⟨plane_sum, class_sum, six_count, seven_count, triple_sum⟩

theorem sides_tail (n : ℕ) :
    sides false (1/8) n n 2 2 0 0 = sixTerms n 1 :=
  counts.sides_tail n

theorem sides_point (n : ℕ) :
    sides false (1/8) n n 2 2 0 0 - sides false (1/8) n n 3 3 0 0 = sixTerms n 0 :=
  counts.sides_point n

theorem corank_two (hexp : FiniteExpansion) : CorankTwo :=
  counts.corank_two hexp

theorem after_five (hexp : FiniteExpansion) :
    ((fun n => tail n - fiveTerms n) ~[atTop] leading) ∧
    ((fun n => point n - fiveTerms n) ~[atTop] leading) :=
  (corank_two hexp).after_five

end FiniteMath.Boundary.Expansion.Sixth
end
