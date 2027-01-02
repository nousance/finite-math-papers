module

public import Review.ExpansionLinkProof.MatchingPolynomial

@[expose] public section

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkMatching

open Finset Module
open scoped Classical

/-- The number `(m)_(2k) / k!` of signed matchings. -/
theorem matching_count (m k : ℕ) :
    {V : Space m | Matching k V}.ncard * k.factorial = m.descFactorial (2*k) :=
  matching_ncard m k

#print axioms matching_count

/-- At most `2k` labels are active. The value `2k` means a matching, and for `k ≥ 2` the value
`2k-1` means one triple and `k-2` pairs. -/
theorem shapes (m k : ℕ) (V : Space m) (hV : Maximal k V) :
    support V ≤ 2*k ∧ (support V = 2*k ↔ Matching k V) ∧
      (2 ≤ k → (support V = 2*k-1 ↔ TripleAndPairs k V)) :=
  ⟨support_le hV, matching_iff hV, fun hk => triple_iff hk hV⟩

#print axioms shapes

/-- The signed count of one triple and `k-2` pairs, in both forms of the paper, and when it is
positive. -/
theorem triple_count (m k : ℕ) (hk : 2 ≤ k) :
    {V : Space m | TripleAndPairs k V}.ncard * (k-2).factorial =
      4 * m.choose 3 * (m-3).descFactorial (2*k-4) ∧
    {V : Space m | TripleAndPairs k V}.ncard * (3 * (k-2).factorial) =
      2 * m.descFactorial (2*k-1) ∧
    (0 < {V : Space m | TripleAndPairs k V}.ncard ↔ 2*k-1 ≤ m) :=
  ⟨triple_product m hk, triple_ncard m hk, triple_pos m hk⟩

#print axioms triple_count

/-- All further shapes together have only `O_k(m^(2k-2))` members. -/
theorem further_shapes (k : ℕ) :
    ∃ C : ℕ, ∀ m, 1 ≤ m →
      {V : Space m | Maximal k V ∧ ¬ Matching k V ∧ ¬ TripleAndPairs k V}.ncard ≤ C * m^(2*k-2) :=
  ⟨_, fun _ hm => further k hm⟩

#print axioms further_shapes

/-- At codimension two each maximal space is a signed triple or a signed matching and never both.
The exact fraction of triples on the list is `4/(3m-5)`. -/
theorem deficiency_two (m : ℕ) :
    {V : Space m | TripleAndPairs 2 V}.ncard = 4 * m.choose 3 ∧
    {V : Space m | Matching 2 V}.ncard = 12 * m.choose 4 ∧
    (∀ V : Space m, Maximal 2 V → (TripleAndPairs 2 V ↔ ¬ Matching 2 V)) ∧
    (3 ≤ m → ({V : Space m | TripleAndPairs 2 V}.ncard : ℝ) / {V : Space m | Maximal 2 V}.ncard =
      4 / (3*m - 5)) :=
  ⟨two_triples m, two_matchings m, fun _ => two_split, two_share⟩

#print axioms deficiency_two

/-- The rows of the table of counts per side. -/
theorem side_table :
    [3, 4, 5, 10, 20].map (fun m => ({V : Space m | TripleAndPairs 2 V}.ncard,
      {V : Space m | Matching 2 V}.ncard)) =
      [(4, 0), (16, 12), (40, 60), (480, 2520), (4560, 58140)] := by
  simp only [two_triples, two_matchings]
  decide

#print axioms side_table

/-- The number `2^k S(m,m-k)` is a polynomial in `m`. Its second coefficient is the count with one
triple less the contribution `k(2k-1)/k!` from expanding `(m)_(2k)/k!`. -/
theorem second_coefficient (k : ℕ) (hk : 2 ≤ k) :
    ∃ p : Polynomial ℚ, (∀ m : ℕ, k ≤ m → p.eval (m:ℚ) = 2^k * Nat.stirlingSecond m (m-k)) ∧
      p.natDegree = 2*k ∧ p.coeff (2*k) = 1 / k.factorial ∧
      p.coeff (2*k-1) = 2 / (3 * (k-2).factorial) - k * (2*k-1) / k.factorial :=
  ⟨total k, total_eval k, total_degree k, total_top k, total_next hk⟩

#print axioms second_coefficient

end FiniteMath.Verification.ExpansionLinkMatching
end
