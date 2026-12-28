module

public import Review.MarginPolyProof.Rate
public import Review.MarginDigraphProof.Digraph
public import Review.MatchingProof.Bounds

@[expose] public section

/-! # Polynomial errors in the digraph corollary

The transfer to a prescribed diagonal is unconditional. It uses the proved
bounds on perfect matchings. Both probabilities are proved positive before
taking logarithms. -/

noncomputable section
namespace MarginPoly
open MarginDigraph MarginLoops MarginLoops.Answer
open scoped Classical

lemma matching_bounds : MatchingBounds := by
  intro n d hd G h
  convert Matching.bounds n d hd G ?_ ?_
  · convert h.1
  · convert h.2

lemma singular_eq (n d : ℕ) : pr n d Singular =
    MarginLowRank.Answer.pr n n d d (fun X => 1 ≤ MarginLowRank.Answer.deficiency X) := by
  unfold pr MarginLowRank.Answer.pr
  congr 1
  refine (num_eq (Q := fun X => Regular d d X ∧ Singular X) fun X => Iff.rfl).trans (num_eq fun X => ?_).symm
  rw [singular_iff]; rfl

/-- Absolute logarithmic error and positivity. -/
def LogRate (C : ℝ) (n : ℕ) (p P : ℝ) : Prop :=
  0 < P ∧ |Real.log P + n * Real.binEntropy p| ≤ C * Real.log n

lemma log_bound {c C A p P b n : ℝ} (hc : 0 < c) (hC : 0 < C) (hn : 0 < n)
    (hb : 0 < b) (log1 : 1 ≤ Real.log n)
    (blo : n * Real.binEntropy p - 2 * Real.log n ≤ Real.log b)
    (bhi : Real.log b ≤ n * Real.binEntropy p)
    (lo : n ^ (-A) * (c * n ^ 2 / b) ≤ P) (up : P ≤ n ^ A * (C * n ^ 16 / b)) :
    0 < P ∧ |Real.log P + n * Real.binEntropy p| ≤
      (A + 18 + |Real.log c| + |Real.log C|) * Real.log n := by
  have hp : 0 < P := lt_of_lt_of_le (by positivity) lo
  have L := Real.log_le_log (by positivity) lo
  have U := Real.log_le_log hp up
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hn,
    Real.log_div (by positivity) hb.ne', Real.log_mul hc.ne' (by positivity), Real.log_pow] at L
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hn,
    Real.log_div (by positivity) hb.ne', Real.log_mul hC.ne' (by positivity), Real.log_pow] at U
  push_cast at L U
  have x := (neg_le_abs (Real.log c)).trans (le_mul_of_one_le_right (abs_nonneg _) log1)
  have y := (le_abs_self (Real.log C)).trans (le_mul_of_one_le_right (abs_nonneg _) log1)
  have z := mul_nonneg (abs_nonneg (Real.log c)) (show 0 ≤ Real.log n by linarith)
  have z' := mul_nonneg (abs_nonneg (Real.log C)) (show 0 ≤ Real.log n by linarith)
  exact ⟨hp, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- Any polynomial bounds with the displayed exponents transfer to either constant
diagonal, with a further logarithmic error. This step has no analytic hypotheses. -/
theorem transfer {η c C : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hc : 0 < c) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, ∀ n d : ℕ, N ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      (d : ℝ) = p * n →
      c * (n : ℝ) ^ 2 / n.choose d ≤ pr n d Singular →
      pr n d Singular ≤ C * (n : ℝ) ^ 16 / n.choose d →
      LogRate D n p (pr n d Singular) ∧
        ∀ b, LogRate D n p (cond n d Singular (Diagonal b)) := by
  obtain ⟨A, hA, loops⟩ := loopless matching_bounds hη hη1
  obtain ⟨N, H⟩ := binomial_log hη
  refine ⟨A + 18 + |Real.log c| + |Real.log C|, by positivity, max N 1, ?_⟩
  intro n d hn p p1 p2 hd lo up
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have n0 : (0 : ℝ) < n := by linarith
  have dn := degree_le (by linarith : p ≤ 1) hd
  have b0 : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos dn
  obtain ⟨log1, blo, bhi⟩ := H n d (by omega) p p1 p2 hd
  have hp : 0 ≤ pr n d Singular := le_trans (by positivity) lo
  have aux : ∀ P, (n : ℝ) ^ (-A) * pr n d Singular ≤ P → P ≤ (n : ℝ) ^ A * pr n d Singular →
      LogRate (A + 18 + |Real.log c| + |Real.log C|) n p P := fun P h1 h2 =>
    log_bound hc hC n0 b0 log1 blo bhi
      ((mul_le_mul_of_nonneg_left lo (by positivity)).trans h1)
      (h2.trans (mul_le_mul_of_nonneg_left up (by positivity)))
  constructor
  · exact aux _ (mul_le_of_le_one_left hp (Real.rpow_le_one_of_one_le_of_nonpos n1 (by linarith)))
      (le_mul_of_one_le_left hp (Real.one_le_rpow n1 hA.le))
  · intro b
    obtain ⟨l, u⟩ := loops n d (by omega) p p1 p2 hd Singular singular_perm b
    exact aux _ l u

theorem digraphs (cgm : MarginPairs.DenseEnumeration) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1 / 2) (mom : DyadicMoments η) :
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, ∀ n d : ℕ, N ≤ n → η * n ≤ d → (d : ℝ) ≤ (1 - η) * n →
      LogRate D n (d / n) (pr n d Singular) ∧
        ∀ b, LogRate D n (d / n) (cond n d Singular (Diagonal b)) := by
  obtain ⟨c, C, hc, hC, N₁, H⟩ := poly_rate cgm hη hη1 mom
  obtain ⟨D, hD, N₂, Tr⟩ := transfer hη hη1 hc hC
  refine ⟨D, hD, max N₁ (max N₂ 1), fun n d hn a b => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd : (d : ℝ) = d / n * n := by field_simp
  have p1 := (le_div_iff₀ n0).2 a
  have p2 := (div_le_iff₀ n0).2 b
  obtain ⟨lo, mid, up⟩ := H n d (by omega) _ p1 p2 hd
  apply Tr n d (by omega) _ p1 p2 hd
  · rw [singular_eq]; exact lo.trans mid
  · rw [singular_eq]; exact up

end MarginPoly

#print axioms MarginPoly.transfer
#print axioms MarginPoly.digraphs
