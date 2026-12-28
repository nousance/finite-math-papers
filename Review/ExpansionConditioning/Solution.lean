module

public import Review.ExpansionProof.LinkConditioningReview
public import Review.ExpansionProof.Singularity

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification.Conditioning

open Filter Finset Topology
open scoped Classical

/-- Finite positivity, including shapes where the requested rank equals
the number of columns. -/
theorem positive (point : Bool) (m n k : ℕ) (hkm : k < m) (h : m-k ≤ n) :
    0 < probability (m := m) (n := n) (rankTest point k) := by
  rw [probability_eq]
  exact Links.rank_event_pos point hkm h

#print axioms positive

/-- Choose any set of row witnesses and independently any set of allowed
column witnesses. One uniform error applies to ordinary occurrence and
to occurrence as the unique witness at the exact deficiency. -/
theorem selected_distribution (k : ℕ) (hk : 0 < k) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ m, k < m → m ≤ n → ∀ point : Bool,
      ∀ (F : Finset (Space m)) (G : Finset (Space n)), F ⊆ family m k → G ⊆ colFamily m n k →
      let share := ((F.card : ℝ) + G.card) / ((family m k).card + ((colFamily m n k).card : ℝ))
      |conditional point k (selected k F G) - share| ≤ r^n ∧
      |conditional point k (fun A => 0 < count F G A) - share| ≤ r^n := by
  obtain ⟨r,hr,hr',h⟩ := Links.uniform_unique true (fun _ => square_gap) k hk
  refine ⟨r,hr,hr',?_⟩
  filter_upwards [h] with n hn m hkm hmn point F G hf hg
  rw [family_eq] at hf
  rw [colFamily_eq] at hg
  have hu := (hn m hkm hmn (Or.inl rfl) point).2
  dsimp only
  simp only [given_eq, selected_eq, count_eq, family_eq, colFamily_eq]
  exact ⟨hu F G hf hg, Links.selected_error point _ hkm hmn hu hf hg⟩

#print axioms selected_distribution

/-- The explicit matching estimate away from the single square endpoint
uses only the interior estimate. -/
theorem interior_pairs (k : ℕ) (hk : 0 < k) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ m, k < m → m ≤ n → (2 ≤ k ∨ m < n) → ∀ point : Bool,
      |conditional point k (missing (m := m) (n := n) k) - fraction m k| ≤ r^n := by
  simp only [missing_eq]
  simpa only [Bool.false_eq_true, false_or, fraction, Links.missFraction] using
    Links.unpaired_error false (by simp) k hk

#print axioms interior_pairs

/-- A finite coefficient, including rectangles with too few rows to
fit a matching. The error is exponential in the longer side. -/
theorem matching_error (k : ℕ) (hk : 0 < k) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ m, k < m → m ≤ n → ∀ point : Bool,
      |conditional point k (missing (m := m) (n := n) k) - fraction m k| ≤ r^n := by
  simp only [missing_eq]
  simpa only [true_or, forall_const, fraction, Links.missFraction] using
    Links.unpaired_error true (fun _ => square_gap) k hk

#print axioms matching_error

/-- At deficiency two the missing fraction reduces to one rational function. -/
theorem two_pairs :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ m, 2 < m → m ≤ n → ∀ point : Bool,
      |conditional point 2 (missing (m := m) (n := n) 2) - 4 / (3 * (m:ℝ) - 5)| ≤ r^n := by
  obtain ⟨r,hr,hr',h⟩ := interior_pairs 2 (by decide)
  refine ⟨r,hr,hr',?_⟩
  filter_upwards [h] with n hn m hm hmn point
  rw [← Links.miss_two hm]
  exact hn m hm hmn (Or.inl le_rfl) point

#print axioms two_pairs

/-- One threshold on the shorter side. Both dimensions can grow at arbitrary
relative rates and the rank flag can change at each size. -/
theorem missing_limit (k : ℕ) (hk : 0 < k) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → m ≤ n → ∀ point : Bool,
      |(m : ℝ) * conditional point k (missing (m := m) (n := n) k) -
        2 * (k : ℝ) * ((k : ℝ)-1) / 3| < ε := by
  simp only [missing_eq]
  simpa only [true_or, forall_const] using
    Links.unpaired_uniform true (fun _ => square_gap) k hk

#print axioms missing_limit

end FiniteMath.Boundary.Verification.Conditioning
end
