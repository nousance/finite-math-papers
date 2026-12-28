module

public import Review.ExpansionProof.PairFormulaRates

@[expose] public section

/-!
# Signed-pair formulas for the real rank probabilities

Both orientations of a pair are counted for the square. The one-sided
version for cube sections counts only column pairs, and requires full
row rank. In each formula the error has a uniform base below one half.
-/

noncomputable section
namespace FiniteMath.Boundary

open Filter

/-- The singular and exact-corank-one probabilities have the same leading
term for the ternary law in the window of the square gap. -/
theorem pairFormula_square (gap : SquareGap) (T : ℝ) (hT : 0 ≤ T) :
    ∃ ρ₀ c : ℝ, 0 < ρ₀ ∧ 0 < c ∧ c < 1/2 ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (n : ℝ) * δ^2 ≤ T →
      |prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample n n =>
        ((mat x).map (Int.castRingHom ℝ)).rank < n) -
        2 * (Nat.choose n 2 : ℝ) * (pairPlus ρ δ ^ n + pairMinus ρ δ ^ n)| ≤ c^n ∧
      |prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample n n =>
        ((mat x).map (Int.castRingHom ℝ)).rank = n-1) -
        2 * (Nat.choose n 2 : ℝ) * (pairPlus ρ δ ^ n + pairMinus ρ δ ^ n)| ≤ c^n := by
  obtain ⟨w, c, hw, hc, hc', h⟩ := Pairs.uniform_square gap T hT
  refine ⟨w, c, hw, hc, hc', h.mono ?_⟩
  intro n hn ρ δ hρ hρ' hd
  obtain ⟨h₁, h₂, _⟩ := hn ρ δ hρ hρ' hd
  simpa only [Pairs.main, mul_assoc] using And.intro h₁ h₂

/-- The disjoint lower bound already forces exact corank one. The residual
upper bound is useful when appending a row to a rank-deficient rectangle. -/
theorem pairFormula_two (gap : SquareGap) (T : ℝ) (hT : 0 ≤ T) :
    ∃ ρ₀ c : ℝ, 0 < ρ₀ ∧ 0 < c ∧ c < 1/2 ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (n : ℝ) * δ^2 ≤ T →
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample n n =>
        ((mat x).map (Int.castRingHom ℝ)).rank ≤ n-2) ≤ c^n := by
  obtain ⟨w, c, hw, hc, hc', h⟩ := Pairs.uniform_square gap T hT
  exact ⟨w, c, hw, hc, hc', h.mono fun _ hn ρ δ hρ hρ' hd =>
    (hn ρ δ hρ hρ' hd).2.2⟩

/-- The first two assertions of Theorem 1 for independent fair signs. -/
theorem pairFormula_fair (gap : SquareGap) :
    ∃ c : ℝ, 0 < c ∧ c < 1/2 ∧ ∀ᶠ n : ℕ in atTop,
      |prob 0 (1/2) (1/2) (fun x : Sample n n =>
        ((mat x).map (Int.castRingHom ℝ)).rank < n) -
        4 * (Nat.choose n 2 : ℝ) * (1/2)^n| ≤ c^n ∧
      |prob 0 (1/2) (1/2) (fun x : Sample n n =>
        ((mat x).map (Int.castRingHom ℝ)).rank = n-1) -
        4 * (Nat.choose n 2 : ℝ) * (1/2)^n| ≤ c^n := by
  obtain ⟨w, c, hw, hc, hc', h⟩ := pairFormula_square gap 0 le_rfl
  refine ⟨c, hc, hc', h.mono ?_⟩
  intro n hn
  have hplus : pairPlus 0 0 = 1/2 := by norm_num [pairPlus_eq]
  have hminus : pairMinus 0 0 = 1/2 := by norm_num [pairMinus_eq]
  have hmain : 2 * (Nat.choose n 2 : ℝ) * (pairPlus 0 0 ^ n + pairMinus 0 0 ^ n) =
      4 * (Nat.choose n 2 : ℝ) * (1/2)^n := by rw [hplus, hminus]; ring
  simpa only [hmain, pos, neg, sub_zero, one_mul, add_zero] using
    hn 0 0 le_rfl hw.le (by simp)

/-- With one extra column, retain the full-rank part of the column-pair
event. Both exceptional sets needed in the cube-section argument have a
uniform exponential bound, even before intersecting them. -/
theorem pairFormula_rect (gap : SquareGap) (T : ℝ) (hT : 0 ≤ T) :
    ∃ ρ₀ c : ℝ, 0 < ρ₀ ∧ 0 < c ∧ c < 1/2 ∧
    ∀ᶠ m : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (m : ℝ) * δ^2 ≤ T →
      |prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m (m+1) => full (mat x) ∧ hasColPair x) -
        (Nat.choose (m+1) 2 : ℝ) * (pairPlus ρ δ ^ m + pairMinus ρ δ ^ m)| ≤ c^m ∧
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m (m+1) => ¬ full (mat x)) ≤ (3/4 : ℝ)^m ∧
      prob ρ (pos ρ δ) (neg ρ δ) (hasColPair (m := m) (l := m+1)) ≤ (3/4 : ℝ)^m := by
  obtain ⟨w, b, hw, hb, hb', hg⟩ := gap T hT
  refine ⟨min w (1/4), 2/5, lt_min hw (by norm_num), by norm_num, by norm_num, ?_⟩
  filter_upwards [hg, Pairs.eventually_small T, Pairs.rect_rates]
    with m hgm hs hr ρ δ hρ hρ' hd
  obtain ⟨hρw, hρ4⟩ := le_min_iff.mp hρ'
  have h := hs ρ δ hρ hρ4 hd
  have he : Pairs.exception ρ δ m ≤ (3/5)^m :=
    (hgm ρ δ hρ hρw hd).trans (pow_le_pow_left₀ hb.le (by linarith) m)
  refine ⟨(Pairs.rect_bounds h he).trans hr.1,
    (Pairs.prob_wide_le h he (Nat.le_succ m)).trans hr.2, ?_⟩
  refine (Pairs.prob_colPair_le_main h m (m+1)).trans
    ((Pairs.main_le_budget h le_rfl le_rfl).trans (le_trans ?_ hr.2))
  exact le_mul_of_one_le_left (Pairs.budget_nonneg m) (by norm_num)

end FiniteMath.Boundary
end
