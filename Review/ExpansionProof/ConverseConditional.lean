module

public import Review.ExpansionProof.ConverseHSW
public import Review.ExpansionProof.ConversePolyRates
public import Review.ExpansionProof.ConversePolySquare
public import Review.ExpansionProof.ConverseSixth
public import Review.ExpansionProof.PolyStrips

@[expose] public section

/-!
# Theorem 11, conditional inverse-power error at the cutoff

This branch takes precisely two external hypotheses. HSWCover is the
covering statement for fair signs at degree two. XieSpan is the
penultimate-dimension random-span statement. The argument never uses
the strict square estimate or the arithmetic tail.
-/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Filter Asymptotics Expansion Expansion.Sixth

variable {a b : ℕ}

theorem square_of_cover_and_span (hH : HSWCover) (hX : XieSpan) :
    Rapid (1/2) (fun n => sigma n 0 0) :=
  rapid_square (polyAtoms_of_HSW hH) hX

theorem polynomial_deltas (hH : HSWCover) (hX : XieSpan) (D : Bool)
    (ha : 0 < a) (hb : 0 < b) (A : ℝ) :
    ∀ᶠ t : ℕ in atTop,
      |tailDelta D (a+b-1) a b t 0 0| + |pointDelta D (a+b-1) a b t 0 0| ≤
        ((t+b:ℕ):ℝ)^(-A) * ((1/2:ℝ)^(a+b-1))^(t+b) := by
  have hA := polyAtoms_of_HSW hH
  have hU := rapid_unlocalized hA (rapid_square hA hX)
  exact (rapid_deltas hU D ha hb).real_order (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
    (by positivity) b A

/-- A simultaneous eventual bound for the two formulas, with n columns. -/
theorem polynomial_transfer (hH : HSWCover) (hX : XieSpan) (D : Bool)
    (ha : 0 < a) (hb : 0 < b) (A : ℝ) :
    let B := (1/2:ℝ)^(a+b-1)
    ∀ᶠ n : ℕ in atTop,
      let t := n-b
      let m := t+a
      let P := prob (m := m) (l := n) 0 (1/2) (1/2)
      let Z₀ := sides D B m n a b 0 0
      let Z₁ := sides D B m n (a+1) (b+1) 0 0
      |P (fun x => (realMat x).rank ≤ t) - Z₀| ≤ (n:ℝ)^(-A) * B^n ∧
      |P (fun x => (realMat x).rank = t) - (Z₀ - Z₁)| ≤ (n:ℝ)^(-A) * B^n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (polynomial_deltas hH hX D ha hb A)
  filter_upwards [eventually_ge_atTop (N+b)] with n hn
  have h := hN (n-b) (by omega)
  have he := And.intro ((le_add_of_nonneg_right (abs_nonneg _)).trans h)
    ((le_add_of_nonneg_left (abs_nonneg _)).trans h)
  unfold tailDelta pointDelta at he
  rw [Nat.sub_add_cancel (by omega : b ≤ n), show pos 0 0 = 1/2 by simp [pos],
    show neg 0 0 = 1/2 by simp [neg]] at he
  exact he

private theorem bigO_of_abs {f g : ℕ → ℝ} (h : ∀ᶠ n in atTop, |f n| ≤ g n) :
    f =O[atTop] g := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [h] with n hn
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact hn.trans (le_abs_self _)

/-- The conditional assertion in Theorem 11, in big-O notation. -/
theorem polynomial_errors (hH : HSWCover) (hX : XieSpan) (D : Bool)
    (ha : 0 < a) (hb : 0 < b) (A : ℝ) :
    let B := (1/2:ℝ)^(a+b-1)
    let P := fun n => prob (m := n-b+a) (l := n) 0 (1/2) (1/2)
    let Z₀ := fun n => sides D B (n-b+a) n a b 0 0
    let Z₁ := fun n => sides D B (n-b+a) n (a+1) (b+1) 0 0
    let rate := fun n : ℕ => (n:ℝ)^(-A) * B^n
    ((fun n => P n (fun x => (realMat x).rank ≤ n-b) - Z₀ n) =O[atTop] rate) ∧
    ((fun n => P n (fun x => (realMat x).rank = n-b) - (Z₀ n - Z₁ n)) =O[atTop] rate) := by
  have h := polynomial_transfer hH hX D ha hb A
  exact ⟨bigO_of_abs (h.mono fun _ hn => hn.1), bigO_of_abs (h.mono fun _ hn => hn.2)⟩

/-- In particular all six coefficients of both corank-two formulas follow
from the two external hypotheses alone. -/
theorem polynomial_six (hH : HSWCover) (hX : XieSpan) (A : ℝ) :
    let rate := fun n : ℕ => (n:ℝ)^(-A) * (1/8)^n
    ((fun n => tail n - sixTerms n 1) =O[atTop] rate) ∧
    ((fun n => point n - sixTerms n 0) =O[atTop] rate) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (polynomial_deltas hH hX false (by decide : 0 < 2) (by decide : 0 < 2) A)
  have he : ∀ᶠ n : ℕ in atTop, |tail n - sixTerms n 1| + |point n - sixTerms n 0| ≤
      (n:ℝ)^(-A) * (1/8)^n := by
    filter_upwards [eventually_ge_atTop (N+2)] with n hn
    have h := hN (n-2) (by omega)
    rw [(six_deltas _).1, (six_deltas _).2, Nat.sub_add_cancel (by omega : 2 ≤ n),
      show (1/2:ℝ)^(2+2-1:ℕ) = 1/8 by norm_num] at h
    exact h
  exact ⟨bigO_of_abs (he.mono fun _ hn => (le_add_of_nonneg_right (abs_nonneg _)).trans hn),
    bigO_of_abs (he.mono fun _ hn => (le_add_of_nonneg_left (abs_nonneg _)).trans hn)⟩

end FiniteMath.Boundary.Converse
end
