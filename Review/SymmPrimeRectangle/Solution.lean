module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.RingTheory.Multiplicity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Review.SymmRectProof.Sets
public import Review.SymmRectProof.Border

@[expose] public section

/-! # A common rectangle for finitely many primes

Paper 11, cases of Lemmas 6.6 and 6.5, Proposition D.1 (common rectangle) and Corollary D.2
(bordered rank at every listed prime). The one-digit and common rectangle results assume the
bounded-torsion Freiman-Ruzsa theorem at the primes in question. -/

noncomputable section
namespace FiniteMath.Verification.SymmPrimeRectangle
open Finset Module Filter Matrix
open scoped Classical Pointwise

/-- The bounded-torsion Freiman-Ruzsa theorem of Gowers, Green, Manners and Tao at the
prime `p`, with exponent `C`: a set of doubling `M` in a finite vector space over the field
of order `p` lies in at most `(2M)^C` translates of a subspace no larger than the set. -/
def FreimanRuzsa (p C : ℕ) : Prop :=
  ∀ (d : ℕ) (A : Finset (Fin d → ZMod p)) (M : ℝ), A.Nonempty →
    ((A + A).card : ℝ) ≤ M * A.card →
    ∃ (H : Submodule (ZMod p) (Fin d → ZMod p)) (T : Finset (Fin d → ZMod p)),
      (T.card : ℝ) ≤ (2*M)^C ∧ Nat.card H ≤ A.card ∧ ∀ a ∈ A, ∃ t ∈ T, a - t ∈ H

/-- The ring `ℤ_(p)` of rationals with denominator prime to `p`. -/
def Local (p : ℕ) (q : ℚ) : Prop := ¬ p ∣ q.den

/-- The ideal `p ℤ_(p)`. -/
def Divisible (p : ℕ) (q : ℚ) : Prop := ∃ r : ℚ, Local p r ∧ q = p * r

/-- `T = log₂(s+2)`. The Lean proof uses `K = T^12`, `b = T^(-10)` and `ℓ = ⌈T^8⌉`. -/
def T (s : ℕ) : ℝ := Real.logb 2 (s+2)

/-- `x^T U⁻¹ y` over the rationals. -/
def form {s : ℕ} (U : Matrix (Fin s) (Fin s) ℤ) (x y : Fin s → ℤ) : ℚ :=
  (fun i => (x i : ℚ)) ⬝ᵥ ((U.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ fun i => (y i : ℚ))

/-- Reduction modulo `p`. -/
def red (p s : ℕ) (y : Fin s → ℤ) : Fin s → ZMod p := fun i => (y i : ZMod p)

/-- The direction `D_(X,p)`: the span of `X - X` modulo `p`. -/
def direction (p : ℕ) {s : ℕ} (X : Finset (Fin s → ℤ)) : Submodule (ZMod p) (Fin s → ZMod p) :=
  Submodule.span (ZMod p) {v | ∃ x ∈ X, ∃ y ∈ X, v = red p s x - red p s y}

/-- Lemma 6.6 at `k = 1`. Here `c` and `s₀` depend only on `p` and `δ`, and `C` only on `p`. -/
theorem one_digit (p : ℕ) [Fact p.Prime] (C : ℕ) (hFR : FreimanRuzsa p C) (δ : ℝ) (δ0 : 0 < δ)
    (δ1 : δ ≤ 1) (hp : 4/δ < p) :
    ∃ c s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
      (E : Finset (X × Y)) (a : ℝ), δ/2 ≤ a → a * (Fintype.card X * Fintype.card Y) ≤ E.card →
      ∀ M : Matrix X Y ℚ, M.rank ≤ s+1 → (∀ x y, Local p (M x y)) → (∀ q ∈ E, M q.1 q.2 = 0) →
      ∃ (X' : Finset X) (Y' : Finset Y), X'.Nonempty ∧ Y'.Nonempty ∧
        (∀ x ∈ X', ∀ y ∈ Y', Divisible p (M x y)) ∧
        (a - 4*(1/(T s)^10)) * (X'.card * Y'.card) ≤
          ((E.filter fun q => q.1 ∈ X' ∧ q.2 ∈ Y').card : ℝ) ∧
        Real.logb 2 ((Fintype.card X : ℝ)/X'.card) ≤ ((s:ℝ)+1)/(T s)^12 + (T s)^c ∧
        Real.logb 2 ((Fintype.card Y : ℝ)/Y'.card) ≤ ((s:ℝ)+1)/(T s)^12 + (T s)^c := by
  obtain ⟨c, t₀, -, H⟩ := FiniteMath.SymmRect.digit_rel p C hFR δ δ0 δ1 hp
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (FiniteMath.SymmRect.T_tendsto.eventually_ge_atTop t₀)
  refine ⟨c, s₀, fun s hs X Y _ _ _ _ E a ha hd M hr hl hz => ?_⟩
  obtain ⟨S, -, R, -, hS, hR, h1, h2, h3, h4⟩ := H s (hs₀ s hs) X Y E univ univ univ_nonempty
    univ_nonempty a ha (FiniteMath.SymmRect.dense_univ E a hd) M hr (fun x _ y _ => hl x y) hz
  rw [card_univ] at h1 h2
  exact ⟨S, R, hS, hR, h3, h4, FiniteMath.SymmRect.bits_le hS Fintype.card_pos h1,
    FiniteMath.SymmRect.bits_le hR Fintype.card_pos h2⟩

/-- Lemma 6.5 on the inverse pivot for all `ℓ ≥ 1`. The constant `A` depends on `δ` and
`ε` only, and `multiplicity p (det U)` is `v_p(det U)`. -/
theorem truncation (δ ε : ℝ) (δ0 : 0 < δ) (δ1 : δ ≤ 1) (ε0 : 0 < ε) (hε : ε < δ/6) :
    ∃ A : ℝ, ∀ (p : ℕ) [Fact p.Prime] (l : ℕ), 1 ≤ l → ∀ (s : ℕ) (U : Matrix (Fin s) (Fin s) ℤ),
      U.det ≠ 0 → ∀ (c : ℤ) (X Y : Finset (Fin s → ℤ)), X.Nonempty → Y.Nonempty →
      ∀ E ⊆ (X ×ˢ Y).filter (fun q => form U q.1 q.2 - c = 0), ∀ a : ℝ, δ/2 ≤ a →
      a * (X.card * Y.card) ≤ E.card →
      ∃ X' ⊆ X, ∃ Y' ⊆ Y, X'.Nonempty ∧ Y'.Nonempty ∧
        (∀ x ∈ X', ∀ y ∈ Y', Local p (p^l * (form U x y - c))) ∧
        (a - 2*ε) * (X'.card * Y'.card) ≤ ((E.filter fun q => q.1 ∈ X' ∧ q.2 ∈ Y').card : ℝ) ∧
        Real.logb 2 ((X.card : ℝ)/X'.card) ≤ A * ((multiplicity (p:ℤ) U.det : ℝ)/l + 1) ∧
        Real.logb 2 ((Y.card : ℝ)/Y'.card) ≤ A * ((multiplicity (p:ℤ) U.det : ℝ)/l + 1) := by
  refine ⟨FiniteMath.SymmRect.truncA δ ε, fun p _ l hl s U hU c X Y hX hY E hE a ha hd => ?_⟩
  exact FiniteMath.SymmRect.truncation δ ε δ0 δ1 ε0 hε p l hl s U hU c X Y hX hY E hE a ha hd

/-- Proposition D.1. The function `ω = o(s)` depends on `P`, `δ` and `A₀` only. -/
theorem common_rectangle (δ A₀ : ℝ) (δ0 : 0 < δ) (δ1 : δ ≤ 1) (hA : 0 < A₀) (P : Finset ℕ)
    (hP0 : P.Nonempty) (hP : ∀ p ∈ P, p.Prime ∧ 4/δ < p) (hFR : ∀ p ∈ P, ∃ C, FreimanRuzsa p C) :
    ∃ ω : ℕ → ℝ, Tendsto (fun s : ℕ => ω s / s) atTop (nhds 0) ∧
      ∀ (s : ℕ) (U : Matrix (Fin s) (Fin s) ℤ), U.det ≠ 0 →
      Real.logb 2 |(U.det:ℝ)| ≤ A₀*s*Real.logb 2 (s+2) →
      ∀ (c : ℤ) (X Y : Finset (Fin s → ℤ)), X.Nonempty → Y.Nonempty →
      δ * (X.card * Y.card) ≤ ((X ×ˢ Y).filter fun q => form U q.1 q.2 = c).card →
      ∃ X' ⊆ X, ∃ Y' ⊆ Y, X'.Nonempty ∧ Y'.Nonempty ∧
        (2:ℝ)^(-(ω s)) * X.card ≤ X'.card ∧ (2:ℝ)^(-(ω s)) * Y.card ≤ Y'.card ∧
        δ/2 * (X'.card * Y'.card) ≤ ((X' ×ˢ Y').filter fun q => form U q.1 q.2 = c).card ∧
        ∀ p ∈ P, ∀ x ∈ X', ∀ y ∈ Y', Divisible p (form U x y - c) := by
  exact FiniteMath.SymmRect.common δ A₀ δ0 δ1 hA P hP0 fun p hp => ⟨(hP p hp).1, (hP p hp).2, hFR p hp⟩

/-- Corollary D.2. The sets `X'`, `Y'` are any sets with the congruence of Proposition D.1 at `p`,
and `X₁`, `Y₁` any subsets. The borders have as columns `m` (and `k`) vectors in the two directions;
in the last part `u` (and `w`) arbitrary columns are added. -/
theorem bordered_rank (p : ℕ) [Fact p.Prime] (s : ℕ) (U : Matrix (Fin s) (Fin s) ℤ) (hU : U.det ≠ 0)
    (c : ℤ) (X' Y' : Finset (Fin s → ℤ)) (h : ∀ x ∈ X', ∀ y ∈ Y', Divisible p (form U x y - c))
    (X₁ Y₁ : Finset (Fin s → ℤ)) (hX : X₁ ⊆ X') (hY : Y₁ ⊆ Y') :
    (∀ (m k : ℕ) (L : Matrix (Fin s) (Fin m) (ZMod p)) (L' : Matrix (Fin s) (Fin k) (ZMod p)),
      (∀ j, L.col j ∈ direction p X₁) → (∀ j, L'.col j ∈ direction p Y₁) →
      (fromBlocks (U.map (Int.cast : ℤ → ZMod p)) L' Lᵀ 0).rank ≤ s) ∧
    finrank (ZMod p) (direction p X₁) + finrank (ZMod p) (direction p Y₁) ≤ s ∧
    ∀ (m k u w : ℕ) (L : Matrix (Fin s) (Fin m) (ZMod p)) (L' : Matrix (Fin s) (Fin k) (ZMod p))
      (V : Matrix (Fin s) (Fin u) (ZMod p)) (V' : Matrix (Fin s) (Fin w) (ZMod p)),
      (∀ j, L.col j ∈ direction p X₁) → (∀ j, L'.col j ∈ direction p Y₁) →
      (fromBlocks (U.map (Int.cast : ℤ → ZMod p)) (fromCols L' V') (fromCols L V)ᵀ 0).rank ≤
        s + u + w := by
  have h' : ∀ x ∈ X₁, ∀ y ∈ Y₁, FiniteMath.SymmRect.Divisible p (FiniteMath.SymmRect.form U x y - c) :=
    fun x hx y hy => h x (hX hx) y (hY hy)
  refine ⟨fun m k L L' hL hL' => FiniteMath.SymmRect.border_rank U hU c X₁ Y₁ h' L L' hL hL',
    FiniteMath.SymmRect.dir_sum U hU c X₁ Y₁ h', fun m k u w L L' V V' hL hL' => ?_⟩
  have := FiniteMath.SymmRect.border_extend (U.map (Int.cast : ℤ → ZMod p)) L L' V V' s
    (FiniteMath.SymmRect.border_rank U hU c X₁ Y₁ h' _ _
      (fun j => by
        rcases j with j | j
        · exact hL j
        · exact Submodule.zero_mem _)
      (fun j => by
        rcases j with j | j
        · exact hL' j
        · exact Submodule.zero_mem _))
  rwa [Fintype.card_fin, Fintype.card_fin] at this

end FiniteMath.Verification.SymmPrimeRectangle
