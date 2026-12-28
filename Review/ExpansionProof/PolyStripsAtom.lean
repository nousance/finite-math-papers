module

public import Review.ExpansionProof.ConverseAtomDefs
public import Review.ExpansionProof.PolyStripsFinite
public import Review.ExpansionProof.PolyStripsRates
public import Review.ExpansionProof.SquareCompress
public import Review.ExpansionProof.TwoSideInduction

@[expose] public section

/-! # Pair-free singular squares failing the polynomial atom threshold -/

noncomputable section
namespace FiniteMath.Boundary.Converse.PolyStrips

open Filter FiniteMath.Review
open scoped Classical

/-- Only the square and zero output space are needed for the polynomial
atom input in this part of the proof. -/
def OnSquare : Prop :=
  ∀ α ν : ℝ, 0 < α → α ≤ 1/4 → 0 < ν → ν ≤ 1/2 →
  ∃ L : ℝ, ∃ D : ℕ, 0 < L ∧ ∀ ξ : ℝ, 0 < ξ → ∀ᶠ n : ℕ in atTop,
    prob 0 (1/2) (1/2)
      (polyBad (m := n) (l := n) α ν (threshold L D n) ⊥) ≤ ξ^n

theorem onSquare (h : PolyAtoms) : OnSquare := by
  intro α ν hα hα' hν hν'
  obtain ⟨L, D, hL, hA⟩ := h α ν hα hα' hν hν'
  exact ⟨L, D, hL, fun ξ hξ => (hA 0 0 ξ hξ).mono fun n hn =>
    hn n (by omega) ⊥ (by simp)⟩

/-- If a normalized relation is incompressible, keep the exceptional
event for the polynomial atom input. Otherwise the pair-free square is
charged by the existing strict bound for compressible singularity. -/
private theorem cover {n s : ℕ} {d α ν : ℝ} (x : Sample n n) (hx : bad d s x) :
    Square.leftCompressed α ν x ∨ polyBad (min α (1/4)) (min ν (1/2)) d ⊥ x := by
  obtain ⟨u, hu, _, hfit, hlarge⟩ := TwoSide.bad_projected hx.2
  by_cases hi : ExpansionProjection.incompressible α ν u
  · refine Or.inr ⟨u, ⟨hu, ?_⟩, hfit, hlarge⟩
    intro y hy
    exact lt_of_le_of_lt (min_le_left _ _) (hi.2 y
      (hy.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n))))
  · exact Or.inl ⟨hx.1.1, hx.1.2, u, hu, hi, hfit⟩

/-- The probability of the smaller-threshold exception on a pair-free
singular square has a fixed strict saving, uniformly in the support cutoff. -/
theorem exceptional (hA : OnSquare) :
    ∃ L : ℝ, ∃ D : ℕ, ∃ γ : ℝ, 0 < L ∧ 0 < γ ∧ γ < 1/2 ∧
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ,
      prob 0 (1/2) (1/2) (bad (n := n) (threshold L D n) s) ≤ γ^n := by
  obtain ⟨α, ν, w, c, hα, _, hν, _, hw, hc, hc', hcomp⟩ := Square.compression_gap 0 le_rfl
  obtain ⟨L, D, hL, hpoly⟩ := hA (min α (1/4)) (min ν (1/2))
    (lt_min hα (by norm_num)) (min_le_right _ _) (lt_min hν (by norm_num)) (min_le_right _ _)
  obtain ⟨γ, hγ, hγ'⟩ := exists_between hc'
  refine ⟨L, D, γ, hL, hc.trans hγ, hγ', ?_⟩
  filter_upwards [hcomp, hpoly c hc, Square.eventually_poly_mul_pow hc.le hγ 2 0]
    with n hC hP hsum s
  have hC' : prob 0 (1/2) (1/2) (Square.leftCompressed (n := n) α ν) ≤ c^n := by
    simpa only [pos, neg, sub_zero, add_zero, one_mul] using hC 0 0 le_rfl hw.le (by simp)
  rw [pow_zero, mul_one, two_mul] at hsum
  have hp : (0 : ℝ) ≤ 1/2 := by norm_num
  exact (prob_mono le_rfl hp hp (cover (α := α) (ν := ν))).trans
    ((prob_or_le le_rfl hp hp _ _).trans ((add_le_add hC' hP).trans hsum.le))

/-- For the larger threshold we have an unconditional estimate at any
positive exceptional base, at the cost of a fixed support cutoff. -/
theorem large {β z : ℝ} (hβ : 1/2 < β) (hβ' : β < 1) (hz : 0 < z) :
    ∃ s : ℕ, 2 ≤ s ∧ ∀ᶠ n : ℕ in atTop,
      prob 0 (1/2) (1/2) (twoBad (n := n) 0 0 (β^n) s) ≤ z^n := by
  obtain ⟨s, w, hs, hw, _, h⟩ := TwoSide.eventually_bad_le (T := 0) le_rfl hβ hβ' hz
  refine ⟨s, hs, h.mono ?_⟩
  intro n hn
  simpa only [pos, neg, sub_zero, add_zero, one_mul] using
    hn 0 0 le_rfl hw.le (by norm_num) (by simp)

end FiniteMath.Boundary.Converse.PolyStrips
end
