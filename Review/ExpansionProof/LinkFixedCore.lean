module

public import Review.ExpansionProof.LinkDefs
public import Review.ExpansionProof.LinkEventDefs
public import Review.ExpansionProof.LinkMass
public import Review.ExpansionProof.OneShapes
public import Review.ExpansionProof.SignLaw

@[expose] public section

/-! # The first mass over every rectangular shape

At the maximal fair mass the second orientation survives only for squares.
The point and tail lists coincide. The interior argument covers every
proper rectangle and also the squares of deficiency at least two.
-/

noncomputable section
namespace FiniteMath.Boundary.Links

open Expansion OneSide Filter Finset
open scoped Classical

variable {k m n : ℕ} {ρ δ z : ℝ} {through : Bool}

def multiplicity (m n : ℕ) : ℝ := if m = n then 2 else 1

theorem sign_card (point : Bool) (m n k : ℕ) :
    rankMass false point m n k =
      prob 0 (1/2) (1/2) (rankEvent (m := m) (n := n) point k) := by
  rw [prob_fair_eq_card]
  unfold rankMass
  congr 3
  ext x
  simp only [mem_filter, rankEvent, realMat_signSample]
  rfl

theorem range_top (hk : 0 < k) (hkm : k ≤ m) (hmn : m ≤ n)
    (hc : through = true ∨ 2 ≤ k ∨ m < n) :
    rangeOK through ((1/2 : ℝ)^k) (m-(m-k)) (n-(m-k)) := by
  unfold rangeOK
  split
  · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · apply pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num)
    rcases hc with h | h | h
    · contradiction
    · omega
    · omega

theorem sides_top (hkm : k ≤ m) (hmn : m ≤ n) (ρ δ : ℝ) :
    sides true ((1/2 : ℝ)^k) m n (m-(m-k)) (n-(m-k)) ρ δ =
      multiplicity m n * Z true ((1/2 : ℝ)^k) m k n ρ (pos ρ δ) (neg ρ δ) := by
  unfold sides multiplicity
  rw [show m-(m-k) = k by omega]
  rcases hmn.eq_or_lt with rfl | hl
  · rw [show m-(m-k) = k by omega, ite_eq_left rfl, two_mul]
  · have he : (1/2 : ℝ)^(n-(m-k)) < (1/2 : ℝ)^k :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    rw [Z_above_pivot he, ite_eq_right hl.ne, one_mul, add_zero]

theorem next_top (hkm : k ≤ m) (hmn : m ≤ n) (ρ δ : ℝ) :
    sides true ((1/2 : ℝ)^k) m n (m-(m-k)+1) (n-(m-k)+1) ρ δ = 0 := by
  have ha : (1/2 : ℝ)^(m-(m-k)+1) < (1/2 : ℝ)^k :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hb : (1/2 : ℝ)^(n-(m-k)+1) < (1/2 : ℝ)^k :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
  rw [sides, Z_above_pivot ha, Z_above_pivot hb, add_zero]

theorem rank_top (hkm : k ≤ m) (hmn : m ≤ n)
    (hf : bothFormulas true ((1/2 : ℝ)^k) m n (m-k) ρ δ z) (point : Bool) :
    |prob ρ (pos ρ δ) (neg ρ δ) (rankEvent (m := m) (n := n) point k) -
      multiplicity m n * Z true ((1/2 : ℝ)^k) m k n ρ (pos ρ δ) (neg ρ δ)| ≤ z := by
  unfold bothFormulas at hf
  dsimp only at hf
  rw [sides_top hkm hmn, next_top hkm hmn, sub_zero] at hf
  cases point
  · have h : rankEvent (m := m) (n := n) false k =
        fun x => (realMat x).rank ≤ m-k := by
      funext x
      simp only [rankEvent, Bool.false_eq_true, ite_false]
      exact propext (by omega)
    rw [h]
    exact hf.1
  · have h : rankEvent (m := m) (n := n) true k =
        fun x => (realMat x).rank = m-k := by
      funext x
      simp only [rankEvent, ite_true]
      exact propext (by omega)
    rw [h]
    exact hf.2

/-- A fixed leading list at every shape. No lower bound on the short
side beyond the defect is needed. -/
theorem all_top (through : Bool) (hgap : through = true → SquareGap)
    (k : ℕ) (hk : 0 < k) (T : ℝ) :
    ∃ γ ε : ℝ, 0 < γ ∧ γ < (1/2 : ℝ)^k ∧ 0 < ε ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (n:ℝ)*δ^2 ≤ T →
      ∀ m, k ≤ m → m ≤ n → (through = true ∨ 2 ≤ k ∨ m < n) → ∀ point : Bool,
        |prob ρ (pos ρ δ) (neg ρ δ) (rankEvent (m := m) (n := n) point k) -
          multiplicity m n * Z true ((1/2 : ℝ)^k) m k n ρ (pos ρ δ) (neg ρ δ)| ≤ γ^n := by
  obtain ⟨γ,ε,hγ,hγ',hε,_,hw⟩ :=
    uniform_shapes through hgap true T (θ := (1/2 : ℝ)^k) (by positivity)
  refine ⟨γ,ε,hγ,hγ',hε,?_⟩
  filter_upwards [hw] with n hn ρ δ hρ hρε hδ m hkm hmn hc
  exact rank_top hkm hmn (hn ρ δ hρ hρε hδ (Or.inl rfl) _ le_rfl m n (m-k)
    (max_eq_right hmn) (by omega) (by omega) (range_top hk hkm hmn hc))

end FiniteMath.Boundary.Links
end
