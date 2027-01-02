module

public import Review.ExpansionRectProof.Square
public import Review.ExpansionRectProof.LocalBridge

@[expose] public section

noncomputable section
namespace FiniteMath.Verification.ExpansionRectLocal

open Filter Module Finset
open scoped Classical Matrix

variable {m n : ℕ}

/-- For j ≥ 1 the maximum in the definition of ell exists. -/
theorem ell_greatest : ∀ j : ℕ, 1 ≤ j → IsGreatest (equationSizes j) (ell j) := by
  intro j hj
  rw [Bridge.ell_eq hj]
  exact Boundary.Expansion.ell_isGreatest hj

#print axioms ell_greatest

/-- A label is active when its unit vector is not allowed. A listed space
of codimension d has at most d ell(H+1−d) active labels. -/
theorem active_labels :
    ∀ (θ : ℝ) (H : ℕ), 1 ≤ H → (1/2:ℝ)^H ≤ θ →
      ∀ (D : Bool) (m k : ℕ) (V : Space m), Admissible D θ k V →
        let d := m - finrank ℝ V
        d ≤ H ∧
        ((univ : Finset (Fin m)).filter fun i => Pi.single i (1:ℝ) ∉ V).card ≤ d * ell (H+1-d) := by
  intro θ H _ hH D m k V hV d
  have hl := (Boundary.Verification.Rectangles.FiniteSum.admissible_iff V).mp hV
  have hd : d ≤ H := Boundary.Expansion.codim_le_of_le_fair (hH.trans hl.2.2)
  have ha := Boundary.Expansion.active_card_le (hH.trans hl.2.2)
  refine ⟨hd, ?_⟩
  rw [Bridge.ell_eq (by omega)]
  exact ha

#print axioms active_labels

/-- Estimate (2.1). The cap depends only on the cutoff. The constants c
and ε serve every height m ≤ n+k. -/
theorem local_estimate :
    ∀ (θ : ℝ) (H : ℕ), 1 ≤ H → (1/2:ℝ)^H ≤ θ → ∀ D : Bool,
      ∃ Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ, Represents D θ Z ∧
        ∀ k s : ℕ, 0 < k → cap H ≤ s → ∀ T : ℝ,
          ∃ c ε : ℝ, 0 < c ∧ c < θ ∧ 0 < ε ∧
            ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n+k → ∀ ρ δ : ℝ,
              0 ≤ ρ → ρ ≤ ε → (n:ℝ)*δ^2 ≤ T → (D = true ∨ ρ = 0) →
                |probability m n ρ δ (fun A => A.rank + k ≤ m ∧ LocalWitness k s A) -
                  Z m k n ρ δ| ≤ c^n := by
  intro θ H _ hH D
  have hθ : 0 < θ := lt_of_lt_of_le (by positivity) hH
  refine ⟨_, Boundary.Verification.Rectangles.FiniteSum.represents_Z D θ, ?_⟩
  intro k s hk hs T
  rw [Bridge.cap_eq] at hs
  obtain ⟨c, ε, hc, hcθ, hε, h⟩ := Boundary.OneSide.WideLocal.uniform_rate k k s hk T D hθ
    (fun m V hV => by
      have hd := Boundary.Expansion.codim_le_of_le_fair (hH.trans hV)
      exact ((Boundary.Expansion.active_card_le (hH.trans hV)).trans
        (le_sup (f := fun d => d * Boundary.Expansion.ell (H+1-d))
          (mem_range.mpr (Nat.lt_succ_of_le hd)))).trans hs)
  refine ⟨c, ε, hc, hcθ, hε, ?_⟩
  filter_upwards [h] with n hn m hm ρ δ hρ hρε hδ hD
  have := hn m hm ρ δ hρ hρε hδ hD
  rw [Bridge.probability_eq]
  simp only [Bridge.witness_iff]
  exact this

#print axioms local_estimate

/-- When the rank is at most t and there is no local witness of defect a,
some left relation is long. The entries are arbitrary real numbers. -/
theorem long_of_no_witness :
    ∀ (t a n s : ℕ) (A : Matrix (Fin (t+a)) (Fin n) ℝ),
      A.rank ≤ t → ¬ LocalWitness a s A → LongRelation t s A := by
  intro t a n s A hr hl
  exact long_relation A hr hl

#print axioms long_of_no_witness

/-- The input from Paper 4, (10.1), with zero target. The support bound s
precedes β. The window and the threshold may depend on β. -/
theorem exceptional_rate :
    ∀ (a : ℕ) (T ξ : ℝ), 0 < ξ → ξ < 1 →
      ∃ s : ℕ, ∀ β : ℝ, 1/2 < β → β < 1 → ∃ ε : ℝ, 0 < ε ∧
        ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (t:ℝ)*δ^2 ≤ T →
          probability (t+a) t ρ δ (Exceptional ρ δ (β^t) s) ≤ ξ^t := by
  intro a T ξ hξ hξ'
  obtain ⟨s, h⟩ := Boundary.OneSide.zeroBad_rate a T hξ hξ'
  refine ⟨s, fun β hβ hβ' => ?_⟩
  obtain ⟨ε, hε, hh⟩ := h β hβ hβ'
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hh] with t ht ρ δ hρ hρε hδ
  rw [Bridge.probability_eq]
  simp only [Bridge.exceptional_iff]
  exact ht ρ δ hρ hρε hδ

#print axioms exceptional_rate

/-- Estimate (3.1), for every size and with the exact exceptional
probability on a block with t columns. -/
theorem omitted_columns :
    ∀ (t a b s : ℕ) (ρ δ β : ℝ), 0 ≤ ρ → ρ ≤ 1 → |δ| ≤ 1/2 → 0 ≤ β →
      probability (t+a) (t+b) ρ δ (LongRelation t s) ≤
        ((t+b).choose b : ℝ) *
          (probability (t+a) t ρ δ (Exceptional ρ δ (β^t) s) + β^(t*b)) := by
  intro t a b s ρ δ β hρ hρ' hδ hβ
  have h := Boundary.OneSide.omitted_le (m := t+a) (s := s) (Nat.le_add_right t b)
    hρ hρ' hδ (pow_nonneg hβ t)
  rw [Bridge.probability_eq, Bridge.probability_eq]
  simp only [Bridge.exceptional_iff]
  rw [Nat.add_sub_cancel_left, ← pow_mul, Nat.choose_symm_add] at h
  exact h

#print axioms omitted_columns

/-- The consequence used for Theorems 1 and 3. One support bound s gives
every exponential base above 2^(−b). -/
theorem long_relation_rate :
    ∀ (a b : ℕ), 0 < a → 0 < b → ∀ T : ℝ,
      ∃ s : ℕ, ∀ c : ℝ, (1/2:ℝ)^b < c → ∃ ε : ℝ, 0 < ε ∧
        ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (t:ℝ)*δ^2 ≤ T →
          probability (t+a) (t+b) ρ δ (LongRelation t s) ≤ c^t := by
  intro a b ha hb T
  obtain ⟨s, _, h⟩ := Boundary.OneSide.long_tail a b ha hb (max T 0) (le_max_right _ _)
  refine ⟨s, fun c hc => ?_⟩
  obtain ⟨ε, hε, hh⟩ := h c hc
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hh] with t ht ρ δ hρ hρε hδ
  rw [Bridge.probability_eq]
  exact ht ρ δ hρ hρε (hδ.trans (le_max_left _ _))

#print axioms long_relation_rate

/-- One deletion. The retained rows are R. A short relation u among them
has a nonzero coefficient at i. Without row i the rows still span, and
the required defect of a local witness drops by one. -/
theorem delete_row :
    ∀ (m n k s : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (R : Finset (Fin m)) (u : Fin m → ℝ) (i : Fin m),
      support u ⊆ R → u ᵥ* A = 0 → (support u).card ≤ s → u i ≠ 0 →
      (¬ ∃ I ⊆ R, I.card ≤ (k+1) * s ∧ finrank ℝ (rowSpan A I) + (k+1) ≤ I.card) →
        rowSpan A (R.erase i) = rowSpan A R ∧
        ¬ ∃ I ⊆ R.erase i, I.card ≤ k * s ∧ finrank ℝ (rowSpan A I) + k ≤ I.card := by
  intro m n k s A R u i hs hu hc hi h
  exact ⟨rowSpan_erase hu hs hi, fun h' => h (delete_witness hs hu hc hi h')⟩

#print axioms delete_row

/-- The common square. The rows r and the columns c are chosen separately
from the original matrix. Each family spans before intersection and has
only long relations. Relations of the singular square extend over the
whole strips. The square has no zero line and no equal or opposite pair
of lines. -/
theorem deterministic_square :
    ∀ (t a b s : ℕ), 0 < a → 0 < b → 2 ≤ s →
      ∀ A : Matrix (Fin (t+a)) (Fin (t+b)) ℝ,
        A.rank ≤ t → ¬ LocalWitness a s A → ¬ LocalWitness b s Aᵀ →
        ∃ (r : Fin (t+1) ↪o Fin (t+a)) (c : Fin (t+1) ↪o Fin (t+b)),
          (rowSpan A (univ.map r.toEmbedding) = rowSpan A univ ∧
            NoShort s A (univ.map r.toEmbedding)) ∧
          (rowSpan Aᵀ (univ.map c.toEmbedding) = rowSpan Aᵀ univ ∧
            NoShort s Aᵀ (univ.map c.toEmbedding)) ∧
          let Q := A.submatrix r c
          Q.det = 0 ∧
          (∀ u, u ᵥ* Q = 0 → u ᵥ* A.submatrix r id = 0) ∧
          (∀ v, Q *ᵥ v = 0 → A.submatrix id c *ᵥ v = 0) ∧
          (∀ u, u ᵥ* Q = 0 → u ≠ 0 → s < (support u).card) ∧
          (∀ v, Q *ᵥ v = 0 → v ≠ 0 → s < (support v).card) ∧
          (∀ i, Q i ≠ 0 ∧ Qᵀ i ≠ 0) ∧
          (∀ i j, i ≠ j → Q i ≠ Q j ∧ Q i ≠ -Q j ∧ Qᵀ i ≠ Qᵀ j ∧ Qᵀ i ≠ -Qᵀ j) := by
  intro t a b s _ _ hs A hr hl hl'
  exact common_square hs A hr hl hl'

#print axioms deterministic_square

end FiniteMath.Verification.ExpansionRectLocal
end
