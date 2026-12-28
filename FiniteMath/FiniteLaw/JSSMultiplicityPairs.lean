module

public import FiniteMath.FiniteLaw.JSSMultiplicityStrips
public import FiniteMath.FiniteLaw.JSSMultiplicityTransport
public import FiniteMath.FiniteLaw.JSSShannonCountingColumns
public import FiniteMath.FiniteLaw.JSSExact

@[expose] public section

/-!
# Uniform overlap bound for the actual characteristic-zero law

This theorem supplies the pairwise input to finite Bonferroni assembly.
Every scalar label is a symmetry of the original law. Same-side pairs
are transported injectively to a prime field, and opposite orientations
are handled by disjoint exterior strips. No pair-probability estimate is
left as a hypothesis of the final statement.
-/

namespace JSS.Multiplicity

open Finset Matrix
open scoped Classical
noncomputable section

variable {F : Type*} [Field F] {ι : Type} [Fintype ι]
    {w : ι → ℝ} {a : ι → F} {G : Finset F} {n k : ℕ}

omit [Field F] in
theorem rowLabel_size_pos (hk : 0 < k) (L : RowLabel G n k) : 0 < n := by
  cases L with
  | inl Z =>
    have h := Finset.card_le_univ Z.val
    simp only [Fintype.card_fin, Z.property] at h
    omega
  | inr P =>
    have h := Finset.card_le_univ P.1.val
    simp only [Fintype.card_fin, P.1.property] at h
    omega

theorem main_base_lt_one [Nontrivial ι]
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (ha : Function.Injective a) (hk : 0 < k) : Exact.base a w k < 1 := by
  have hm : StrictAnti (Exact.base a w) :=
    strictAnti_nat_of_succ_lt (Exact.base_drop a ha w hw hs)
  have hz : Exact.base a w 0 = 1 := by simp [Exact.base, hs]
  simpa only [hz] using hm hk

/-- Actual original-law canonical intersections have a uniformly smaller
exponential base. Positivity, normalization, nonuniformity, and scalar-law
symmetry are the only probabilistic assumptions. -/
theorem label_pair_original_uniform_base [Algebra ℚ F]
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (ha : Function.Injective a) (hnonuniform : ∃ i j, w i ≠ w j)
    (hG : ∀ t ∈ G, JSS.Multipliers.IsLawMultiplier w a t) (hk : 0 < k) :
    ∃ C β : ℝ, 0 ≤ C ∧ 0 < β ∧ β < Exact.base a w k ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∀ U V : Label G n k, U ≠ V →
        eventMass (JSS.Sparse.weight w) (fun X : Matrix (Fin n) (Fin n) ι =>
          labelEvent U (X.map a) ∧ labelEvent V (X.map a)) ≤ C * β ^ n := by
  have : Nontrivial ι := by
    obtain ⟨i, j, hij⟩ := hnonuniform
    exact ⟨⟨i, j, fun h => hij (congrArg w h)⟩⟩
  obtain ⟨θ, hθ0, hθM, hsame⟩ :=
    same_side_original_uniform_base hw hs ha hnonuniform hG hk
  apply label_pair_uniform_base w (fun i => (hw i).le) hs a G k
    (Exact.base_pos a hw k) (main_base_lt_one hw hs ha hk) hθ0 hθM
  · intro n L
    exact JSS.Shannon.Counting.columnMass_le_main_base hw hs ha hG
      (rowLabel_size_pos hk L) L
  · exact hsame

end
end JSS.Multiplicity
