module

public import Review.Tikhomirov.Theorem42.Main
public import Review.Tikhomirov.Averaging.SimpleAC
public import Review.Tikhomirov.Averaging.RoughDecay
public import Review.Tikhomirov.Rogozin.Main

@[expose] public section

/-!
# Theorem 4.2 for the full range `δ ∈ (0, 1]`

`Statements.auxSimpleAC` (Lemma 4.4) and `Statements.roughDecay`
(Proposition 4.5) are stated, as in the paper, for `δ < 1`; Theorem 4.2 is
stated for `δ ≤ 1` (register item G14). The proofs of the two statements in
`Averaging/` do not use `δ < 1`:
`Averaging.auxSimpleAC_le_one_of_lkrBernoulli` and
`Averaging.roughDecay_le_one_of_lkrBernoulli` are the same statements for
`δ ≤ 1`. With them the argument of `Main.lean` gives Theorem 4.2 as stated.

* `averaging_of_le_one_parts`: `Statements.averaging` from the `δ ≤ 1` forms of
  Lemma 4.4 and Proposition 4.5 and from Proposition 4.10.
* `averaging_of_refinement`: `Statements.refinement → Statements.averaging`.
-/

namespace Tikhomirov.Theorem42

open Finset

noncomputable section

/-- **Theorem 4.2** (`δ ∈ (0, 1]`) from Lemma 4.4 and Proposition 4.5 in their
forms for `δ ≤ 1` and from Proposition 4.10. -/
theorem averaging_of_le_one_parts
    (hAC : ∃ C : ℝ, 0 < C ∧
      ∀ (p δ₀ δ K : ℝ) (N n ℓ : ℕ) (hℓ : ℓ ≤ n),
        0 < p → p < 1 → 0 < δ₀ → δ₀ < 1 → δ₀ ≤ δ → δ ≤ 1 → 1 ≤ N → 1 ≤ K →
        1 / δ₀ ≤ n → δ₀ * n < ℓ →
        ∀ f : ℤ → ℝ, IsL1Density f →
        ∀ A : Fin n → Finset ℤ, Admissible N n K δ A →
        ∀ x : Fin n → ℤ, (∀ i, x i ∈ A i) →
          (∀ a b : ℤ, (Finset.Icc a b).card ≤ N →
            ∑ t ∈ Finset.Icc a b, fAvg p f x ℓ hℓ t
              ≤ C / Real.sqrt (δ₀ * n * min p (1 - p))) ∧
          (∀ a b : ℤ, N ≤ (Finset.Icc a b).card →
            ∑ t ∈ Finset.Icc a b, fAvg p f x ℓ hℓ t
              ≤ 2 * C * (Finset.Icc a b).card
                / (Real.sqrt (δ₀ * n * min p (1 - p)) * N)))
    (hRD : ∀ M p δ ε : ℝ, 0 < M → 0 < p → p ≤ 1 / 2 → 0 < δ → δ ≤ 1 → 0 < ε → ε < p →
      ∃ L : ℝ, ∃ n₀ : ℕ, 0 < L ∧
        ∀ f : ℤ → ℝ, IsL1Density f →
        ∀ (n ℓ N : ℕ) (hℓ : ℓ ≤ n) (K : ℝ), n₀ ≤ n → (n : ℝ) / 2 ≤ ℓ → 1 ≤ N → N ≤ 2 ^ n →
          0 < K →
        ∀ A : Fin n → Finset ℤ, Admissible N n K δ A →
          prob (unifBox A)
              (fun X => max (L / (N * Real.sqrt n)) ((1 - p + ε) ^ ℓ * linfNorm f)
                < linfNorm (fAvg p f (fun i => (X i : ℤ)) ℓ hℓ))
            ≤ Real.exp (-(M * n)))
    (hRef : Statements.refinement) : Statements.averaging := by
  intro δ p ε K hδ0 hδ1 hp0 hp hε0 hε hK
  obtain ⟨C, _, HC⟩ := hAC
  have hδ₀0 : 0 < min δ (1 / 2) := lt_min hδ0 (by norm_num)
  have hδ₀1 : min δ (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  exact averagingAt_of_bodies (C := C) hδ0 hp0 hp hε0 hε (by linarith)
    (fun N n ℓ hℓ hN1 h1 h2 f hf A hA x hx =>
      (HC p (min δ (1 / 2)) δ K N n ℓ hℓ hp0 (by linarith) hδ₀0 hδ₀1 (min_le_left _ _) hδ1 hN1
        hK h1 h2 f hf A hA x hx).1)
    (fun M hM => hRD M p δ (ε / 2) hM hp0 hp hδ0 hδ1 (by linarith) (by linarith)) hRef

/-- **Theorem 4.2** (TeX 566-582) from Proposition 4.10, in the full range
`δ ∈ (0, 1]`: Lemma 4.4 and Proposition 4.5 are proved in `Averaging/` for
`δ ≤ 1`, from the Lévy–Kolmogorov–Rogozin inequality proved in `Rogozin/`. -/
theorem averaging_of_refinement (hRef : Statements.refinement) : Statements.averaging :=
  averaging_of_le_one_parts
    (Averaging.auxSimpleAC_le_one_of_lkrBernoulli Rogozin.lkrBernoulli_holds)
    (Averaging.roughDecay_le_one_of_lkrBernoulli Rogozin.lkrBernoulli_holds) hRef

end

end Tikhomirov.Theorem42
