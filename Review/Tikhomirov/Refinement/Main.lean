module

public import Review.Tikhomirov.Refinement.Params
public import Review.Tikhomirov.Refinement.Chain

@[expose] public section

/-!
# Proposition 4.10 (TeX 1223-1461)

Assembly of the two halves of the proof with the explicit parameters
`μ = mu M ε = exp(-16 M / ε) / (24 · 1024)`, `η = μ⁴`,
`n₀ = n0 p ε R̃ L₀ M`, `m = ⌊ε n / 2⌋`, `H = L / (2 N √n)` and
`ρ = R̃ / (N √n)`.

* `threshold_eq`: `(p/√2 + 1 - p) L / (N √n) = (√2 p + 2 (1 - p)) H`;
* `hyp_of`: the hypotheses of Proposition 4.10 give `Hyp p μ H ρ N g`;
* `refinement_explicit`: Proposition 4.10 with the explicit `n₀` and `η`;
* `refinement_holds : Statements.refinement`.
-/

namespace Tikhomirov.Refinement

open Finset

noncomputable section

/-- The threshold of Proposition 4.10 in terms of `H = L / (2 d)`, `d = N √n`
(TeX 1407-1408). -/
theorem threshold_eq (p L d : ℝ) :
    (p / Real.sqrt 2 + 1 - p) * L / d = (Real.sqrt 2 * p + 2 * (1 - p)) * (L / (2 * d)) := by
  have hrr : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hr0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hr : p / Real.sqrt 2 = Real.sqrt 2 * p / 2 := by
    rw [div_eq_div_iff hr0 two_ne_zero]
    linear_combination (-p) * hrr
  rw [hr]
  ring

/-- The hypotheses of Proposition 4.10 on `g` (TeX 1226-1231) in the normalised
form `Hyp` with `H = L / (2 N √n)` and `ρ = R̃ / (N √n)`. The inequality
`8 ρ ≤ H` is `L ≥ 16 R̃`. -/
theorem hyp_of {p R L μ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 64)
    (hR : 0 < R) (hRL : 16 * R ≤ L) {n N : ℕ} (hn : 1 ≤ n) (hN1 : 1 ≤ N) {g : ℤ → ℝ}
    (hg : IsL1Density g) (hlip : LogLipschitz (μ ^ 4) g)
    (hmass : ∀ a : ℤ, ∑ t ∈ Finset.Ico a (a + N), g t ≤ R / Real.sqrt n)
    (hle : ∀ t, g t ≤ L / (N * Real.sqrt n)) :
    Hyp p μ (L / (2 * (N * Real.sqrt n))) (R / (N * Real.sqrt n)) N g := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hd : 0 < (N : ℝ) * Real.sqrt n := mul_pos hN0 hs
  refine ⟨hp0, hp1, hμ0, hμ1, hN1, div_pos hR hd, ?_, hg, hlip, fun a => ?_, fun t => ?_⟩
  · have e1 : 8 * (R / (N * Real.sqrt n)) = 8 * R / (N * Real.sqrt n) := by ring
    have e2 : L / (2 * (N * Real.sqrt n)) = L / 2 / (N * Real.sqrt n) := by ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  · have e : R / (N * Real.sqrt n) * N = R / Real.sqrt n := by
      rw [div_mul_eq_mul_div, div_eq_div_iff hd.ne' hs.ne']
      ring
    rw [e]
    exact hmass a
  · have e : 2 * (L / (2 * (N * Real.sqrt n))) = L / (N * Real.sqrt n) := by ring
    rw [e]
    exact hle t

/-- **Proposition 4.10** (TeX 1223-1236) with explicit parameters:
`η = (mu M ε)⁴` and `n₀ = n0 p ε R̃ L₀ M`. The hypotheses `ε < 1` and
`16 R̃ ≤ L₀` of the statement are not used. -/
theorem refinement_explicit {p ε R L₀ M : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hε : 0 < ε)
    (hR : 1 ≤ R) (hM : 1 ≤ M) {L : ℝ} (hRL : 16 * R ≤ L) (hL : L ≤ L₀) {n N : ℕ}
    (hn : n0 p ε R L₀ M ≤ n) (hN1 : 1 ≤ N) (hN : N ≤ 2 ^ n) {g : ℤ → ℝ}
    (hg : IsL1Density g) (hlip : LogLipschitz (mu M ε ^ 4) g)
    (hmass : ∀ a : ℤ, ∑ t ∈ Finset.Ico a (a + N), g t ≤ R / Real.sqrt n)
    (hle : ∀ t, g t ≤ L / (N * Real.sqrt n))
    (B : Fin ⌊ε * n⌋₊ → Finset ℤ) (hB : ∀ i, Statements.IsIntervalUnion N (B i)) :
    prob (unifBox B)
        (fun X => (p / Real.sqrt 2 + 1 - p) * L / (N * Real.sqrt n)
          < linfNorm (bernAvg p g fun i => (X i : ℤ)))
      ≤ Real.exp (-(M * n)) := by
  have hM0 : 0 ≤ M := by linarith
  have hR0 : 0 < R := by linarith
  have hn1 : 1 ≤ n := (n0_pos p ε R L₀ M).trans hn
  have hp1' : p < 1 := by linarith
  have hL₀ : 0 ≤ L₀ := by linarith
  have hL16 : (16 : ℝ) ≤ L := by linarith
  have hH := hyp_of hp0 hp1 (mu_pos M ε) (mu_le_inv64 hM0 hε) hR0 hRL hn1 hN1 hg hlip
    hmass hle
  have h4 : 4 ≤ ε * n := eps_mul_ge hε hn
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = ⌊ε * n / 2⌋₊ := ⟨_, rfl⟩
  have hm4 : ε * n / 4 ≤ (m : ℝ) := by
    rw [hmdef]
    exact floor_half_ge h4
  have hmK : 2 * m ≤ ⌊ε * n⌋₊ := by
    rw [hmdef]
    exact two_floor_half_le (by linarith)
  have hfb : L₀ * Real.sqrt n < (m : ℝ) / 4 * (p * (1 - p) * mu M ε ^ 6 * R ^ 2) := by
    rw [hmdef]
    exact floor_budget hp0 hp1' hε hR0 hL₀ hn
  have hbud : 2 * (L / (2 * (N * Real.sqrt n))) <
      (m : ℝ) / 2 * dec p (mu M ε) (R / (N * Real.sqrt n)) N := budget hn1 hN1 hL hfb
  have hne : ∀ i, (B i).Nonempty := fun i => intervalUnion_nonempty (hB i) hN1
  have hLaw : IsLaw (unifBox B) := IsLaw.pi fun i => isLaw_unif_of_nonempty (hne i)
  have h1 := prob_no_few_le hH B hB m (by omega) hbud
  have h2 := prob_second_half hH B hB m hmK
  have h3 := first_half_bound hM0 hε hm4 (show m ≤ 2 * ((m + 1) / 2) by omega)
  have h5 := final_bound hM hε hL16 hn1 hN1 hN hm4
  have hev : ∀ X : ∀ i, ↥(B i),
      ((p / Real.sqrt 2 + 1 - p) * L / (N * Real.sqrt n)
        < linfNorm (bernAvg p g fun i => (X i : ℤ))) →
      (¬∃ j, j < m ∧ FewAt p (L / (2 * (N * Real.sqrt n))) (mu M ε) N g (seqOf X) j) ∨
        ((∃ l, l < m ∧ FewAt p (L / (2 * (N * Real.sqrt n))) (mu M ε) N g (seqOf X) l) ∧
          (Real.sqrt 2 * p + 2 * (1 - p)) * (L / (2 * (N * Real.sqrt n)))
            < linfNorm (iter p g (seqOf X) ⌊ε * n⌋₊)) := by
    intro X hX
    have e1 : (fun i : Fin ⌊ε * n⌋₊ => (X i : ℤ)) = fun j : Fin ⌊ε * n⌋₊ => seqOf X j :=
      funext fun i => (seqOf_val X i).symm
    have e2 : bernAvg p g (fun i : Fin ⌊ε * n⌋₊ => (X i : ℤ)) = iter p g (seqOf X) ⌊ε * n⌋₊ :=
      (congrArg (bernAvg p g) e1).trans (bernAvg_eq_iter p g (seqOf X) _)
    rw [e2, threshold_eq] at hX
    by_cases hE : ∃ j, j < m ∧ FewAt p (L / (2 * (N * Real.sqrt n))) (mu M ε) N g (seqOf X) j
    · exact Or.inr ⟨hE, hX⟩
    · exact Or.inl hE
  calc prob (unifBox B)
        (fun X => (p / Real.sqrt 2 + 1 - p) * L / (N * Real.sqrt n)
          < linfNorm (bernAvg p g fun i => (X i : ℤ)))
      ≤ prob (unifBox B) (fun X =>
          (¬∃ j, j < m ∧ FewAt p (L / (2 * (N * Real.sqrt n))) (mu M ε) N g (seqOf X) j) ∨
          ((∃ l, l < m ∧ FewAt p (L / (2 * (N * Real.sqrt n))) (mu M ε) N g (seqOf X) l) ∧
            (Real.sqrt 2 * p + 2 * (1 - p)) * (L / (2 * (N * Real.sqrt n)))
              < linfNorm (iter p g (seqOf X) ⌊ε * n⌋₊))) := prob_mono hLaw.nonneg hev
    _ ≤ prob (unifBox B) (fun X =>
          ¬∃ j, j < m ∧ FewAt p (L / (2 * (N * Real.sqrt n))) (mu M ε) N g (seqOf X) j) +
        prob (unifBox B) (fun X =>
          (∃ l, l < m ∧ FewAt p (L / (2 * (N * Real.sqrt n))) (mu M ε) N g (seqOf X) l) ∧
            (Real.sqrt 2 * p + 2 * (1 - p)) * (L / (2 * (N * Real.sqrt n)))
              < linfNorm (iter p g (seqOf X) ⌊ε * n⌋₊)) := prob_or_le hLaw.nonneg _ _
    _ ≤ Real.exp (-(2 * M * n)) +
        2 ^ m * (1 / (Real.sqrt 2 * (L / (2 * (N * Real.sqrt n))))) * (6 * mu M ε) ^ m :=
        add_le_add (h1.trans h3) h2
    _ ≤ Real.exp (-(M * n)) := h5

/-- **Proposition 4.10** of Tikhomirov, "Singularity of random Bernoulli
matrices", in the form `Statements.refinement`. -/
theorem refinement_holds : Statements.refinement := by
  intro p ε R L₀ M hp0 hp1 hε _ hR _ hM
  have hM0 : 0 ≤ M := by linarith
  refine ⟨n0 p ε R L₀ M, mu M ε ^ 4, pow_pos (mu_pos M ε) 4, mu_pow_four_lt_one hM0 hε, ?_⟩
  intro L hRL hL n N hn hN1 hN g hg hlip hmass hle B hB
  exact refinement_explicit hp0 hp1 hε hR hM hRL hL hn hN1 hN hg hlip hmass hle B hB

end

end Tikhomirov.Refinement
