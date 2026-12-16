module

public import FiniteMath.FiniteLaw.JSSBounds
public import FiniteMath.FiniteLaw.JSSSmooth

@[expose] public section

/-!
# Uniform parameters for the weighted graph estimate

Choose the density threshold U once, then the spectral threshold ρ.
Neither depends on the width or the level. The final theorem applies
the finite estimate to any retained first law meeting the cap.
-/

noncomputable section
namespace JSS
open Filter

variable {q r B n i : ℕ} [Fact q.Prime] {δ h θ U ρ : ℝ}

/-- At each fixed desired error rate B, the same cutoffs work at every
precision at most the chosen maximum level, for all large widths. -/
theorem exists_smoothing_params (hr : 1 ≤ r) (hB : 1 ≤ B) (hδ : 0 < δ) (hδ' : δ < 1 / 8)
    (hh : 0 < h) (hh' : h ≤ 1) (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ U ρ : ℝ, 0 < U ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ n : ℕ in atTop, ∀ i ≤ maxLevel δ h r n, SmoothBounds q r B δ h θ U ρ n i := by
  have hq : 1 < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hq' : 2 ≤ (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).two_le
  obtain ⟨d, hd'⟩ := exists_nat_ge (512 * ((B : ℝ) + 2) / (δ * h))
  have hd := (div_le_iff₀ (by positivity)).mp hd'
  have hbudget := Smoothing.eventually_tuple_budget hδ hh hd
  let U := 2 * (q : ℝ) ^ d
  have hU : 2 ≤ U := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hq.le)
  have hUp : 0 < U := by linarith
  obtain ⟨ρ, hρ, hρ', hb⟩ := Smoothing.choose_quiet hU hθ hθ'
  refine ⟨U, ρ, hUp, hρ, hρ', ?_⟩
  filter_upwards [eventually_lengths hδ hδ' r,
    Smoothing.eventually_last_cutoff hq hδ hh hθ hUp, hbudget,
    eventually_ge_atTop B] with n hlen hlast hdj hn
  intro i hi
  refine ⟨Smoothing.first_cutoff hδ hδ' hh hr hU hlen.2 hi, hlast, ?_⟩
  rw [card_G, Nat.cast_pow]
  exact Smoothing.combine_tails hq' (hB.trans hn) (level_mul_le_width hδ hδ' hh hh' hr hi)
    hdj rfl hθ hb

/-- Numerical smoothing conditions imply the prescribed graph exception.
The first mass can be any subprobability meeting its individual cap. -/
theorem SmoothBounds.graph_tail {ι : Type} [Fintype ι] {w : ι → ℝ} {a : ι → ℤ_[q]}
    {μ : (Fin (firstLen δ r n) → ι) → ℝ} (p : SmoothBounds q r B δ h θ U ρ n i)
    (hpos : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1)
    (ha : Function.Injective (fun x => PadicInt.toZMod (a x)))
    (hμ : ∀ x, 0 ≤ μ x) (hM : ∀ x, μ x ≤ firstCap q δ h (firstLen δ r n))
    (hmass : ∑ x, μ x ≤ 1)
    (hN : ∀ x : Fin (midLen δ n) → ι, maskWeight w x ≤ lastCap q h (midLen δ n))
    (hU : 0 < U) (hθ : 0 < θ) :
    pr (fun V : Smooth.Blocks (G q i r) (firstLen δ r n) (midLen δ n) =>
      Quiet w a ρ V.2.1 ∧ 1 + θ < Fintype.card (G q i r) * peakMass w a μ V) ≤
      1 / (q : ℝ) ^ (B * n) :=
  (peakMass_tail hpos hsum ha hμ hM hmass hN hU hθ p.first p.last ρ).trans p.tail

end JSS
