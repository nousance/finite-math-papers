module

public import Review.BlocksNearProof.Contra
public import Review.BlocksNearProof.Sequence

set_option linter.unusedSectionVars false
@[expose] public section

/-! # The limit of a violating sequence -/

noncomputable section
open Finset MeasureTheory Filter Topology
open scoped Classical
namespace ChangingBlocks
namespace Near
namespace Viol

variable {ι : Type*} [Fintype ι] {b h n : ℕ} (V : Viol ι b h n)

/-- A moment outside a block is at most the distance for this block. -/
theorem moment_outside {μ ν : Measure (ι → ℝ)} (hμ : isLaw μ) (hν : isLaw ν) {m : ι → ℕ}
    (hm : ∑ i, m i ≤ n) {B : Finset ι} (hB : B.card = b) (z : ∀ i ∈ B, m i = 0) :
    |moment μ ν m| ≤ worst pooled b n μ ν := by
  obtain ⟨x, hx⟩ := exists_count (∑ i, m i) m rfl
  have h1 := read_event (μ := μ) (ν := ν) B x
  have e : (fun p : ι → ℝ => mon (count x) (spread B p)) = mon m := by
    funext p
    rw [hx]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ B
    · rw [z i hi, pow_zero, pow_zero]
    · simp only [spread, ite_eq_right hi]
  rw [e] at h1
  exact h1.trans ((distance_le_worst pooled hB _).trans (worst_mono pooled_drops hμ hν b hm))

theorem L_vis (m : ι →₀ ℕ) (hm : ∑ i, m i ≤ n) (hB : ∃ B : Finset ι, B.card = b ∧ ∀ i ∈ B, m i = 0) :
    V.L (MvPolynomial.monomial m 1) = 0 := by
  obtain ⟨B, cB, z⟩ := hB
  have lim : Tendsto (fun j : ℕ => 2 * (1 / ((j:ℝ) + 1))) (hyperfilter ℕ) (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    rw [mul_zero] at this
    exact this.mono_left Nat.hyperfilter_le_atTop
  refine tendsto_nhds_unique (V.L_mono hm) (squeeze_zero_norm (fun j => ?_) lim)
  rw [Real.norm_eq_abs]
  have u := V.l_unit j m hm
  have w : (j:ℝ) * |V.l j (MvPolynomial.monomial m 1)| ≤ 1 := by
    rw [l_mono, abs_div, abs_of_pos (V.T_pos j), ← mul_div_assoc, div_le_one (V.T_pos j)]
    refine le_trans ?_ (V.big j).le
    exact mul_le_mul_of_nonneg_left (moment_outside (V.hμ j) (V.hν j) hm cB z) (Nat.cast_nonneg j)
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  linarith

theorem L_sum (f : MvPolynomial ι ℝ) (hf : f ∈ Low n) :
    V.L ((∑ i, MvPolynomial.X i - 1) * f) = 0 := by
  have low : (∑ i, MvPolynomial.X i - 1) * f ∈ Low (n+1) := by
    have : (∑ i, MvPolynomial.X i - 1 : MvPolynomial ι ℝ) ∈ Low (1+1) :=
      Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ => Hom_low 1 (X_hom i))
        (Low_mono (by omega) (Hom_low 0 one_hom))
    have := Low_mul' this hf
    rwa [add_comm] at this
  refine tendsto_nhds_unique (V.L_const low) (tendsto_const_nhds.congr fun j => ?_)
  symm
  change gap _ _ _ / _ = 0
  have : gap (V.μ j) (V.ν j) (fun p => MvPolynomial.eval p ((∑ i, MvPolynomial.X i - 1) * f)) =
      gap (V.μ j) (V.ν j) (fun p => 0 * MvPolynomial.eval p f) := by
    refine gap_congr (V.hμ j) (V.hν j) fun p hp => ?_
    rw [map_mul, map_sub, map_sum, map_one]
    simp only [MvPolynomial.eval_X]
    rw [hp.2, sub_self]
  rw [this, gap_mul, zero_mul, zero_div]

theorem L_cs (f : MvPolynomial ι ℝ) (hf : f ∈ V.E) (g : MvPolynomial ι ℝ) (hg : g ∈ V.E) (t : ℕ)
    (hh : 1 ≤ h) (hn : 2*h-2+t ≤ n) (q : MvPolynomial ι ℝ) (hq : q ∈ Low (t+1))
    (z : V.L (f*f) = 0) : V.L (f*g*q) = 0 := by
  obtain ⟨f1, F, F1, F2, F3⟩ := hf
  obtain ⟨g1, G, G1, G2, G3⟩ := hg
  have two : ∀ {p r : MvPolynomial ι ℝ}, p ∈ Low h → r ∈ Low h → p * r ∈ Low (2*h-1) := by
    intro p r hp hr
    have : r ∈ Low ((h-1)+1) := by rwa [Nat.sub_add_cancel hh]
    exact Low_mono (by omega) (Low_mul hp this)
  have three : ∀ {p r : MvPolynomial ι ℝ}, p ∈ Low h → r ∈ Low h → p * r * q ∈ Low (n+1) := by
    intro p r hp hr
    exact Low_mono (by omega) (Low_mul (two hp hr) hq)
  have up : (Low (2*h-1) : Submodule ℝ (MvPolynomial ι ℝ)) ≤ Low (n+1) := Low_mono (by omega)
  have h1 := V.L_lim (fun j => up (two (F1 j) (F1 j))) (up (two f1 f1)) (conv_mul F3 F3)
  have h2 := V.L_lim (fun j => up (two (G1 j) (G1 j))) (up (two g1 g1)) (conv_mul G3 G3)
  have h3 := V.L_lim (fun j => three (F1 j) (G1 j)) (three f1 g1)
    (conv_mul (conv_mul F3 G3) (conv_const q))
  rw [z] at h1
  have le : ∀ s : ℝ, 0 < s → |V.L (f*g*q)| ≤ nrm q * (s * |(0:ℝ)| + s⁻¹ * |V.L (g*g)|) := fun s hs =>
    le_of_tendsto_of_tendsto' h3.abs (((h1.abs.const_mul s).add (h2.abs.const_mul s⁻¹)).const_mul (nrm q))
      fun j => V.l_amgm j (F2 j) (G2 j) hs
  by_contra ne
  have x0 := abs_pos.mpr ne
  set x := |V.L (f*g*q)|
  set A := nrm q * |V.L (g*g)| with hA
  have A0 : 0 ≤ A := mul_nonneg (nrm_nonneg q) (abs_nonneg _)
  have := le ((A+1)/x) (by positivity)
  rw [abs_zero, mul_zero, zero_add, inv_div, mul_left_comm, ← hA, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)] at this
  nlinarith

theorem L_nz : ∃ m : ι →₀ ℕ, ∑ i, m i ≤ n ∧ V.L (MvPolynomial.monomial m 1) ≠ 0 := by
  by_contra all
  push Not at all
  set c : ℝ := ((Fintype.card ι : ℝ) ^ n + 1)⁻¹ with hc
  have c0 : 0 < c := by positivity
  have ev : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), ∀ a ∈ upTo ι n,
      |V.l j (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a) 1)| < c := by
    refine (Filter.eventually_all_finset _).mpr fun a ha => ?_
    have := (V.L_mono (m := Finsupp.equivFunOnFinite.symm a) (mem_upTo.mp ha)).abs
    rw [all _ (mem_upTo.mp ha), abs_zero] at this
    exact this.eventually (gt_mem_nhds c0)
  obtain ⟨j, hj⟩ := ev.exists
  have T0 := V.T_pos j
  have h1 := total_le (μ := V.μ j) (ν := V.ν j) (n := n) (K := c * V.T j) fun a ha => by
    have := hj a (mem_upTo.mpr ha.le)
    rw [l_mono, abs_div, abs_of_pos T0, div_lt_iff₀ T0] at this
    exact this.le
  have h2 : 2 * V.T j = total (V.μ j) (V.ν j) n := distance_kept (V.hμ j) (V.hν j) ∅ n
  have h3 : (Fintype.card ι : ℝ) ^ n * c ≤ 1 := by
    rw [hc, ← div_eq_mul_inv, div_le_one (by positivity)]; linarith
  nlinarith

theorem proper_false (hh : 2 ≤ h) (hb : 2 ≤ b) (hn : n = 2*h-2 ∨ n = 2*h-1)
    (small : b + 2 ≤ Fintype.card ι ∨ (Fintype.card ι = 3 ∧ b = 2 ∧ h = 2))
    (pr : ∃ q ∈ Hom (h-1), ¬ ∃ f ∈ V.E, f - q ∈ Low (h-1)) : False :=
  Limit.false_of (b := b) (h := h) (n := n)
    { L := V.L
      E := V.E
      deg := fun _ hf => hf.1
      vis := V.L_vis
      sum := V.L_sum
      cs := fun f hf g hg t _ hn q hq z => V.L_cs f hf g hg t (by omega) hn q hq z
      mul := fun i f hf low => V.E_mul (by omega) i hf low
      dim := V.E_dim
      sumE := V.E_sum hh
      nz := V.L_nz
      proper := pr } hh hb hn small

end Viol
end Near
end ChangingBlocks
