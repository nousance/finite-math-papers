module

public import Review.ExpansionProof.ProfileActual

@[expose] public section

/-! # Dominant families along sequences of entry laws

Outside the bounded transition windows a single family gives an
asymptotic equivalent. Inside each of the first two windows both
neighboring terms remain, and at log n all marked sizes contribute.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Profile

open Finset Real Filter Topology Asymptotics Core Correction
open scoped Classical

variable {d j s : ℕ} {ρ δ l : ℕ → ℝ} {a b : ℝ}

theorem offset_one (l : ℕ → ℝ) : offset 1 l = fun n : ℕ => l n - log n := by
  funext n
  rw [offset, one_mul]

theorem offset_before (hab : a < b) (hw : offset a l =O[atTop] (fun _ => (1:ℝ))) :
    Tendsto (offset b l) atTop atBot := by
  obtain ⟨C, hc⟩ := isBigO_iff.mp hw
  have ht := (log_nat.const_mul_atTop_of_neg (sub_neg.mpr hab)).atBot_add
    (tendsto_const_nhds (x := C))
  refine tendsto_atBot_mono' atTop ?_ ht
  filter_upwards [hc] with n hn
  rw [norm_one, mul_one, norm_eq_abs] at hn
  unfold offset at hn ⊢
  linarith [(abs_le.mp hn).2]

theorem offset_after (hab : a < b) (hw : offset b l =O[atTop] (fun _ => (1:ℝ))) :
    Tendsto (offset a l) atTop atTop := by
  obtain ⟨C, hc⟩ := isBigO_iff.mp hw
  have ht := (log_nat.const_mul_atTop (sub_pos.mpr hab)).atTop_add
    (tendsto_const_nhds (x := -C))
  refine tendsto_atTop_mono' atTop ?_ ht
  filter_upwards [hc] with n hn
  rw [norm_one, mul_one, norm_eq_abs] at hn
  unfold offset at hn ⊢
  linarith [(abs_le.mp hn).1]

private theorem piece_equivalent (hs : s ∈ sizes d)
    (h : ∀ t ∈ sizes d, t ≠ s → pieceSum d j t ρ δ =o[atTop] pieceSum d j s ρ δ) :
    lastSum d j ρ δ ~[atTop] pieceSum d j s ρ δ := by
  have hh : (fun n => ∑ t ∈ (sizes d).erase s, pieceSum d j t ρ δ n)
      =o[atTop] pieceSum d j s ρ δ :=
    IsLittleO.fun_sum (A := fun t => pieceSum d j t ρ δ)
      fun t ht => h t (mem_erase.mp ht).2 (mem_erase.mp ht).1
  refine (hh.add_isEquivalent IsEquivalent.refl).congr_left (.of_forall fun n => ?_)
  rw [Pi.add_apply, lastSum_eq, sum_erase_add _ _ hs]

namespace Logarithmic

variable (h : Logarithmic ρ δ)
include h

theorem nonnegative (d j : ℕ) :
    ∀ᶠ n in atTop, 0 ≤ largeSum d j ρ δ n ∧ 0 ≤ middleSum d j ρ δ n ∧
      ∀ s ∈ sizes d, 0 ≤ pieceSum d j s ρ δ n := by
  obtain ⟨M, hw⟩ := h.width
  obtain ⟨T, hb⟩ := h.bias
  filter_upwards [h.nonneg, hw, hb, bias_log_uniform (2*d+4) T M 1 zero_lt_one]
    with n hr hl ht hu
  have hp (V : Space (n-j)) (hs : (active V).card ≤ 2*d+4) (hf : fair V = cutoff d) :
      0 ≤ power n (ρ n) (δ n) V :=
    (pow_pos (hu V hs (by rw [hf]; exact cutoff_pos d) _ _ hr hl ht).1 n).le
  refine ⟨sum_nonneg fun V hv => ?_, sum_nonneg fun V hv => ?_,
    fun s hs => sum_nonneg fun V hv => ?_⟩
  · obtain ⟨hv, ha⟩ := Leaders.mem_large.mp hv
    exact hp V ha.le (mem_spanned.mp hv).2.2
  · obtain ⟨hv, ha, _⟩ := Leaders.mem_middle.mp hv
    exact hp V (by omega) (mem_spanned.mp hv).2.2
  · have ha := (Expansion.Window.mem_markedAt.mp hv).2.2.2
    have hs' := (mem_sizes.mp hs).2
    exact hp V (by omega) (Expansion.Window.markedAt_fair hv)

theorem last_high (hd : 0 < d) (j : ℕ)
    (hw : Tendsto (fun n : ℕ => expectedZeros ρ n - log n) atTop atBot) :
    lastSum d j ρ δ ~[atTop] pieceSum d j (2*d+2) ρ δ := by
  refine piece_equivalent (top_mem d) fun t ht hne => ?_
  exact (h.degrees hd j ht (top_mem d) (lt_of_le_of_ne (mem_sizes.mp ht).2 hne)).below.mpr hw

theorem last_low (hd : 0 < d) (j : ℕ)
    (hw : Tendsto (fun n : ℕ => expectedZeros ρ n - log n) atTop atTop) :
    lastSum d j ρ δ ~[atTop] pieceSum d j (d+2) ρ δ := by
  refine piece_equivalent (bottom_mem d) fun t ht hne => ?_
  exact (h.degrees hd j (bottom_mem d) ht (lt_of_le_of_ne (mem_sizes.mp ht).1 hne.symm)).above.mpr hw

theorem before_first (hd : 2 ≤ d) (j : ℕ)
    (hw : Tendsto (offset (2/5) (expectedZeros ρ)) atTop atBot) :
    total d j ρ δ ~[atTop] largeSum d j ρ δ := by
  have hu := (h.first hd j).below.mpr hw
  have hv := (h.second (d := d) (by omega) j).below.mpr
    (tendsto_atBot_mono (fun n => by unfold offset; linarith [log_natCast_nonneg n]) hw)
  exact (IsEquivalent.refl.add_isLittleO hu).add_isLittleO (hv.trans hu)

private theorem large_small (hd : 0 < d) (j : ℕ)
    (hl : d = 1 ∨ Tendsto (offset (2/5) (expectedZeros ρ)) atTop atTop) :
    largeSum d j ρ δ =o[atTop] middleSum d j ρ δ := by
  by_cases h₁ : d = 1
  · subst d
    rw [largeSum_one]
    exact isLittleO_zero _ _
  exact (h.first (d := d) (by omega) j).above.mpr (hl.resolve_left h₁)

theorem between_first_second (hd : 0 < d) (j : ℕ)
    (hl : d = 1 ∨ Tendsto (offset (2/5) (expectedZeros ρ)) atTop atTop)
    (hr : Tendsto (offset (2/3) (expectedZeros ρ)) atTop atBot) :
    total d j ρ δ ~[atTop] middleSum d j ρ δ :=
  ((h.large_small hd j hl).add_isEquivalent IsEquivalent.refl).add_isLittleO
    ((h.second hd j).below.mpr hr)

theorem after_second (hd : 0 < d) (j : ℕ)
    (hw : Tendsto (offset (2/3) (expectedZeros ρ)) atTop atTop) :
    total d j ρ δ ~[atTop] lastSum d j ρ δ := by
  have hu := (h.second hd j).above.mpr hw
  have hl := h.large_small hd j (Or.inr
    (tendsto_atTop_mono (fun n => by unfold offset; linarith [log_natCast_nonneg n]) hw))
  exact ((hl.trans hu).add hu).add_isEquivalent IsEquivalent.refl

theorem between_second_third (hd : 0 < d) (j : ℕ)
    (hl : Tendsto (offset (2/3) (expectedZeros ρ)) atTop atTop)
    (hr : Tendsto (fun n : ℕ => expectedZeros ρ n - log n) atTop atBot) :
    total d j ρ δ ~[atTop] pieceSum d j (2*d+2) ρ δ :=
  (h.after_second hd j hl).trans (h.last_high hd j hr)

theorem after_third (hd : 0 < d) (j : ℕ)
    (hw : Tendsto (fun n : ℕ => expectedZeros ρ n - log n) atTop atTop) :
    total d j ρ δ ~[atTop] pieceSum d j (d+2) ρ δ := by
  have hs : Tendsto (offset (2/3) (expectedZeros ρ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by unfold offset; linarith [log_natCast_nonneg n]) hw
  exact (h.after_second hd j hs).trans (h.last_low hd j hw)

theorem in_first (hd : 2 ≤ d) (j : ℕ)
    (hw : offset (2/5) (expectedZeros ρ) =O[atTop] (fun _ => (1:ℝ))) :
    largeSum d j ρ δ =Θ[atTop] middleSum d j ρ δ ∧
      total d j ρ δ ~[atTop] (largeSum d j ρ δ + middleSum d j ρ δ) := by
  have hv := (h.second (d := d) (by omega) j).below.mpr (offset_before (by norm_num) hw)
  refine ⟨(h.first hd j).within.mpr hw, IsEquivalent.refl.add_isLittleO (hv.trans_isBigO ?_)⟩
  refine IsBigO.of_bound' ?_
  filter_upwards [h.nonnegative d j] with n hn
  rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg hn.2.1,
    abs_of_nonneg (add_nonneg hn.1 hn.2.1)]
  exact le_add_of_nonneg_left hn.1

theorem in_second (hd : 0 < d) (j : ℕ)
    (hw : offset (2/3) (expectedZeros ρ) =O[atTop] (fun _ => (1:ℝ))) :
    middleSum d j ρ δ =Θ[atTop] pieceSum d j (2*d+2) ρ δ ∧
      total d j ρ δ ~[atTop] (middleSum d j ρ δ + pieceSum d j (2*d+2) ρ δ) := by
  have hl := h.large_small hd j (Or.inr (offset_after (by norm_num) hw))
  have hv := h.last_high hd j (by rw [← offset_one]; exact offset_before (by norm_num) hw)
  have he := ((h.second hd j).within.mpr hw).trans hv.isTheta
  refine ⟨he, ?_⟩
  have hs : pieceSum d j (2*d+2) ρ δ =O[atTop] (middleSum d j ρ δ + pieceSum d j (2*d+2) ρ δ) := by
    refine IsBigO.of_bound' ?_
    filter_upwards [h.nonnegative d j] with n hn
    have hv' := hn.2.2 _ (top_mem d)
    rw [Pi.add_apply, norm_eq_abs, norm_eq_abs, abs_of_nonneg hv',
      abs_of_nonneg (add_nonneg hn.2.1 hv')]
    exact le_add_of_nonneg_left hn.2.1
  unfold IsEquivalent at hv ⊢
  refine (((hl.trans_isTheta he).add hv).trans_isBigO hs).congr ?_ (fun _ => rfl)
  intro n
  simp only [Pi.add_apply, Pi.sub_apply, total]
  ring

theorem in_third (hd : 0 < d) (j : ℕ)
    (hw : (fun n : ℕ => expectedZeros ρ n - log n) =O[atTop] (fun _ => (1:ℝ))) :
    total d j ρ δ ~[atTop] lastSum d j ρ δ ∧
      ∀ s ∈ sizes d, pieceSum d j s ρ δ =Θ[atTop] lastSum d j ρ δ := by
  refine ⟨h.after_second hd j (offset_after (b := 1) (by norm_num)
    (by rwa [offset_one])), fun s hs => ?_⟩
  constructor
  · refine IsBigO.of_bound' ?_
    filter_upwards [h.nonnegative d j] with n hn
    rw [lastSum_eq, norm_eq_abs, norm_eq_abs, abs_of_nonneg (hn.2.2 s hs),
      abs_of_nonneg (sum_nonneg hn.2.2)]
    exact single_le_sum hn.2.2 hs
  · rw [show lastSum d j ρ δ = (fun n => ∑ t ∈ sizes d, pieceSum d j t ρ δ n) from
      funext (lastSum_eq d j ρ δ)]
    refine IsBigO.fun_sum (A := fun t => pieceSum d j t ρ δ) fun t ht => ?_
    rcases lt_trichotomy s t with hst | rfl | hts
    · exact ((h.degrees hd j hs ht hst).within.mpr hw).1
    · exact isBigO_refl _ _
    · exact ((h.degrees hd j ht hs hts).within.mpr hw).2

end Logarithmic
end FiniteMath.Boundary.Expansion.Profile
end
