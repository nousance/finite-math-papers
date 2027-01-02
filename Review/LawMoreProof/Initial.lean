module

public import Review.LawMoreProof.Transport

@[expose] public section

/-! The bound for the largest probability of a sum over the first block. -/

noncomputable section
namespace FiniteMath.LawSteps
open Finset Filter Matrix
open scoped Classical

variable {q : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι]

theorem initial_height [Nontrivial ι] (w : ι → ℝ) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (x : ι → ℤ_[q])
    (hx : Function.Injective fun s => PadicInt.toZMod (x s)) (r : ℕ) (hr : 1 ≤ r)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1 / 8) (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → t ≤ top q w δ r n →
      prob (fun v : Fin (long δ r n) → G q t r => ∃ z, (q : ℝ) ^ C < (q : ℝ) ^ (t * r) *
        ∑ s : Fin (long δ r n) → ι, if Typical q w δ s ∧ ∑ i, PadicInt.toZModPow t (x (s i)) • v i = z
          then ∏ i, w (s i) else 0) ≤
      (q : ℝ) ^ (t * r) * (2 * (q : ℝ) ^ (-C)) ^ ⌊-(Real.log (⨆ s, w s) / Real.log q) * short δ n / 4⌋₊ := by
  have hq : 1 < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hq2 : 2 ≤ (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).two_le
  have hq0 : 0 < (q : ℝ) := by linarith
  have hlog := Real.log_pos hq
  obtain ⟨hh, hh'⟩ := entropy_bounds hw hs hx
  set h := entropy q w with hh0
  set κ := -(Real.log (⨆ s, w s) / Real.log q) with hκ
  have hmax (s : ι) : w s ≤ ⨆ s, w s := le_ciSup (Set.finite_range w).bddAbove s
  have hmax0 : 0 < ⨆ s, w s := (hw (Classical.arbitrary ι)).trans_le (hmax _)
  have hκh : κ ≤ h := by
    rw [hκ, hh0, entropy, ← neg_div]
    refine div_le_div_of_nonneg_right (neg_le_neg ?_) hlog.le
    calc ∑ s, w s * Real.log (w s) ≤ ∑ s, w s * Real.log (⨆ s, w s) :=
          sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (Real.log_le_log (hw s) (hmax s)) (hw s).le
      _ = _ := by rw [← sum_mul, hs, one_mul]
  filter_upwards [JSS.eventually_lengths hδ hδ' r] with n hlen t _ ht
  set a := long δ r n with ha
  have ha1 : (n : ℝ) - δ * n / 4 ≤ a := hlen.2
  have hgt : ((t * r : ℕ) : ℝ) ≤ (1 - δ) * h * n := JSS.level_mul_le hδ' hh hr ht
  set j := ⌊κ * short δ n / 4⌋₊ with hj
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hb : (short δ n : ℝ) ≤ δ * n / 16 := JSS.midLen_le hδ n
  have hjle : (j : ℝ) ≤ h * (δ * n / 16) / 4 := by
    rcases le_or_gt 0 κ with hk | hk
    · refine (Nat.floor_le (by positivity)).trans ?_
      gcongr
    · rw [hj, Nat.floor_of_nonpos (by nlinarith [Nat.cast_nonneg (α := ℝ) (short δ n)]), Nat.cast_zero]
      positivity
  set g : ℝ := (q : ℝ) ^ (t * r) with hg
  have hg0 : 0 < g := by positivity
  have hsize : 2 * (q : ℝ) ^ j * JSS.firstCap q δ h a ≤ (q : ℝ) ^ C / g := by
    rw [le_div_iff₀ hg0, hg, JSS.firstCap, ← Real.rpow_natCast, ← Real.rpow_natCast, mul_assoc, mul_assoc,
      ← Real.rpow_add hq0, ← Real.rpow_add hq0]
    have h1 : (j : ℝ) + (-((1 - δ / 4) * h * a) + ((t * r : ℕ) : ℝ)) ≤ 0 := by
      have e1 : (1 - δ / 4) * h * ((n : ℝ) - δ * n / 4) ≤ (1 - δ / 4) * h * a :=
        mul_le_mul_of_nonneg_left ha1 (mul_nonneg (by linarith) hh.le)
      have e2 : 0 ≤ h * n * δ := by positivity
      have e3 : 0 ≤ h * n * δ ^ 2 := by positivity
      nlinarith
    calc 2 * (q : ℝ) ^ ((j : ℝ) + (-((1 - δ / 4) * h * a) + ((t * r : ℕ) : ℝ))) ≤ 2 * 1 := by
          gcongr
          exact Real.rpow_le_one_of_one_le_of_nonpos hq.le h1
      _ ≤ (q : ℝ) ^ (1 : ℝ) := by rw [mul_one, Real.rpow_one]; exact hq2
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq.le hC
  have hC0 : 0 < (q : ℝ) ^ C := Real.rpow_pos_of_pos hq0 C
  have hcardG : (Fintype.card (G q t r) : ℝ) = g := by rw [JSS.card_G, Nat.cast_pow]
  rw [prob_eq]
  have hpt (z : G q t r) : Smooth.pr (fun v : Fin a → G q t r => (q : ℝ) ^ C < g *
      ∑ s : Fin a → ι, if Typical q w δ s ∧ ∑ i, PadicInt.toZModPow t (x (s i)) • v i = z
        then ∏ i, w (s i) else 0) ≤ (2 * (q : ℝ) ^ (-C)) ^ j := by
    have hm := JSS.mask_tail_le hx (JSS.truncatedLaw_nonneg hw) (JSS.truncatedLaw_le_cap w q δ h)
      (JSS.truncatedLaw_mass_le hw hs q δ h a) (fun y : G q t r => y = z) (div_pos hC0 hg0) hsize
    refine le_trans (Smooth.pr_mono fun v hv => ?_) (hm.trans (le_of_eq ?_))
    · rw [div_le_iff₀ hg0, mul_comm]
      refine hv.le.trans (le_of_eq ?_)
      rw [hitMass_eq]
      congr 1
      refine sum_congr rfl fun s _ => ?_
      rw [maskSum_eq]
      by_cases h1 : Typical q w δ s
      · have h1' : JSS.firstTypical w q δ h s := h1
        by_cases h2 : ∑ i, PadicInt.toZModPow t (x (s i)) • v i = z
        · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h2, JSS.truncatedLaw, ite_eq_left h1']
          rfl
        · rw [ite_eq_right fun h => h2 h.2, ite_eq_right h2]
      · have h1' : ¬JSS.firstTypical w q δ h s := h1
        rw [ite_eq_right fun h => h1 h.1, JSS.truncatedLaw, ite_eq_right h1', ite_self]
    · rw [Smooth.pr_singleton, hcardG, Real.rpow_neg hq0.le]
      congr 1
      field_simp
  have hu := Smooth.pr_union _ hpt
  rw [hcardG] at hu
  exact hu

end FiniteMath.LawSteps
