module

public import Review.LawMoreProof.Transport

@[expose] public section

/-! The smoothing lemma, and the first upward crossing. -/

noncomputable section
namespace FiniteMath.LawSteps
open Finset Filter Matrix
open scoped Classical

variable {q : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι]

theorem Quiet.mono {w : ι → ℝ} {x : ι → ℤ_[q]} {A A' : ℝ} {r a b t : ℕ} {v : Vectors q t r a b}
    (h : Quiet w x A' v) (hA : A ≤ A') : Quiet w x A v := fun z hz =>
  (h z hz).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fact.out : q.Prime).one_lt.le)
    (neg_le_neg hA))

theorem smoothing [Nontrivial ι] (w : ι → ℝ) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (x : ι → ℤ_[q])
    (hx : Function.Injective fun s => PadicInt.toZMod (x s)) (r : ℕ) (hr : 1 ≤ r)
    (δ θ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1 / 8) (hθ : 0 < θ) (hθ' : θ < 1) (B : ℝ) (hB : 0 < B) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A ≥ A₀, ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → t ≤ top q w δ r n →
      ∀ (E : Layout n r (long δ r n) (short δ n)) (m : ℕ) (U : Matrix (Fin m) (Fin n) ℤ_[q]),
        prob (fun v : Vectors q t r (long δ r n) (short δ n) =>
          Quiet w x A v ∧ 1 + θ < (q : ℝ) ^ (t * r) * ⨆ l, hit w x δ E v (U l)) ≤ (q : ℝ) ^ (-(B * n)) := by
  have hq : 1 < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hq0 : 0 < (q : ℝ) := by linarith
  have hlog := Real.log_pos hq
  obtain ⟨hh, hh'⟩ := entropy_bounds hw hs hx
  obtain ⟨κ, hk, hkh, hwk⟩ := JSS.Shannon.exists_atom_scale (q := q) hw hs hh
  obtain ⟨T, ρ, hT, hρ, hρ', hev⟩ := JSS.Shannon.exists_smoothing_params (q := q) (B := ⌈B⌉₊) hr
    (Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hB).ne') hδ hδ' hh hh' hk hkh hθ hθ'
  have hA0 : (q : ℝ) ^ (-(-Real.log ρ / Real.log q)) = ρ := by
    rw [neg_div, neg_neg, Real.rpow_def_of_pos hq0, mul_div_cancel₀ _ hlog.ne', Real.exp_log hρ]
  refine ⟨-Real.log ρ / Real.log q, div_pos (neg_pos.2 (Real.log_neg hρ hρ')) hlog, fun A hA => ?_⟩
  filter_upwards [hev] with n hn t _ ht E m U
  have hb := JSS.Shannon.smooth_bound hw hs hx hwk hT hθ (hn t ht)
  rw [prob_eq, ← pr_equiv (JSS.blockVectorEquiv q t r (long δ r n) (short δ n))]
  refine (Smooth.pr_mono fun V hV => ?_).trans (hb.trans ?_)
  · refine JSS.blockExcess_iff_peakMass.mpr ⟨?_, ?_⟩
    · have := quiet_iff w x _ V (hV.1.mono hA)
      rwa [hA0] at this
    · refine hV.2.trans_le ?_
      rw [JSS.card_G, Nat.cast_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases isEmpty_or_nonempty (Fin m) with h | h
      · rw [Real.iSup_of_isEmpty]
        exact JSS.peakMass_nonneg (fun s => (hw s).le) (JSS.truncatedLaw_nonneg hw) x V
      · exact ciSup_le fun l => hit_le hw hs x δ E V (U l)
  · rw [Real.rpow_neg hq0.le, one_div, ← Real.rpow_natCast, Nat.cast_mul]
    refine inv_anti₀ (Real.rpow_pos_of_pos hq0 _) (Real.rpow_le_rpow_of_exponent_le hq.le ?_)
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil B) (Nat.cast_nonneg n)

end FiniteMath.LawSteps
