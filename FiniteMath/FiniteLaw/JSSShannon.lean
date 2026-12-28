module

public import FiniteMath.FiniteLaw.JSSShannonDense
public import FiniteMath.FiniteLaw.JSSRateGap

@[expose] public section

/-!
# Shannon dense residual theorem in natural logarithms

The entropy/cardinality inequalities remove the auxiliary base-q restriction.
The resulting statement is the dense-residual estimate used in the paper's
stronger multiplicative-asymptotic argument, including arbitrary fixed shifts.
-/

noncomputable section
namespace JSS.Shannon
open Finset Filter
open scoped Classical

variable {ι : Type} [Fintype ι] [Nontrivial ι] {q r : ℕ} [Fact q.Prime]
    {w : ι → ℝ} {A : ι → ℤ_[q]}

/-- The entropy dense-residual estimate, uniformly over translations and all
larger short-vector cutoffs. The threshold and eventual width depend on the
fixed law, residue embedding, defect and entropy slack, not on the shifts. -/
theorem dense_product_entropy
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (ha : Function.Injective (fun i => PadicInt.toZMod (A i)))
    {ε : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → ∀ᶠ n : ℕ in atTop,
    ∀ m : ℕ, n ≤ m → m ≤ 2*n → ∀ U : Matrix (Fin m) (Fin n) ℤ_[q],
      (∑ X : Matrix (Fin m) (Fin n) ι, if DenseResidual W r (X.map A + U) then
        ∏ i, ∏ j, w (X i j) else 0) ≤
      Real.exp (-(entropy w - ε) * r * n) := by
  have hq : 1 < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hq0 := zero_lt_one.trans hq
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq
  have hH : 0 < entropy w := RateGap.entropy_pos hpos hsum
  have hcard : Fintype.card ι ≤ q := by
    simpa only [ZMod.card] using Fintype.card_le_of_injective _ ha
  have hHq : entropy w ≤ Real.log (q : ℝ) :=
    (RateGap.entropy_le_log_card hpos hsum).trans
      (Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hcard))
  obtain ⟨t, ht, htH⟩ := exists_between (max_lt hH
    (by linarith : entropy w - ε / 2 < entropy w))
  obtain ⟨ht0, htl⟩ := max_lt_iff.mp ht
  let h := t / Real.log q
  have hh : 0 < h := div_pos ht0 hlogq
  have hh' : h ≤ 1 := (div_le_one hlogq).mpr (htH.le.trans hHq)
  have hlog : h * Real.log q = t := div_mul_cancel₀ _ hlogq.ne'
  have hH' : h * Real.log q < entropy w := by rwa [hlog]
  obtain ⟨δ, hδ, hd⟩ := exists_between (lt_min (by norm_num : (0 : ℝ) < 1/8)
    (show 0 < ε / (6*t) by positivity))
  obtain ⟨hδ', hδt⟩ := lt_min_iff.mp hd
  have hsmall : 3*δ*t < ε/2 := by
    have he := (lt_div_iff₀ (by positivity : 0 < 6*t)).mp hδt
    nlinarith
  have hrate : entropy w - ε ≤ (1-3*δ)*h*Real.log q := by
    rw [mul_assoc, hlog]
    nlinarith
  obtain ⟨W₀, hW⟩ := dense_product_rate hpos hsum ha hδ hδ' hh hh' hH' hr
  refine ⟨W₀, fun W hW₀ => ?_⟩
  filter_upwards [hW W hW₀] with n hn
  intro m hnm hm U
  refine (hn m hnm hm U).trans ?_
  rw [← Real.rpow_mul_natCast hq0.le, ← Real.rpow_mul_natCast hq0.le,
    Real.rpow_def_of_pos hq0]
  apply Real.exp_le_exp.mpr
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg (α := ℝ) r))
    (Nat.cast_nonneg (α := ℝ) n)
  nlinarith only [he]

end JSS.Shannon
