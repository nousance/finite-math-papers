module

public import FiniteMath.FiniteLaw.JSSSparseRate

@[expose] public section

/-!
# Passing from the retained width to the size of the square

The dense bound can start at a different cutoff for each residual
deficiency. A common cutoff and threshold suffice since k is fixed.
-/

noncomputable section
open Filter Finset Matrix Topology
open scoped Classical
namespace JSS

/-- A bounded decrease in width can be absorbed by any strict increase
in the per-dimension base. This includes the case of a zero initial base. -/
lemma sparse_width_loss {δ α : ℝ} (hδ : 0 ≤ δ) (ha : δ < α) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, h ≤ n → n ≤ h + C → δ^h ≤ α^n := by
  obtain ⟨γ,hg,ha'⟩ := exists_between ha
  have hγ := hδ.trans_lt hg
  have hα := hδ.trans_lt ha
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hγ.le hα.le) ((div_lt_one hα).mpr ha')
  filter_upwards [ht.eventually (gt_mem_nhds (pow_pos hγ C))] with n hn
  intro h hle hC
  refine le_trans (pow_le_pow_left₀ hδ hg.le h) ?_
  rcases le_total γ 1 with h1 | h1
  · change (γ / α) ^ n < γ ^ C at hn
    rw [div_pow, div_lt_iff₀ (pow_pos hα n)] at hn
    have hpow := le_trans (pow_le_pow_of_le_one hγ.le h1 hC) hn.le
    rw [pow_add, mul_comm (γ^C)] at hpow
    exact le_of_mul_le_mul_right hpow (pow_pos hγ C)
  · exact le_trans (pow_le_pow_right₀ h1 hle) (pow_le_pow_left₀ hγ.le ha'.le n)

/-- From a dense bound for each fixed positive residual deficiency to
the rank tail of the original square. No relative gap is needed between
the dense base and the sparse base. -/
theorem sparse_rate_of_dense {q k : ℕ} [Fact q.Prime]
    {ι : Type} [Fintype ι] {a : ι → ℤ_[q]} {w : ι → ℝ} {β δ₀ α : ℝ}
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (ha : Function.Injective (fun i => PadicInt.toZMod (a i)))
    (hk : 0 < k) (hβ : 0 ≤ β)
    (hm : (∑ i, w i ^ (k+1)) ≤ β ^ k)
    (hz : (∑ i, if PadicInt.toZMod (a i) = 0 then w i else 0) ≤ β)
    (hb : β ≤ δ₀) (hα : δ₀ < α)
    (hdense : ∀ r : ℕ, 0 < r → r ≤ k → ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W →
      ∀ᶠ h : ℕ in atTop, ∀ m : ℕ, h ≤ m → m ≤ 2*h →
        ∀ U : Matrix (Fin m) (Fin h) ℤ_[q],
          (∑ X : Matrix (Fin m) (Fin h) ι,
            if DenseResidual W r (X.map a + U) then
              ∏ i, ∏ j, w (X i j) else 0) ≤ (δ₀ ^ r) ^ h) :
    ∀ᶠ n : ℕ in atTop, (∑ X : Matrix (Fin n) (Fin n) ι,
      if ((X.map a).map (fun z : ℤ_[q] => (z : ℚ_[q]))).rank + k ≤ n then
        ∏ i, ∏ j, w (X i j) else 0) ≤ (α ^ k) ^ n := by
  let P (r W h : ℕ) : Prop :=
    ∀ m : ℕ, h ≤ m → m ≤ 2*h →
      ∀ U : Matrix (Fin m) (Fin h) ℤ_[q],
        (∑ X : Matrix (Fin m) (Fin h) ι,
          if DenseResidual W r (X.map a + U) then ∏ i, ∏ j, w (X i j) else 0) ≤ (δ₀^r)^h
  have hw : ∀ᶠ W : ℕ in atTop, ∀ r ∈ Finset.Icc 1 k, ∀ᶠ h in atTop, P r W h := by
    apply (eventually_all_finset _).mpr
    intro r hr
    obtain ⟨hr₁,hrk⟩ := mem_Icc.mp hr
    exact eventually_atTop.mpr (hdense r hr₁ hrk)
  obtain ⟨W,hW⟩ := hw.exists
  have hh : ∀ᶠ h in atTop, ∀ r ∈ Finset.Icc 1 k, P r W h :=
    (eventually_all_finset _).mpr hW
  obtain ⟨H,hH⟩ := eventually_atTop.mp hh
  obtain ⟨α₀,hδ,hα'⟩ := exists_between hα
  apply sparse_rate (W := W) hpos hsum ha hk hβ hm hz (hb.trans hδ.le) hα'
  filter_upwards [eventually_ge_atTop (H + pivotBound W k),
    sparse_width_loss (hβ.trans hb) hδ (pivotBound W k)] with n hn hwidth
  intro r hr hrk m h hle hm hmn hsmall U
  have h₁ := hH h (by omega) r (mem_Icc.mpr ⟨hr,hrk⟩) m hle hm U
  refine le_trans h₁ ?_
  rw [← pow_mul, ← pow_mul, Nat.mul_comm r h, Nat.mul_comm r n, pow_mul, pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (hβ.trans hb) h) (hwidth h (hle.trans hmn) hsmall) r

end JSS
