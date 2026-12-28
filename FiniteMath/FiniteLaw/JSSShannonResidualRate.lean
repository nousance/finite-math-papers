module

public import FiniteMath.FiniteLaw.JSSShannonResidual
public import FiniteMath.FiniteLaw.JSSSparseWidth

@[expose] public section

/-!
# An exponential off-event bound from the terminal subspace gap

Shannon typicality controls every positive residual deficiency. The finite
subspace gap is needed only when all k missing dimensions have already been
paid for by the exposed rows or columns.
-/

noncomputable section
namespace JSS.Shannon.Residual
open Finset Filter Matrix JSS.Sparse
open scoped Classical Topology

variable {q k n : ℕ} [Fact q.Prime]
    {ι : Type} [Fintype ι] [Nontrivial ι] {w : ι → ℝ} {a : ι → ℤ_[q]}

/-- Convert the Shannon theorem to the bounded-width rectangles produced by
sparse elimination, uniformly over every residual deficiency up to k. -/
theorem exists_dense_bound {α : ℝ}
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (ha : Function.Injective (fun i => PadicInt.toZMod (a i)))
    (hα : Real.exp (-entropy w) < α) :
    ∃ W : ℕ, ∀ᶠ n : ℕ in atTop,
      DenseBound w a W k n (fun r n => (α ^ r) ^ n) := by
  obtain ⟨δ₀, hδ₀, hδα⟩ := exists_between hα
  have hδpos : 0 < δ₀ := (Real.exp_pos _).trans hδ₀
  let ε := entropy w + Real.log δ₀
  have hε : 0 < ε := by
    have hl := Real.strictMonoOn_log (Real.exp_pos _) hδpos hδ₀
    rw [Real.log_exp] at hl
    dsimp [ε]
    linarith
  have hδexp : Real.exp (-(entropy w - ε)) = δ₀ := by
    have he : -(entropy w - ε) = Real.log δ₀ := by dsimp [ε]; ring
    rw [he, Real.exp_log hδpos]
  let P (r W h : ℕ) : Prop :=
    ∀ m : ℕ, h ≤ m → m ≤ 2*h →
      ∀ U : Matrix (Fin m) (Fin h) ℤ_[q],
        (∑ X : Matrix (Fin m) (Fin h) ι,
          if DenseResidual W r (X.map a + U) then ∏ i, ∏ j, w (X i j) else 0) ≤ (δ₀^r)^h
  have hd (r : ℕ) (hr : 0 < r) : ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W →
      ∀ᶠ h in atTop, P r W h := by
    obtain ⟨W₀, hW⟩ := dense_product_entropy hpos hsum ha hε hr
    refine ⟨W₀, fun W hW₀ => ?_⟩
    filter_upwards [hW W hW₀] with h hh
    intro m hhm hm U
    rw [← hδexp, ← Real.exp_mul_natCast, ← Real.exp_mul_natCast]
    exact hh m hhm hm U
  have hw : ∀ᶠ W : ℕ in atTop, ∀ r ∈ Icc 1 k, ∀ᶠ h in atTop, P r W h := by
    apply (eventually_all_finset _).mpr
    intro r hr
    exact eventually_atTop.mpr (hd r (mem_Icc.mp hr).1)
  obtain ⟨W, hW⟩ := hw.exists
  have hh : ∀ᶠ h in atTop, ∀ r ∈ Icc 1 k, P r W h :=
    (eventually_all_finset _).mpr hW
  obtain ⟨H, hH⟩ := eventually_atTop.mp hh
  refine ⟨W, ?_⟩
  filter_upwards [eventually_ge_atTop (H + pivotBound W k),
    eventually_ge_atTop (2 * pivotBound W k),
    sparse_width_loss hδpos.le hδα (pivotBound W k)] with n hn hbig hwidth
  have htall : ∀ r : ℕ, 0 < r → r ≤ k →
      ∀ m h : ℕ, h ≤ m → m ≤ 2*h → m ≤ n → n ≤ h + pivotBound W k →
        ∀ U : Matrix (Fin m) (Fin h) ℤ_[q],
          (∑ X : Matrix (Fin m) (Fin h) ι,
            if DenseResidual W r (X.map a + U) then ∏ i, ∏ j, w (X i j) else 0) ≤
              (α^r)^n := by
    intro r hr hrk m h hle hm hmn hsmall U
    refine (hH h (by omega) r (mem_Icc.mpr ⟨hr, hrk⟩) m hle hm U).trans ?_
    rw [← pow_mul, ← pow_mul, Nat.mul_comm r h, Nat.mul_comm r n, pow_mul, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hδpos.le h) (hwidth h (hle.trans hmn) hsmall) r
  intro r hr hrk m h hm hh hm' hh' U
  rw [mass_eq]
  exact denseInput_of_tall hbig (fun r n => (α^r)^n) htall r hr hrk m h hm hh hm' hh' U

omit [Fintype ι] [Nontrivial ι] [Fact q.Prime] in
theorem residual_base_le {β α : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    {d k : ℕ} (hd : d < k) : β^d * α^(k-d) ≤ β^(k-1) * α := by
  have he : k-d = (k-d-1)+1 := by omega
  rw [he, pow_succ]
  calc
    _ ≤ β^d * (β^(k-d-1) * α) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hα hαβ _) hα) (pow_nonneg (hα.trans hαβ) _)
    _ = _ := by
      rw [← mul_assoc, ← pow_add]
      congr 2
      omega

omit [Fintype ι] [Nontrivial ι] [Fact q.Prime] in
theorem cost_le {τ β α : ℝ} (hτ : 0 ≤ τ) (hα : 0 ≤ α) (hαβ : α ≤ β) (k n : ℕ) :
    cost τ β k n (fun r n => (α^r)^n) ≤
      ((k : ℝ)+1) * (max τ (β^(k-1)*α))^n := by
  have hterm (d : ℕ) (hd : d ∈ range k) :
      (β^d)^n * (α^(k-d))^n ≤ (max τ (β^(k-1)*α))^n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg (hα.trans hαβ) _)
      (pow_nonneg hα _)) ((residual_base_le hα hαβ (mem_range.mp hd)).trans
      (le_max_right _ _)) n
  unfold cost
  refine (add_le_add (pow_le_pow_left₀ hτ (le_max_left τ (β^(k-1)*α)) n)
    (sum_le_card_nsmul _ _ _ hterm)).trans_eq ?_
  rw [card_range, nsmul_eq_mul]
  ring

/-- Conditional completion of the off-dominant exponential estimate.
`hgap` is only a bounded-dimensional, single-column subspace assertion;
`hforce` is only the deterministic meaning of its exceptional spaces. -/
theorem off_event_exponential {β : ℝ} {Good : ExceptionalFamily q}
    {D : ∀ n : ℕ, Square n ι → Prop}
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (ha : Function.Injective (fun i => PadicInt.toZMod (a i)))
    (hk : 0 < k) (hβ : 0 < β)
    (hβH : Real.exp (-entropy w) < β)
    (hp : SpaceBound w (fun i => PadicInt.toZMod (a i)) β k)
    (hgap : ∀ C : ℕ, ∃ τ : ℝ, 0 ≤ τ ∧ τ < β^k ∧
      SpaceGap w (fun i => PadicInt.toZMod (a i)) k C τ Good)
    (hforce : ∀ n, ForcesEvent (fun i => PadicInt.toZMod (a i)) Good (D n))
    (hDt : ∀ n X, D n Xᵀ ↔ D n X) :
    ∃ T : ℝ, 0 < T ∧ T < β^k ∧ ∀ᶠ n : ℕ in atTop,
      mass w (fun X : Square n ι =>
        ((X.map a).map (fun z : ℤ_[q] => (z : ℚ_[q]))).rank + k ≤ n ∧ ¬D n X) ≤ T^n := by
  obtain ⟨α, hαH, hαβ⟩ := exists_between hβH
  have hα : 0 < α := (Real.exp_pos _).trans hαH
  obtain ⟨W, hdense⟩ := exists_dense_bound (k := k) hpos hsum ha hαH
  obtain ⟨τ, hτ, hτβ, hgap'⟩ := hgap (pivotBound W k)
  have hres : β^(k-1)*α < β^k := by
    have he : k = (k-1)+1 := by omega
    conv_rhs => rw [he, pow_succ]
    exact mul_lt_mul_of_pos_left hαβ (pow_pos hβ _)
  let s := max τ (β^(k-1)*α)
  have hs : 0 ≤ s := hτ.trans (le_max_left _ _)
  have hsβ : s < β^k := max_lt hτβ hres
  obtain ⟨T, hsT, hTβ⟩ := exists_between hsβ
  have habs := polynomial_absorption hs hsT
    (C := (sparseFactor q W k : ℝ) * ((k : ℝ)+1)) (by positivity) (4*pivotBound W k)
  refine ⟨T, hs.trans_lt hsT, hTβ, ?_⟩
  filter_upwards [hdense, habs] with n hd ha'
  refine (reduction_off hpos hsum hβ.le hτ hp hgap' (hforce n) (hDt n)
    (fun r => pow_nonneg (pow_nonneg hα.le r) n) hd).trans ?_
  refine (mul_le_mul_of_nonneg_left (cost_le hτ hα.le hαβ.le k n) (by positivity)).trans ?_
  convert ha' using 1
  dsimp [s]
  ring

end JSS.Shannon.Residual
