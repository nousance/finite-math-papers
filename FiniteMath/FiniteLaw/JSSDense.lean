module

public import FiniteMath.FiniteLaw.JSSLayoutCover
public import FiniteMath.FiniteLaw.JSSLightCost
public import FiniteMath.FiniteLaw.JSSAbsorb
public import FiniteMath.FiniteLaw.JSSTruncationTuning
public import FiniteMath.FiniteLaw.JSSSparseWidth

@[expose] public section

/-!
# A dense rectangle with translated finite-alphabet entries

The sparsity cutoff W is fixed before taking the width to infinity.
The height lies between one and two times the width. All deterministic
translations are allowed, with the same cutoff and the same starting width.
-/

namespace JSS
open Filter
open scoped Classical
noncomputable section

variable {q k r : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι] [Nontrivial ι]
  {w : ι → ℝ} {A : ι → ℤ_[q]} {h δ : ℝ}

theorem dense_product_rate
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (ha : Function.Injective (fun i => PadicInt.toZMod (A i)))
    (hk : 0 < k) (hm : (∑ i, w i ^ (k+1)) ≤ ((q:ℝ)^(-h))^k)
    (hδ : 0 < δ) (hδ' : δ < 1/8) (hh : 0 < h) (hh' : h ≤ 1)
    (hr : 0 < r) (hrk : r ≤ k) :
    ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → ∀ᶠ n : ℕ in atTop,
    ∀ m : ℕ, n ≤ m → m ≤ 2*n → ∀ U : Matrix (Fin m) (Fin n) ℤ_[q],
      (∑ X : Matrix (Fin m) (Fin n) ι, if DenseResidual W r (X.map A + U) then
        ∏ i, ∏ j, w (X i j) else 0) ≤
      (((q:ℝ)^(-(1-3*δ)*h)) ^ r) ^ n := by
  have hq : 1 < (q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hq0 : 0 < (q:ℝ) := zero_lt_one.trans hq
  have hcap : 1 < (q:ℝ)^(δ*h/4) := Real.one_lt_rpow hq (by positivity)
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min (show (1:ℝ) < 2 by norm_num) hcap)
  obtain ⟨hc₂,hcq⟩ := lt_min_iff.mp hc'
  let θ := c - 1
  have hθ : 0 < θ := sub_pos.mpr hc
  have hθ' : θ < 1 := by dsimp [θ]; linarith
  have hθq : 1+θ ≤ (q:ℝ)^(δ*h/4) := by dsimp [θ]; linarith
  obtain ⟨R,_,hR⟩ := exists_exception_count k hδ hh
  obtain ⟨ρ,_,_,L,H₀,H₁,hL,htune⟩ :=
    exists_truncation_tuning (B := 20*(k+R+1)) hpos hsum ha hk hm hr
      (by omega) hδ hδ' hh hh' hθ hθ'
  refine ⟨R+r+H₀, fun W hW => ?_⟩
  filter_upwards [htune, light_cost_eventually q k hδ hh, eventually_ge_atTop 1,
    eventually_absorb (q:=q) hr hrk hδ hδ' hh hh' hR (r+H₀*q^(L*r))]
      with n ht hl hn ha'
  intro m hnm hm' U
  have hlight := hl r m hr hrk hm' (1+θ) (by positivity) hθq
  rw [← Real.rpow_mul_natCast hq0.le]
  exact (dense_layout_cover hpos hsum U ht hL (by omega) (by omega)
    hn hnm hm' hrk hθ hθ'.le hlight).trans (ha' m hm')

/-- The rate parameter h can be chosen from a single kth collision bound.
The same estimate absorbs shorter residual widths and the sparse events. -/
theorem padic_product_rate
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (ha : Function.Injective (fun i => PadicInt.toZMod (A i)))
    (hk : 0 < k) (hm : (∑ i, w i ^ (k+1)) ≤ ((q:ℝ)^(-h))^k)
    (hz : (∑ i, if PadicInt.toZMod (A i) = 0 then w i else 0) ≤ (q:ℝ)^(-h))
    (hδ : 0 < δ) (hδ' : δ < 1/8) (hh : 0 < h) (hh' : h ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      (∑ X : Matrix (Fin n) (Fin n) ι,
        if ((X.map A).map (fun z : ℤ_[q] => (z : ℚ_[q]))).rank + k ≤ n then
          ∏ i, ∏ j, w (X i j) else 0) ≤ (((q:ℝ)^(-(1-4*δ)*h))^k)^n := by
  have hq : 1 < (q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hq0 : 0 < (q:ℝ) := zero_lt_one.trans hq
  have h₀ : (q:ℝ)^(-h) ≤ (q:ℝ)^(-(1-3*δ)*h) :=
    Real.rpow_le_rpow_of_exponent_le hq.le (by nlinarith [mul_pos hδ hh])
  have h₁ : (q:ℝ)^(-(1-3*δ)*h) < (q:ℝ)^(-(1-4*δ)*h) :=
    Real.rpow_lt_rpow_of_exponent_lt hq (by nlinarith [mul_pos hδ hh])
  exact sparse_rate_of_dense hpos hsum ha hk (by positivity) hm hz h₀ h₁
    (fun _ => dense_product_rate hpos hsum ha hk hm hδ hδ' hh hh')

end
end JSS
