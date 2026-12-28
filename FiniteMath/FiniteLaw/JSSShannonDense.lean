module

public import FiniteMath.FiniteLaw.JSSShannonTuning
public import FiniteMath.FiniteLaw.JSSDense

@[expose] public section

/-!
# The dense residual bound at a Shannon entropy rate

This reuses the established graph covering, charged-graph counting and
exceptional-row elimination. The distributional inputs are positive normalized
weights, an injective residue map and a strictly subentropy target rate.
The number of exceptional rows is chosen after the Shannon tail exponent.
-/

noncomputable section
namespace JSS.Shannon
open Finset Filter
open scoped Classical

variable {ι : Type} [Fintype ι] {q r m n R J L W : ℕ} [Fact q.Prime]
    {w : ι → ℝ} {A : ι → ℤ_[q]} {δ h θ ρ ν : ℝ}

private theorem light_exception_sum_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (∑ ℓ ∈ range R, (m : ℝ)^ℓ * u) ≤ R*((m:ℝ)+1)^R*v := by
  calc
    _ ≤ ∑ _ ∈ range R, ((m:ℝ)+1)^R*v := by
      apply sum_le_sum
      intro ℓ hℓ
      have hm : (m:ℝ)^ℓ ≤ ((m:ℝ)+1)^R :=
        (pow_le_pow_left₀ (Nat.cast_nonneg m) (le_add_of_nonneg_right zero_le_one) ℓ).trans
          (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg m)) (mem_range.mp hℓ).le)
      exact mul_le_mul hm huv hu (by positivity)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]

/-- The generic layout calculation pays the Shannon exceptional-row cost. -/
theorem dense_layout_cover {H₀ H₁ : ℕ}
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (s : Matrix (Fin m) (Fin n) ℤ_[q])
    (H : TruncationAt w A r (20*(r+R+1)) L H₀ H₁ δ h θ ρ ν n)
    (hL : 0 < L) (hRW : R ≤ W+1) (hw : r+H₀ ≤ W)
    (hn : 0 < n) (hm : n ≤ m) (hm' : m ≤ 2*n)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hlight : (1+θ)^m / (Fintype.card (G q (maxLevel δ h r n) r) : ℝ)^r ≤
        (q:ℝ)^(-(1-2*δ)*h*r*n)) :
    (∑ X : Matrix (Fin m) (Fin n) ι, if DenseResidual W r (X.map A + s) then
        ∏ i, ∏ j, w (X i j) else 0) ≤
      ((n:ℝ)+1)^(r+H₀*q^(L*r)) *
        ((m:ℝ)^R * ((q : ℝ) ^ (-(ν * firstLen δ r n)))^R +
         ((maxLevel δ h r n : ℝ)+1) / (q:ℝ)^((r+2)*n) +
         R*((m:ℝ)+1)^R*(q:ℝ)^(-(1-2*δ)*h*r*n)) := by
  refine dense_layout_union hpos A s ρ hL H.hLJ H.hs hw H.hb H.hquiet (by positivity) ?_
  intro E
  have hbound := fixed_layout_bound hpos hsum A s E (firstTypical w q δ h)
    (truncatedLaw w q δ h) (hL.trans_le H.hLJ) H.hLJ hRW hn hm hm' le_rfl H.hJr H.hs hθ hθ1
    (H.hbad E) (fun V j ↦ truncated_row_hits hpos hsum A (s j) E V δ h) H.hcases H.hcharged
  refine hbound.trans (add_le_add ?_ (light_exception_sum_le (by positivity) hlight))
  apply le_of_eq
  rw [Nat.cast_add, Nat.cast_one, ← mul_div_assoc, mul_one]

private theorem absorb_poly_count {P Q T : ℝ} (hT : 0 ≤ T) (hP : P ≤ T) (hQ : Q ≤ T)
    (hm : m ≤ 2*n) (hJ : J ≤ n) (R D : ℕ) :
    ((n:ℝ)+1)^D * ((m:ℝ)^R * P + ((J:ℝ)+1) * Q + R*((m:ℝ)+1)^R*T) ≤
      ((R:ℝ)+2) * 2^R * ((n:ℝ)+1)^(D+1+R) * T := by
  let x := (n:ℝ)+1
  let y := (2*x)^R
  have hx : 1 ≤ x := by unfold x; simp
  have hx' : 0 ≤ x := zero_le_one.trans hx
  have hy : 1 ≤ y := one_le_pow₀ (by linarith)
  have hy' : 0 ≤ y := zero_le_one.trans hy
  have hm' : (m:ℝ) ≤ 2*n := by exact_mod_cast hm
  have hJ' : (J:ℝ)+1 ≤ x := add_le_add_left (Nat.cast_le.mpr hJ) _
  have ht : (m:ℝ)^R ≤ y :=
    pow_le_pow_left₀ (by positivity) (by unfold x; linarith) R
  have ht' : ((m:ℝ)+1)^R ≤ y :=
    pow_le_pow_left₀ (by positivity) (by unfold x; linarith) R
  have h₁ : (m:ℝ)^R * P ≤ x*y*T :=
    (mul_le_mul_of_nonneg_left hP (by positivity)).trans
      (mul_le_mul_of_nonneg_right (ht.trans (le_mul_of_one_le_left hy' hx)) hT)
  have h₂ : ((J:ℝ)+1) * Q ≤ x*y*T :=
    (mul_le_mul_of_nonneg_left hQ (by positivity)).trans
      (mul_le_mul_of_nonneg_right (hJ'.trans (le_mul_of_one_le_right hx' hy)) hT)
  have h₃ : R*((m:ℝ)+1)^R*T ≤ R*(x*y*T) := by
    rw [← mul_assoc (R:ℝ) (x*y) T]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (ht'.trans (le_mul_of_one_le_left hy' hx)) (Nat.cast_nonneg _)) hT
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃)
    (show 0 ≤ ((n:ℝ)+1)^D by positivity)).trans_eq ?_
  unfold y x
  rw [mul_pow, pow_add, pow_succ]
  ring

theorem exists_exception_count (r : ℕ) (hν : 0 < ν) :
    ∃ R : ℕ, 1 ≤ R ∧ 2 * ((r:ℝ) + 2) < ν * R := by
  obtain ⟨R, hR⟩ := exists_nat_gt (2 * ((r:ℝ)+2) / ν)
  refine ⟨R, Nat.cast_pos.mp ((by positivity : (0:ℝ) < 2 * ((r:ℝ)+2)/ν).trans hR), ?_⟩
  exact (div_lt_iff₀' hν).mp hR

theorem bad_pow_le {a : ℕ} (_hν : 0 < ν)
    (hR : 2 * ((r:ℝ)+2) < ν*R) (ha : (n:ℝ)/2 ≤ a) :
    ((q : ℝ) ^ (-(ν * a))) ^ R ≤ 1 / (q:ℝ)^((r+2)*n) := by
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_le
  have hq0 := zero_lt_one.trans_le hq
  rw [← Real.rpow_mul_natCast hq0.le, one_div,
    ← Real.rpow_natCast, ← Real.rpow_neg hq0.le]
  apply Real.rpow_le_rpow_of_exponent_le hq
  push_cast
  have h₁ := mul_le_mul_of_nonneg_right hR.le (Nat.cast_nonneg (α := ℝ) a)
  have h₂ := mul_le_mul_of_nonneg_left ha (show 0 ≤ (r:ℝ)+2 by positivity)
  nlinarith

theorem eventually_absorb (hr : 1 ≤ r)
    (hδ : 0 < δ) (hδ' : δ < 1/8) (hh : 0 < h) (hh' : h ≤ 1) (hν : 0 < ν)
    (hR : 2*((r:ℝ)+2) < ν*R) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ 2*n,
      ((n:ℝ)+1)^D * ((m:ℝ)^R * ((q:ℝ)^(-(ν * firstLen δ r n)))^R +
        ((maxLevel δ h r n : ℝ)+1) / (q:ℝ)^((r+2)*n) +
        R*((m:ℝ)+1)^R * (q:ℝ)^(-(1-2*δ)*h*r*n)) ≤ ((q:ℝ)^(-(1-3*δ)*h*r))^n := by
  have hq : 1 < (q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hq0 := zero_lt_one.trans hq
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hg : 1 < (q:ℝ)^(δ*h*r) := Real.one_lt_rpow hq (by positivity)
  filter_upwards [eventually_firstLen_half hδ hδ' r,
    eventually_poly_le_pow hg (show 0 ≤ ((R:ℝ)+2)*2^R by positivity) (D+1+R)]
    with n ha hpoly
  intro m hm
  have hJ : maxLevel δ h r n ≤ n :=
    (Nat.le_mul_of_pos_right _ hr).trans (level_mul_le_width hδ hδ' hh hh' hr le_rfl)
  have hQ : 1 / (q:ℝ)^((r+2)*n) ≤ (q:ℝ)^(-(1-2*δ)*h*r*n) := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hq0.le]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    push_cast
    have hrate : (1-2*δ)*h ≤ 1 := (mul_le_of_le_one_left hh.le (by linarith)).trans hh'
    have hrate' : (1-2*δ)*h*r ≤ (r:ℝ)+2 :=
      (mul_le_of_le_one_left (Nat.cast_nonneg _) hrate).trans
        (le_add_of_nonneg_right (by norm_num))
    linarith only [mul_le_mul_of_nonneg_right hrate' (Nat.cast_nonneg (α := ℝ) n)]
  have hP := (bad_pow_le (q := q) hν hR ha).trans hQ
  rw [div_eq_mul_one_div ((maxLevel δ h r n : ℝ)+1)]
  refine (absorb_poly_count (by positivity) hP hQ hm hJ R D).trans
    ((mul_le_mul_of_nonneg_right hpoly (by positivity)).trans_eq ?_)
  rw [← Real.rpow_mul_natCast hq0.le, ← Real.rpow_add hq0, ← Real.rpow_mul_natCast hq0.le]
  congr 1
  ring

/-- Dense residuals have every strictly sub-Shannon rate. The cutoff `W₀` is
independent of the width, number of rows and deterministic translations. -/
theorem dense_product_rate [Nontrivial ι]
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (ha : Function.Injective (fun i => PadicInt.toZMod (A i)))
    (hδ : 0 < δ) (hδ' : δ < 1/8) (hh : 0 < h) (hh' : h ≤ 1)
    (hH : h * Real.log q < entropy w) (hr : 0 < r) :
    ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → ∀ᶠ n : ℕ in atTop,
    ∀ m : ℕ, n ≤ m → m ≤ 2*n → ∀ U : Matrix (Fin m) (Fin n) ℤ_[q],
      (∑ X : Matrix (Fin m) (Fin n) ι, if DenseResidual W r (X.map A + U) then
        ∏ i, ∏ j, w (X i j) else 0) ≤
      (((q:ℝ)^(-(1-3*δ)*h)) ^ r) ^ n := by
  have hq : 1 < (q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hq0 := zero_lt_one.trans hq
  have hcap : 1 < (q:ℝ)^(δ*h/4) := Real.one_lt_rpow hq (by positivity)
  obtain ⟨c, hc, hc'⟩ := exists_between (lt_min (show (1:ℝ) < 2 by norm_num) hcap)
  obtain ⟨hc₂, hcq⟩ := lt_min_iff.mp hc'
  let θ := c - 1
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hθ' : θ < 1 := by dsimp [θ]; linarith
  have hθq : 1+θ ≤ (q:ℝ)^(δ*h/4) := by dsimp [θ]; linarith
  have hcut : (1 - δ/4) * h * Real.log q < entropy w := by
    have hlq : 0 < Real.log (q : ℝ) := Real.log_pos hq
    nlinarith [mul_pos (mul_pos hδ hh) hlq]
  obtain ⟨ν, hν, hbad⟩ := exists_first_bad_rate hpos hsum hcut
  obtain ⟨R, _, hR⟩ := exists_exception_count r hν
  obtain ⟨ρ, _, _, L, H₀, H₁, hL, htune⟩ :=
    exists_truncation_tuning (B := 20*(r+R+1)) hpos hsum ha hr
      (by omega) hδ hδ' hh hh' hθ hθ' hbad
  refine ⟨R+r+H₀, fun W hW => ?_⟩
  filter_upwards [htune, light_cost_eventually q r hδ hh, eventually_ge_atTop 1,
    eventually_absorb (q := q) hr hδ hδ' hh hh' hν hR (r+H₀*q^(L*r))]
      with n ht hl hn ha'
  intro m hnm hm' U
  have hlight := hl r m hr le_rfl hm' (1+θ) (by positivity) hθq
  rw [← Real.rpow_mul_natCast hq0.le]
  exact (dense_layout_cover hpos hsum U ht hL (by omega) (by omega)
    hn hnm hm' hθ hθ'.le hlight).trans (ha' m hm')

end JSS.Shannon
