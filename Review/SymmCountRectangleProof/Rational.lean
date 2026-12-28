module

public import Review.SymmCountRectangleProof.Cost
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! # The rational rectangle at polynomial density -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset Filter
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y] {p : ℕ} [Fact p.Prime]

/-- The height of a reduced fraction. -/
def height (q : ℚ) : ℝ := max |(q.num : ℝ)| q.den

theorem nat_norm_ge (n : ℕ) (hn : n ≠ 0) : (1:ℝ)/n ≤ ‖(n : ℚ_[p])‖ := by
  have n0 : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have p0 : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hn), Padic.valuation_natCast, zpow_neg,
    zpow_natCast, one_div]
  refine inv_anti₀ (by positivity) ?_
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (pow_multiplicity_dvd _ _)

theorem norm_le_height (q : ℚ) : ‖(q : ℚ_[p])‖ ≤ height q := by
  have hd : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  have h1 := nat_norm_ge (p := p) q.den q.den_nz
  have h2 : ‖(q.num : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one _
  rw [Rat.cast_def, norm_div]
  refine le_trans ?_ (le_max_right _ _)
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) h1)]
  calc _ ≤ (1:ℝ) := h2
    _ = q.den * (1/q.den) := by field_simp
    _ ≤ _ := by gcongr

theorem inv_height_le (q : ℚ) (hq : q ≠ 0) : (height q)⁻¹ ≤ ‖(q : ℚ_[p])‖ := by
  have hn : q.num ≠ 0 := Rat.num_ne_zero.2 hq
  have hn' : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hn
  have e1 : ((q.num.natAbs : ℕ) : ℝ) = |(q.num : ℝ)| := Nat.cast_natAbs q.num |>.trans (Int.cast_abs)
  have e2 : ‖((q.num.natAbs : ℕ) : ℚ_[p])‖ = ‖(q.num : ℚ_[p])‖ := by
    rcases Int.natAbs_eq q.num with h | h
    · conv_rhs => rw [h]
      rw [Int.cast_natCast]
    · conv_rhs => rw [h]
      rw [Int.cast_neg, norm_neg, Int.cast_natCast]
  have h1 := nat_norm_ge (p := p) _ hn'
  rw [e1, e2] at h1
  have n0 : 0 < |(q.num : ℝ)| := abs_pos.2 (by exact_mod_cast hn)
  have d0 : 0 < ‖(q.den : ℚ_[p])‖ := norm_pos_iff.2 (by exact_mod_cast q.den_nz)
  have d1 : ‖(q.den : ℚ_[p])‖ ≤ 1 := by
    have := Padic.norm_int_le_one (p := p) (q.den : ℤ); rwa [Int.cast_natCast] at this
  rw [Rat.cast_def, norm_div]
  calc (height q)⁻¹ ≤ |(q.num : ℝ)|⁻¹ := inv_anti₀ n0 (le_max_left _ _)
    _ = 1/|(q.num : ℝ)| := (one_div _).symm
    _ ≤ ‖(q.num : ℚ_[p])‖ := h1
    _ ≤ _ := by rw [le_div_iff₀ d0]; exact mul_le_of_le_one_right (norm_nonneg _) d1

theorem minor_cast (C : Matrix X Y ℚ) {n : ℕ} (I : Fin n → X) (J : Fin n → Y) :
    minor (fun x y => (C x y : ℚ_[p])) I J = (((C.submatrix I J).det : ℚ) : ℚ_[p]) := by
  have := (Rat.castHom ℚ_[p]).map_det (C.submatrix I J)
  rw [Rat.coe_castHom] at this
  rw [this]; rfl

theorem minor_le_rank (C : Matrix X Y ℚ) {n : ℕ} (I : Fin n → X) (J : Fin n → Y)
    (h : (C.submatrix I J).det ≠ 0) : n ≤ C.rank := by
  have h1 := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))
  rw [Fintype.card_fin] at h1
  exact h1.symm.le.trans (Matrix.rank_submatrix_le _ _ _)

theorem minor_injective (C : Matrix X Y ℚ) {n : ℕ} (I : Fin n → X) (J : Fin n → Y)
    (h : (C.submatrix I J).det ≠ 0) : Function.Injective I ∧ Function.Injective J := by
  constructor
  · intro a b hab
    by_contra hne
    exact h (Matrix.det_zero_of_row_eq hne (by ext j; simp [hab]))
  · intro a b hab
    by_contra hne
    exact h (Matrix.det_zero_of_column_eq hne (fun j => by simp [hab]))

theorem logb_six : Real.logb 2 6 ≤ 3 := by
  rw [show (3:ℝ) = Real.logb 2 (2^(3:ℕ)) by
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num]
  exact Real.logb_le_logb_of_le one_lt_two (by norm_num) (by norm_num)

theorem logb_prime_le {y : ℝ} (hy : 1 ≤ y) : Real.logb p y ≤ Real.logb 2 y := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  unfold Real.logb
  exact div_le_div_of_nonneg_left (Real.log_nonneg hy) (Real.log_pos one_lt_two)
    (Real.log_le_log two_pos h2)

theorem eventually_scale (β Q : ℝ) (hβ : 0 < β) :
    ∃ s₀ : ℕ, 1 ≤ s₀ ∧ ∀ s : ℕ, s₀ ≤ s → Q ≤ (s:ℝ)^β ∧ Real.logb 2 (s+2) ^ 2 ≤ (s:ℝ)^β := by
  have h1 : ∀ᶠ u : ℝ in atTop, Q ≤ u^β := (tendsto_rpow_atTop hβ).eventually_ge_atTop Q
  let ε : ℝ := Real.log 2 ^ 2 / (3:ℝ)^β
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hε : 0 < ε := by positivity
  have h2 : ∀ᶠ u : ℝ in atTop, Real.log (u+2) ^ (2:ℝ) ≤ ε * (u+2)^β := by
    have := (isLittleO_log_rpow_rpow_atTop (s := β) 2 hβ).bound hε
    have h3 : Tendsto (fun u : ℝ => u + 2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
    filter_upwards [h3.eventually this, eventually_ge_atTop 0] with u hu h0
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ u+2) β)] at hu
    exact (le_abs_self _).trans hu
  obtain ⟨a, ha⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨max 1 ⌈a⌉₊, le_max_left _ _, fun s hs => ?_⟩
  have hs1 : 1 ≤ (s:ℝ) := by exact_mod_cast (le_max_left _ _).trans hs
  have hsa : a ≤ s := (Nat.le_ceil a).trans (by exact_mod_cast (le_max_right _ _).trans hs)
  obtain ⟨h3, h4⟩ := ha s hsa
  refine ⟨h3, ?_⟩
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast] at h4
  push_cast at h4
  unfold Real.logb
  rw [div_pow, div_le_iff₀ (by positivity)]
  calc _ ≤ ε * ((s:ℝ)+2)^β := h4
    _ ≤ ε * (3*s)^β := by gcongr; linarith
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity)]; simp only [ε]; field_simp

set_option maxHeartbeats 1600000 in
/-- Theorem 6.3 for some `β > 0`, given the first bound of Corollary 6.2. -/
theorem rectangle_of_charBound {c : ℕ} (hc : CharBound p c) :
    ∃ β : ℝ, 0 < β ∧ ∀ A : ℝ, 1 ≤ A → ∃ (B : ℝ) (s₀ : ℕ), ∀ s : ℕ, s₀ ≤ s →
      ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (C : Matrix X Y ℚ),
      (C.rank : ℝ) ≤ A*s →
      (∀ (n : ℕ) (I : Fin n → X) (J : Fin n → Y), Function.Injective I → Function.Injective J →
        height (C.submatrix I J).det ≤ ((s:ℝ)+2)^(A*s)) →
      ∀ (E : Finset (X × Y)), (∀ q ∈ E, C q.1 q.2 = 0) →
      ∀ δ : ℝ, (s:ℝ)^(-β) ≤ δ → δ * (Fintype.card X * Fintype.card Y) ≤ E.card →
      ∃ (X' : Finset X) (Y' : Finset Y), X'.Nonempty ∧ Y'.Nonempty ∧
        (∀ x ∈ X', ∀ y ∈ Y', C x y = 0) ∧
        δ/2 * (X'.card * Y'.card) ≤ ((E.filter fun q => q.1 ∈ X' ∧ q.2 ∈ Y').card : ℝ) ∧
        Real.logb 2 (Fintype.card X / X'.card) ≤ B * (s:ℝ)^(1-β) ∧
        Real.logb 2 (Fintype.card Y / Y'.card) ≤ B * (s:ℝ)^(1-β) := by
  have p1 : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have p0 : (0:ℝ) < p := by linarith
  set N : ℕ := 100*(c+1) with hN
  have N0 : (0:ℝ) < N := by rw [hN]; positivity
  set β : ℝ := 1/N with hβ
  have β0 : 0 < β := by positivity
  set Q : ℝ := 16*(12*p)^(2*c) + 20*4^c + 2 with hQ
  have Q0 : 0 < Q := by positivity
  refine ⟨β, β0, fun A hA => ?_⟩
  obtain ⟨s₀, hs₀, hbig⟩ := eventually_scale β (Q+2) β0
  refine ⟨4000+300*A, s₀, fun s hs X Y _ _ _ _ C hrank hheight E hE δ hδ hd => ?_⟩
  obtain ⟨hxQ, hℓx⟩ := hbig s hs
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs₀.trans hs
  have s0 : (0:ℝ) < s := by linarith
  set x : ℝ := (s:ℝ)^β with hx
  set ℓ : ℝ := Real.logb 2 (s+2) with hℓ
  have x1 : 1 ≤ x := by linarith
  have x0 : 0 < x := by linarith
  have sx : (s:ℝ) = x^N := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul s0.le, hβ, one_div_mul_cancel N0.ne', Real.rpow_one]
  have hδx : 1/x ≤ δ := by rwa [one_div, hx, ← Real.rpow_neg s0.le]
  have δ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδx
  have cX : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have cY : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have δ1 : δ ≤ 1 := by
    have h1 : (E.card : ℝ) ≤ Fintype.card X * Fintype.card Y := by
      have := card_le_univ E; rw [Fintype.card_prod] at this; exact_mod_cast this
    by_contra h; push Not at h
    have := mul_lt_mul_of_pos_right h (mul_pos cX cY)
    linarith
  have ℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_one]; linarith
  have xℓ : Real.logb 2 x ≤ ℓ := by
    refine Real.logb_le_logb_of_le one_lt_two x0 ?_
    have : x ≤ x^N := le_self_pow₀ x1 (by rw [hN]; positivity)
    linarith
  have ℓx : ℓ ≤ x := by nlinarith
  -- the table over the `p`-adic numbers
  let C' : X → Y → ℚ_[p] := fun x y => (C x y : ℚ_[p])
  set M : ℝ := Real.logb p (((s:ℝ)+2)^(A*s)) with hM
  have H0 : (0:ℝ) < ((s:ℝ)+2)^(A*s) := by positivity
  have hpM : (p:ℝ)^M = ((s:ℝ)+2)^(A*s) := Real.rpow_logb p0 p1.ne' H0
  have hr : ∀ n (I : Fin n → X) (J : Fin n → Y), minor C' I J ≠ 0 → n ≤ C.rank := by
    intro n I J h
    rw [minor_cast] at h
    exact minor_le_rank C I J (by intro h0; exact h (by rw [h0, Rat.cast_zero]))
  have hM₁ : ∀ n (I : Fin n → X) (J : Fin n → Y), ‖minor C' I J‖ ≤ (p:ℝ)^M := by
    intro n I J
    by_cases h : (C.submatrix I J).det = 0
    · rw [minor_cast, h, Rat.cast_zero, norm_zero]; positivity
    · obtain ⟨h1, h2⟩ := minor_injective C I J h
      rw [minor_cast, hpM]; exact (norm_le_height _).trans (hheight n I J h1 h2)
  have hM₂ : ∀ n (I : Fin n → X) (J : Fin n → Y), minor C' I J ≠ 0 → (p:ℝ)^(-M) ≤ ‖minor C' I J‖ := by
    intro n I J h
    rw [minor_cast] at h ⊢
    have h' : (C.submatrix I J).det ≠ 0 := by intro h0; exact h (by rw [h0, Rat.cast_zero])
    obtain ⟨h1, h2⟩ := minor_injective C I J h'
    refine le_trans ?_ (inv_height_le _ h')
    rw [Real.rpow_neg p0.le, hpM]
    refine inv_anti₀ ?_ (hheight n I J h1 h2)
    exact lt_of_lt_of_le (by exact_mod_cast Rat.den_pos _) (le_max_right _ _)
  -- parameters
  set L : ℕ := ⌈x^3⌉₊ with hL
  have x3 : 1 ≤ x^3 := one_le_pow₀ x1
  have Lx : x^3 ≤ L := Nat.le_ceil _
  have L1 : 1 ≤ L := by exact_mod_cast x3.trans Lx
  have L0 : (0:ℝ) < L := by exact_mod_cast L1
  have L2 : (L:ℝ) ≤ 2*x^3 := by have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ x^3)).le; linarith
  have M0 : 0 ≤ M := Real.logb_nonneg p1 (Real.one_le_rpow (by linarith) (by positivity))
  have Mle : M ≤ A*s*ℓ := by
    rw [hM, Real.logb_rpow_eq_mul_logb_of_pos (by linarith)]
    gcongr
    exact logb_prime_le (by linarith)
  set m : ℕ := ⌊M/L⌋₊ with hm
  have mle : (m:ℝ) ≤ A*s*ℓ/x^3 := by
    refine (Nat.floor_le (by positivity)).trans ?_
    gcongr
  have δ6 : (6:ℝ) ≤ 6/δ := by rw [le_div_iff₀ δ0]; linarith
  have δx : 6/δ ≤ 6*x := by
    rw [div_le_iff₀ δ0]; rw [div_le_iff₀ x0] at hδx; linarith
  have log6 : Real.logb 2 (6/δ) ≤ 3 + ℓ := by
    refine (Real.logb_le_logb_of_le one_lt_two (by positivity) δx).trans ?_
    rw [Real.logb_mul (by norm_num) x0.ne']; linarith [logb_six]
  have log60 : 0 ≤ Real.logb 2 (6/δ) := Real.logb_nonneg one_lt_two (by linarith)
  set k : ℕ := ⌈Real.logb p (6/δ)⌉₊ with hk
  have lp0 : 0 < Real.logb p (6/δ) := Real.logb_pos p1 (by linarith)
  have k0 : k ≠ 0 := (Nat.ceil_pos.2 lp0).ne'
  have kq : 6/δ ≤ (p:ℝ)^k := by
    rw [← Real.rpow_natCast]
    calc 6/δ = (p:ℝ)^(Real.logb p (6/δ)) := (Real.rpow_logb p0 p1.ne' (by positivity)).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le p1.le (Nat.le_ceil _)
  have k1 : (k:ℝ) ≤ Real.logb p (6/δ) + 1 := (Nat.ceil_lt_add_one lp0.le).le
  have kle : (k:ℝ) ≤ 5*ℓ := by
    have := logb_prime_le (p := p) (y := 6/δ) (by linarith); linarith
  have kq2 : (p:ℝ)^k ≤ 6*p*x := by
    rw [← Real.rpow_natCast]
    calc (p:ℝ)^(k:ℝ) ≤ (p:ℝ)^(Real.logb p (6/δ) + 1) := Real.rpow_le_rpow_of_exponent_le p1.le k1
      _ = 6/δ * p := by
        rw [Real.rpow_add p0, Real.rpow_logb p0 p1.ne' (by positivity), Real.rpow_one]
      _ ≤ 6*x*p := by gcongr
      _ = _ := by ring
  set D : ℝ := 4 * ((2*x^5)^(2*c) * ((p:ℝ)^k)^(2*c) * Real.logb 2 (6/δ) + k * (2*x^5)^c) + 2 with hD
  have D0 : 0 ≤ D := by positivity
  have Dle : D ≤ Q * x^(12*c+1) := by
    have a1 : (2*x^5)^(2*c) * ((p:ℝ)^k)^(2*c) * Real.logb 2 (6/δ) ≤ 4*((12*p)^(2*c)*x^(12*c+1)) := by
      calc _ ≤ (2*x^5)^(2*c) * (6*p*x)^(2*c) * (4*x) := by gcongr; linarith
        _ = 4*((12*p*x^6)^(2*c)*x) := by rw [← mul_pow]; ring
        _ = _ := by rw [mul_pow, ← pow_mul]; ring
    have a2 : (k:ℝ) * (2*x^5)^c ≤ 5*(4^c*x^(12*c+1)) := by
      calc _ ≤ (5*x) * (2*x^5)^c := by gcongr; linarith
        _ = 5*(2^c*x^(5*c+1)) := by rw [mul_pow, ← pow_mul]; ring
        _ ≤ _ := by gcongr <;> norm_num
    have a3 : 1 ≤ x^(12*c+1) := one_le_pow₀ x1
    rw [hD, hQ]; nlinarith
  set d : ℕ := ⌈D⌉₊ with hd'
  have hds : ((d:ℝ)+1)*x^9 ≤ s := by
    have a3 : 1 ≤ x^(12*c+1) := one_le_pow₀ x1
    have := (Nat.ceil_lt_add_one D0).le
    calc ((d:ℝ)+1)*x^9 ≤ ((Q+2)*x^(12*c+1))*x^9 := by gcongr; nlinarith
      _ ≤ (x*x^(12*c+1))*x^9 := by gcongr
      _ = x^(12*c+11) := by ring
      _ ≤ x^N := pow_le_pow_right₀ x1 (by omega)
      _ = s := sx.symm
  have dense0 : Dense E δ univ univ := by
    unfold Dense marks
    simpa using hd
  obtain ⟨X', -, Y', -, h1, h2, h3, h4⟩ := rectangle_core hc C' C.rank hr M hM₁ hM₂ E
    (fun q hq => by simp only [C']; rw [hE q hq, Rat.cast_zero]) univ univ univ_nonempty univ_nonempty δ δ0 δ1
    dense0 L m L1 (fun n hn => Nat.le_floor (by rwa [le_div_iff₀ L0])) k0 kq (x^5) (one_le_pow₀ x1)
    d (Nat.le_ceil _)
  have cost := total_cost δ0 δ1 x1 hδx xℓ ℓ1 hℓx (by linarith : 0 ≤ A) m k C.rank d L L1 L2 mle kle
    hrank hds
  set t := keepEnd δ m ^ 2 * keepDigit δ (δ/(64*L)) (x^5) k C.rank d ^ (2*L) with ht
  have t0 : 0 < t := by rw [ht]; unfold keepEnd keepDigit; positivity
  have e : (s:ℝ)/x = (s:ℝ)^(1-β) := by rw [Real.rpow_sub s0, Real.rpow_one]
  rw [e] at cost
  have fin : ∀ {Z : Type} [Fintype Z] [Nonempty Z] (S : Finset Z),
      t * (univ : Finset Z).card ≤ S.card →
      S.Nonempty ∧ Real.logb 2 (Fintype.card Z / S.card) ≤ (4000+300*A) * (s:ℝ)^(1-β) := by
    intro Z _ _ S h
    have hne := nonempty_of_le t0 univ_nonempty h
    rw [card_univ] at h
    have c0 : (0:ℝ) < S.card := by exact_mod_cast hne.card_pos
    have z0 : (0:ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
    refine ⟨hne, le_trans ?_ cost⟩
    rw [← Real.logb_inv]
    refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
    rw [div_le_iff₀ c0, inv_mul_eq_div, le_div_iff₀ t0]; linarith
  obtain ⟨n1, l1⟩ := fin X' h1
  obtain ⟨n2, l2⟩ := fin Y' h2
  exact ⟨X', Y', n1, n2, fun x hx y hy => by
    have := h3 x hx y hy; simp only [C'] at this; exact_mod_cast this, h4, l1, l2⟩

/-- The rectangle theorem from the bounded-torsion Freiman-Ruzsa theorem at one prime. -/
theorem rectangle (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) :
    ∃ β : ℝ, 0 < β ∧ ∀ A : ℝ, 1 ≤ A → ∃ (B : ℝ) (s₀ : ℕ), ∀ s : ℕ, s₀ ≤ s →
      ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (C : Matrix X Y ℚ),
      (C.rank : ℝ) ≤ A*s →
      (∀ (n : ℕ) (I : Fin n → X) (J : Fin n → Y), Function.Injective I → Function.Injective J →
        height (C.submatrix I J).det ≤ ((s:ℝ)+2)^(A*s)) →
      ∀ (E : Finset (X × Y)), (∀ q ∈ E, C q.1 q.2 = 0) →
      ∀ δ : ℝ, (s:ℝ)^(-β) ≤ δ → δ * (Fintype.card X * Fintype.card Y) ≤ E.card →
      ∃ (X' : Finset X) (Y' : Finset Y), X'.Nonempty ∧ Y'.Nonempty ∧
        (∀ x ∈ X', ∀ y ∈ Y', C x y = 0) ∧
        δ/2 * (X'.card * Y'.card) ≤ ((E.filter fun q => q.1 ∈ X' ∧ q.2 ∈ Y').card : ℝ) ∧
        Real.logb 2 (Fintype.card X / X'.card) ≤ B * (s:ℝ)^(1-β) ∧
        Real.logb 2 (Fintype.card Y / Y'.card) ≤ B * (s:ℝ)^(1-β) := by
  obtain ⟨c, hc⟩ := character_bias_sample p Cf hFR
  exact rectangle_of_charBound (c := c) hc

end FiniteMath.SymmCount
