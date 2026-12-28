module

public import Review.SymmCountCollisionProof.Collision
public import Review.SymmRectProof.Digit
public import Review.SymmRectProof.Truncate

@[expose] public section

/-! # Bits lost in one digit and in the truncation -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmRect
open FiniteMath.SymmCount FiniteMath.SymmPrime Finset Module
open scoped Classical

/-- `T = log₂(s+2)`. -/
def T (s : ℕ) : ℝ := Real.logb 2 (s+2)

theorem log_le {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ≤ x := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]
  have h := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) hx
  norm_num at h
  linarith

theorem digit_bits (c : ℕ) (t Λ Γ m : ℝ) (ht : 64 ≤ t) (Λ0 : 0 ≤ Λ) (hΛ : Λ ≤ t) (Γ0 : 0 ≤ Γ)
    (hΓ : Γ ≤ t) (m0 : 0 ≤ m) (hm : m ≤ (8*t^12)^c) :
    1 + 2*(10*Real.logb 2 t) + (2*(4*(8*m+m^2*Γ)+3)*t^10+1)*Λ ≤ t^(26*c+14) := by
  have t0 : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have h1 : m ≤ t^(13*c) := by
    refine hm.trans ?_
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [pow_succ t 12]
    nlinarith [pow_pos t0 12]
  set M := t^(13*c) with hM
  have M1 : 1 ≤ M := one_le_pow₀ t1
  have e : t^(26*c+14) = M^2 * t^12 * t^2 := by rw [hM]; ring
  have l := log_le t1
  have h2 : 4*(8*m+m^2*Γ)+3 ≤ 39*(M^2*t) := by
    have a1 : m ≤ M^2*t := by nlinarith [mul_le_mul M1 t1 (by norm_num) (by linarith)]
    have a2 : m^2*Γ ≤ M^2*t := by gcongr
    have a3 : 1 ≤ M^2*t := by nlinarith [mul_le_mul M1 t1 (by norm_num) (by linarith)]
    linarith
  have h3 : (2*(4*(8*m+m^2*Γ)+3)*t^10+1)*Λ ≤ (2*(39*(M^2*t))*t^10+1)*t := by gcongr
  have a4 : 1 ≤ M^2 := one_le_pow₀ M1
  have a5 : t ≤ M^2*t^12 := by
    have a6 : t ≤ t^12 := le_self_pow₀ t1 (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right a4 (by positivity : 0 ≤ t^12)]
  have e2 : (2*(39*(M^2*t))*t^10+1)*t = 78*(M^2*t^12) + t := by ring
  rw [e]
  have : 0 < M^2*t^12 := by positivity
  have a7 : (4096:ℝ) ≤ t^2 := by nlinarith
  have a8 := mul_le_mul_of_nonneg_left a7 this.le
  linarith

theorem factor_bits (b δ e : ℝ) (n : ℕ) (hb : 0 < b) (hδ : 0 < δ) :
    b * δ^n / 2 * (b * (2:ℝ)^e) =
      (2:ℝ)^(-(1 + 2*Real.logb 2 (1/b) + n * Real.logb 2 (1/δ) - e)) := by
  have h2 : (0:ℝ) < 2 := by norm_num
  have eb : b = (2:ℝ)^(-Real.logb 2 (1/b)) := by
    rw [one_div, Real.logb_inv, neg_neg, Real.rpow_logb h2 (by norm_num) hb]
  have ed : δ^n = (2:ℝ)^(-(n * Real.logb 2 (1/δ))) := by
    rw [one_div, Real.logb_inv, mul_neg, neg_neg, ← Real.logb_pow, Real.rpow_logb h2 (by norm_num)
      (by positivity)]
  have eh : (1:ℝ)/2 = (2:ℝ)^(-(1:ℝ)) := by rw [Real.rpow_neg_one]; norm_num
  calc b * δ^n / 2 * (b * (2:ℝ)^e) = b * δ^n * (1/2) * (b * (2:ℝ)^e) := by ring
    _ = (2:ℝ)^(-Real.logb 2 (1/b)) * (2:ℝ)^(-(n * Real.logb 2 (1/δ))) * (2:ℝ)^(-(1:ℝ)) *
        ((2:ℝ)^(-Real.logb 2 (1/b)) * (2:ℝ)^e) := by rw [← eb, ← ed, ← eh]
    _ = _ := by
      rw [← Real.rpow_add h2, ← Real.rpow_add h2, ← Real.rpow_add h2, ← Real.rpow_add h2]
      congr 1; ring

variable {p : ℕ} [Fact p.Prime]

theorem dense_univ {A B : Type} [Fintype A] [Fintype B] (F : Finset (A × B)) (a : ℝ)
    (h : a * (Fintype.card A * Fintype.card B) ≤ F.card) : SymmCount.Dense F a univ univ := by
  unfold SymmCount.Dense marks; simpa using h

/-- One digit inside a given rectangle, with the losses of the paper. -/
theorem digit_rel (p : ℕ) [Fact p.Prime] (C : ℕ) (hFR : FiniteMath.SymmCount.FreimanRuzsa p C)
    (δ : ℝ) (δ0 : 0 < δ) (δ1 : δ ≤ 1) (hp : 4/δ < p) :
    ∃ (c : ℕ) (t₀ : ℝ), 1 ≤ t₀ ∧ ∀ s : ℕ, t₀ ≤ T s → ∀ (X Y : Type) [Fintype X] [Fintype Y]
      (E : Finset (X × Y)) (S : Finset X) (R : Finset Y), S.Nonempty → R.Nonempty →
      ∀ a : ℝ, δ/2 ≤ a → Dense E a S R → ∀ M : Matrix X Y ℚ, M.rank ≤ s+1 →
      (∀ x ∈ S, ∀ y ∈ R, Local p (M x y)) → (∀ q ∈ E, M q.1 q.2 = 0) →
      ∃ S' ⊆ S, ∃ R' ⊆ R, S'.Nonempty ∧ R'.Nonempty ∧
        (2:ℝ)^(-(((s:ℝ)+1)/(T s)^12 + (T s)^c)) * S.card ≤ S'.card ∧
        (2:ℝ)^(-(((s:ℝ)+1)/(T s)^12 + (T s)^c)) * R.card ≤ R'.card ∧
        (∀ x ∈ S', ∀ y ∈ R', Divisible p (M x y)) ∧ Dense E (a - 4*(1/(T s)^10)) S' R' := by
  obtain ⟨c, hc⟩ := collision_growth p C hFR
  have p0 : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have p1 : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  set Λ := Real.logb 2 (1/(δ/4)) with hΛ
  set Γ := Real.logb 2 (1/(1/(3*(p:ℝ)))) with hΓ
  have Λ0 : 0 ≤ Λ := Real.logb_nonneg (by norm_num) (by
    rw [le_div_iff₀ (by positivity)]; linarith)
  have Γ0 : 0 ≤ Γ := Real.logb_nonneg (by norm_num) (by rw [one_div_one_div]; linarith)
  refine ⟨26*c+14, 64/δ + Λ + Γ, by
    have : 64 ≤ 64/δ := by rw [le_div_iff₀ δ0]; nlinarith
    linarith, fun s hs X Y _ _ E S R hS hR a ha hd M hr hl hz => ?_⟩
  set t := T s with ht
  have hδ64 : 64 ≤ 64/δ := by rw [le_div_iff₀ δ0]; nlinarith
  have t64 : 64/δ ≤ t := by linarith
  have t0 : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have K1 : 1 ≤ t^12 := one_le_pow₀ t1
  obtain ⟨j, hj, hg⟩ := hc (t^12) (1/4) K1 (by norm_num) (by norm_num)
  have hm : GrowthAt p (t^12) (2^j) := by
    intro W _ _ _ μ h1 h2
    refine (hg W μ h1 h2).trans (le_of_eq ?_)
    push_cast; rfl
  have hj' : ((2^j : ℕ) : ℝ) ≤ (8*t^12)^c := by
    push_cast; refine hj.trans (le_of_eq ?_); congr 1; ring
  set d := ⌈cost (2^j) (1/(3*(p:ℝ))) + 2⌉₊ with hdd
  have cost0 : 0 ≤ cost (2^j) (1/(3*(p:ℝ))) := by unfold cost; rw [← hΓ]; positivity
  have hd3 : (d:ℝ) ≤ cost (2^j) (1/(3*(p:ℝ))) + 3 := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ cost (2^j) (1/(3*(p:ℝ))) + 2)).le
    linarith
  set b := 1/t^10 with hb
  have b0 : 0 < b := by positivity
  have hb64 : b ≤ δ/64 := by
    have : t ≤ t^10 := le_self_pow₀ t1 (by norm_num)
    have h1 : b ≤ 1/t := one_div_le_one_div_of_le t0 this
    have h2 : 1/t ≤ 1/(64/δ) := one_div_le_one_div_of_le (by positivity) t64
    rw [one_div_div] at h2; linarith
  -- the table on the rectangle
  obtain ⟨N, hN, hN0, hNd⟩ := reduction (p := p) (M.submatrix (Subtype.val : S → X) (Subtype.val : R → Y))
    (fun x y => hl x.1 x.2 y.1 y.2)
  have key := digit_core K1 hm N (r := s+1) (hN.trans ((Matrix.rank_submatrix_le _ _ _).trans hr))
    (univ.filter fun q : S × R => (q.1.1, q.2.1) ∈ E) univ univ
    (univ_nonempty_iff.2 hS.to_subtype) (univ_nonempty_iff.2 hR.to_subtype)
    (fun q hq _ _ => hN0 _ _ (hz _ (mem_filter.1 hq).2)) δ a b δ0 δ1 ha b0 hb64 hp (by
      refine dense_univ _ _ (le_trans (le_of_eq ?_) (hd.trans (le_of_eq ?_)))
      · rw [Fintype.card_coe, Fintype.card_coe]
      · rw [← marks_top]) (d := d) (Nat.le_ceil _)
  have fac : (2:ℝ)^(-(((s:ℝ)+1)/t^12 + t^(26*c+14))) ≤
      b * (δ/4)^⌈2*(d:ℝ)/b⌉₊ / 2 * (b * (2:ℝ)^(-((s+1 : ℕ):ℝ) / t^12)) := by
    rw [factor_bits b (δ/4) _ _ b0 (by positivity)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ?_)
    have hx := digit_bits c t Λ Γ ((2^j : ℕ) : ℝ) (by linarith) Λ0 (by linarith) Γ0 (by linarith)
      (by positivity) hj'
    have hlb : Real.logb 2 (1/b) = 10 * Real.logb 2 t := by
      rw [hb, one_div_one_div, Real.logb_pow]; norm_num
    have hceil : (⌈2*(d:ℝ)/b⌉₊ : ℝ) ≤ 2*(4*(8*((2^j : ℕ) : ℝ)+((2^j : ℕ) : ℝ)^2*Γ)+3)*t^10+1 := by
      refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
      have : 2*(d:ℝ)/b = 2*d*t^10 := by rw [hb]; field_simp
      rw [this]
      have hd4 : (d:ℝ) ≤ 4*(8*((2^j : ℕ) : ℝ)+((2^j : ℕ) : ℝ)^2*Γ)+3 := hd3
      gcongr
    have := mul_le_mul_of_nonneg_right hceil Λ0
    have es : ((s+1 : ℕ):ℝ) = s+1 := by push_cast; rfl
    rw [hlb, es, neg_div, ← hΛ]; linarith
  obtain ⟨S', hS', R', hR', h1, h2, h3, h4⟩ := transfer E S R (fun x y => Divisible p (M x y))
    ((2:ℝ)^(-(((s:ℝ)+1)/t^12 + t^(26*c+14)))) ((2:ℝ)^(-(((s:ℝ)+1)/t^12 + t^(26*c+14)))) (a-4*b) (by
      obtain ⟨S₁, -, T₁, -, h1, h2, h3, h4⟩ := key
      refine ⟨S₁, T₁, ?_, ?_, fun x hx y hy => (hNd x y).1 (h3 x hx y hy), by
        unfold SymmCount.Dense marks at h4; convert h4⟩
      · rw [card_univ] at h1; exact le_trans (by gcongr) h1
      · rw [card_univ] at h2; exact le_trans (by gcongr) h2)
  have ne : ∀ {Z : Type} (A B : Finset Z), A.Nonempty →
      (2:ℝ)^(-(((s:ℝ)+1)/t^12 + t^(26*c+14))) * A.card ≤ B.card → B.Nonempty := by
    intro Z A B hA h
    have : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
    have h0 : (0:ℝ) < B.card := lt_of_lt_of_le (by positivity) h
    exact card_pos.1 (by exact_mod_cast h0)
  exact ⟨S', hS', R', hR', ne S S' hS h1, ne R R' hR h2, h1, h2, h3, h4⟩

/-- The constant of the truncation. -/
def truncA (δ ε : ℝ) : ℝ :=
  1 + Real.logb 2 (1/ε) + (2/ε+1) * Real.logb 2 (3/δ) + Real.logb 2 (6/δ)

theorem truncA_nonneg {δ ε : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1) (hε : 0 < ε) (hεδ : ε < δ/6) :
    0 ≤ truncA δ ε := by
  have a1 : 0 ≤ Real.logb 2 (1/ε) := Real.logb_nonneg (by norm_num) (by
    rw [le_div_iff₀ hε]; linarith)
  have a2 : 0 ≤ Real.logb 2 (3/δ) := Real.logb_nonneg (by norm_num) (by
    rw [le_div_iff₀ δ0]; linarith)
  have a3 : 0 ≤ Real.logb 2 (6/δ) := Real.logb_nonneg (by norm_num) (by
    rw [le_div_iff₀ δ0]; linarith)
  unfold truncA; positivity

theorem truncate_rel {s : ℕ} {X Y : Type} [Fintype X] [Fintype Y] (f : X → Fin s → ℤ)
    (g : Y → Fin s → ℤ) (U : Matrix (Fin s) (Fin s) ℤ) (hU : U.det ≠ 0) (c : ℤ) (v : ℕ) (n : ℤ)
    (hn : ¬ (p:ℤ) ∣ n) (hv : U.det = p^v * n) (l : ℕ) (hl : 0 < l) (E : Finset (X × Y))
    (S : Finset X) (R : Finset Y) (hS : S.Nonempty) (hR : R.Nonempty)
    (hE : ∀ q ∈ E, form U (f q.1) (g q.2) = c) (δ a ε : ℝ) (δ0 : 0 < δ) (δ1 : δ ≤ 1)
    (hε : 0 < ε) (hεδ : ε < δ/6) (ha : δ/2 ≤ a) (h : Dense E a S R) :
    ∃ S' ⊆ S, ∃ R' ⊆ R, S'.Nonempty ∧ R'.Nonempty ∧
      (2:ℝ)^(-(truncA δ ε * ((v:ℝ)/l+1))) * S.card ≤ S'.card ∧
      (2:ℝ)^(-(truncA δ ε * ((v:ℝ)/l+1))) * R.card ≤ R'.card ∧
      (∀ x ∈ S', ∀ y ∈ R', Local p (p^l * (form U (f x) (g y) - c))) ∧
      Dense E (a-2*ε) S' R' := by
  obtain ⟨S', hS', R', hR', h1, h2, h3, h4⟩ := truncate_core (p := p) f g U hU c v n hn hv l hl E S R
    hS hR hE a ε hε (by linarith) h
  have l0 : (0:ℝ) < l := by exact_mod_cast hl
  have a1 : 0 ≤ Real.logb 2 (1/ε) := Real.logb_nonneg (by norm_num) (by
    rw [le_div_iff₀ hε]; linarith)
  have a2 : 0 ≤ Real.logb 2 (3/δ) := Real.logb_nonneg (by norm_num) (by
    rw [le_div_iff₀ δ0]; linarith)
  have a3 : 0 ≤ Real.logb 2 (6/δ) := Real.logb_nonneg (by norm_num) (by
    rw [le_div_iff₀ δ0]; linarith)
  have vl : 0 ≤ (v:ℝ)/l := by positivity
  have b1 : (2:ℝ)^(-(truncA δ ε * ((v:ℝ)/l+1))) ≤ δ/6 := by
    have : δ/6 = (2:ℝ)^(-Real.logb 2 (6/δ)) := by
      rw [← Real.logb_inv, inv_div, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    rw [this]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ?_)
    have h5 : Real.logb 2 (6/δ) ≤ truncA δ ε := by unfold truncA; linarith [mul_nonneg (by positivity : 0 ≤ 2/ε+1) a2]
    nlinarith [truncA_nonneg δ0 δ1 hε hεδ]
  have b2 : (2:ℝ)^(-(truncA δ ε * ((v:ℝ)/l+1))) ≤ ε * (a-ε)^⌈2*((v/l : ℕ):ℝ)/ε⌉₊ / 2 := by
    have e1 : ε * (δ/3)^⌈2*((v/l : ℕ):ℝ)/ε⌉₊ / 2 =
        (2:ℝ)^(-(1 + Real.logb 2 (1/ε) + ⌈2*((v/l : ℕ):ℝ)/ε⌉₊ * Real.logb 2 (1/(δ/3)))) := by
      have := factor_bits ε (δ/3) (Real.logb 2 (1/ε)) ⌈2*((v/l : ℕ):ℝ)/ε⌉₊ hε (by positivity)
      rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), mul_one_div_cancel hε.ne',
        mul_one] at this
      rw [this]; congr 1; ring
    have h5 : ε * (δ/3)^⌈2*((v/l : ℕ):ℝ)/ε⌉₊ / 2 ≤ ε * (a-ε)^⌈2*((v/l : ℕ):ℝ)/ε⌉₊ / 2 := by
      have := pow_le_pow_left₀ (by positivity : 0 ≤ δ/3) (by linarith : δ/3 ≤ a-ε) ⌈2*((v/l : ℕ):ℝ)/ε⌉₊
      gcongr
    refine le_trans ?_ h5
    rw [e1]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ?_)
    have h6 : (⌈2*((v/l : ℕ):ℝ)/ε⌉₊ : ℝ) ≤ 2*((v:ℝ)/l)/ε + 1 := by
      refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
      have : ((v/l : ℕ):ℝ) ≤ (v:ℝ)/l := Nat.cast_div_le
      gcongr
    have e3 : (1:ℝ)/(δ/3) = 3/δ := by field_simp
    rw [e3]
    have h7 := mul_le_mul_of_nonneg_right h6 a2
    have h8 : (2*((v:ℝ)/l)/ε + 1) * Real.logb 2 (3/δ) ≤ (2/ε+1)*Real.logb 2 (3/δ) * ((v:ℝ)/l+1) := by
      have : 2*((v:ℝ)/l)/ε + 1 ≤ (2/ε+1)*((v:ℝ)/l+1) := by
        have e4 : (2/ε+1)*((v:ℝ)/l+1) = 2*((v:ℝ)/l)/ε + 1 + (2/ε + (v:ℝ)/l) := by ring
        rw [e4]; have : 0 ≤ 2/ε + (v:ℝ)/l := by positivity
        linarith
      nlinarith [mul_le_mul_of_nonneg_right this a2]
    unfold truncA
    nlinarith [mul_nonneg a1 vl, mul_nonneg a3 vl]
  have s0 : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
  have r0 : (0:ℝ) < R.card := by exact_mod_cast hR.card_pos
  have g1 : (2:ℝ)^(-(truncA δ ε * ((v:ℝ)/l+1))) * S.card ≤ S'.card := le_trans (by gcongr) h1
  have g2 : (2:ℝ)^(-(truncA δ ε * ((v:ℝ)/l+1))) * R.card ≤ R'.card :=
    le_trans (by gcongr; linarith) h2
  exact ⟨S', hS', R', hR',
    card_pos.1 (by exact_mod_cast lt_of_lt_of_le (by positivity : (0:ℝ) < _ * S.card) g1),
    card_pos.1 (by exact_mod_cast lt_of_lt_of_le (by positivity : (0:ℝ) < _ * R.card) g2), g1, g2, h3, h4⟩

end FiniteMath.SymmRect
