module

public import Review.SymmRectProof.Loss

@[expose] public section

/-! # A common rectangle for finitely many primes -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmRect
open FiniteMath.SymmCount FiniteMath.SymmPrime Finset Module Filter
open scoped Classical

/-- `ℓ = ⌈T^8⌉`. -/
def ell (s : ℕ) : ℕ := ⌈(T s)^8⌉₊

theorem T_ge (s : ℕ) : 1 ≤ T s := by
  unfold T
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
  linarith [Nat.cast_nonneg (α := ℝ) s]

theorem ell_pos (s : ℕ) : 0 < ell s :=
  Nat.ceil_pos.2 (by have := T_ge s; positivity)

theorem T_tendsto : Tendsto T atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num)).comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem T_mono {a b : ℕ} (h : a ≤ b) : T a ≤ T b := by
  unfold T
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by gcongr)

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

/-- The table `x^T U⁻¹ y - c`. -/
def table (f : X → Fin n → ℤ) (g : Y → Fin n → ℤ) (U : Matrix (Fin n) (Fin n) ℤ) (c : ℤ) :
    Matrix X Y ℚ := fun x y => form U (f x) (g y) - c

theorem table_rank (f : X → Fin n → ℤ) (g : Y → Fin n → ℤ) (U : Matrix (Fin n) (Fin n) ℤ) (c : ℤ)
    (a : ℚ) : (a • table f g U c).rank ≤ n + 1 := by
  refine (rank_smul _ _).trans ?_
  have : table f g U c =
      (Matrix.of fun (x : X) (o : Fin n ⊕ Unit) => Sum.elim (fun i => (f x i : ℚ)) (fun _ => -(c:ℚ)) o) *
      (Matrix.of fun (o : Fin n ⊕ Unit) (y : Y) => Sum.elim (fun i => sol U (g y) i) (fun _ => 1) o) := by
    ext x y
    simp [table, form, Matrix.mul_apply, dotProduct, sub_eq_add_neg]
  rw [this]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
  simp

/-- The digits from `j` down to `0`. -/
theorem digits_down (f : X → Fin n → ℤ) (g : Y → Fin n → ℤ) (U : Matrix (Fin n) (Fin n) ℤ) (c : ℤ)
    (δ β L : ℝ) (hβ : 0 ≤ β) (E : Finset (X × Y))
    (hstep : ∀ (S : Finset X) (R : Finset Y), S.Nonempty → R.Nonempty →
      ∀ a : ℝ, δ/2 ≤ a → SymmCount.Dense E a S R → ∀ M : Matrix X Y ℚ, M.rank ≤ n+1 →
      (∀ x ∈ S, ∀ y ∈ R, Local p (M x y)) → (∀ q ∈ E, M q.1 q.2 = 0) →
      ∃ S' ⊆ S, ∃ R' ⊆ R, S'.Nonempty ∧ R'.Nonempty ∧
        (2:ℝ)^(-L) * S.card ≤ S'.card ∧ (2:ℝ)^(-L) * R.card ≤ R'.card ∧
        (∀ x ∈ S', ∀ y ∈ R', Divisible p (M x y)) ∧ SymmCount.Dense E (a - β) S' R')
    (hE : ∀ q ∈ E, form U (f q.1) (g q.2) = c) :
    ∀ (j : ℕ) (S : Finset X) (R : Finset Y), S.Nonempty → R.Nonempty →
      ∀ a : ℝ, δ/2 + j*β ≤ a → SymmCount.Dense E a S R →
      (∀ x ∈ S, ∀ y ∈ R, Divisible p (p^j * (form U (f x) (g y) - c))) →
      ∃ S' ⊆ S, ∃ R' ⊆ R, S'.Nonempty ∧ R'.Nonempty ∧
        (2:ℝ)^(-(j*L)) * S.card ≤ S'.card ∧ (2:ℝ)^(-(j*L)) * R.card ≤ R'.card ∧
        (∀ x ∈ S', ∀ y ∈ R', Divisible p (form U (f x) (g y) - c)) ∧
        SymmCount.Dense E (a - j*β) S' R' := by
  intro j
  induction j with
  | zero =>
    intro S R hS hR a ha hd h
    exact ⟨S, subset_rfl, R, subset_rfl, hS, hR, by simp, by simp,
      fun x hx y hy => by simpa using h x hx y hy, by simpa using hd⟩
  | succ j ih =>
    intro S R hS hR a ha hd h
    have p0 : (p:ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    push_cast at ha
    have jb : 0 ≤ (j:ℝ)*β := by positivity
    obtain ⟨S₁, hS₁, R₁, hR₁, nS, nR, h1, h2, h3, h4⟩ := hstep S R hS hR a (by linarith) hd
      ((p^j : ℚ) • table f g U c) (table_rank f g U c _) (fun x hx y hy => by
        obtain ⟨r, hr, e⟩ := h x hx y hy
        have : p^j * (form U (f x) (g y) - c) = r := by
          apply mul_left_cancel₀ p0; rw [← e, pow_succ]; ring
        change Local p (p^j * (form U (f x) (g y) - c))
        rw [this]; exact hr) (fun q hq => by
        change (p^j:ℚ) * (form U (f q.1) (g q.2) - c) = 0
        rw [hE q hq, sub_self, mul_zero])
    obtain ⟨S₂, hS₂, R₂, hR₂, mS, mR, g1, g2, g3, g4⟩ := ih S₁ R₁ nS nR (a - β) (by linarith) h4 h3
    have e : (2:ℝ)^(-(((j+1 : ℕ):ℝ)*L)) = (2:ℝ)^(-(j*L)) * (2:ℝ)^(-L) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    refine ⟨S₂, hS₂.trans hS₁, R₂, hR₂.trans hR₁, mS, mR, ?_, ?_, g3, ?_⟩
    · rw [e, mul_assoc]; exact le_trans (by gcongr) g1
    · rw [e, mul_assoc]; exact le_trans (by gcongr) g2
    · refine g4.mono (le_of_eq ?_); push_cast; ring

/-- The bits lost at one prime. -/
def primeLoss (A₀ A : ℝ) (c : ℕ) (s : ℕ) : ℝ :=
  A * (A₀*s*T s/(T s)^8 + 1) + ((T s)^8+2) * (((s:ℝ)+1)/(T s)^12 + (T s)^c)

theorem val_bound (d : ℤ) (hd : d ≠ 0) : ∃ (v : ℕ) (m : ℤ), ¬ (p:ℤ) ∣ m ∧ d = p^v * m ∧
    (v:ℝ) ≤ Real.logb 2 |(d:ℝ)| := by
  have hp := Fact.out (p := p.Prime)
  have hfin : FiniteMultiplicity (p:ℤ) d :=
    Int.finiteMultiplicity_iff.2 ⟨by simpa using hp.one_lt.ne', hd⟩
  obtain ⟨m, hm, h2⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  refine ⟨_, m, h2, hm, ?_⟩
  set v := multiplicity (p:ℤ) d
  have m0 : m ≠ 0 := fun h => h2 (h ▸ dvd_zero _)
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
  have : (2:ℤ)^v ≤ |d| := by
    rw [hm, abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ (p:ℤ)^v)]
    have h3 : (2:ℤ)^v ≤ (p:ℤ)^v := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.two_le) _
    have h4 : 1 ≤ |m| := Int.one_le_abs m0
    nlinarith [pow_pos (by norm_num : (0:ℤ) < 2) v]
  exact_mod_cast this

/-- All digits at one prime. The size `s` in the losses may exceed the order `n` of `U`. -/
theorem prime_step (p : ℕ) [Fact p.Prime] (C : ℕ) (hFR : FiniteMath.SymmCount.FreimanRuzsa p C)
    (δ η A₀ : ℝ) (δ0 : 0 < δ) (δ1 : δ ≤ 1) (hp : 4/δ < p) (η0 : 0 < η) (hη : η < δ) :
    ∃ (A : ℝ) (c : ℕ) (t₀ : ℝ), 0 ≤ A ∧ ∀ s : ℕ, t₀ ≤ T s → ∀ (n : ℕ), n ≤ s →
      ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Fin n → ℤ) (g : Y → Fin n → ℤ)
      (U : Matrix (Fin n) (Fin n) ℤ), U.det ≠ 0 → Real.logb 2 |(U.det:ℝ)| ≤ A₀*s*T s →
      ∀ (c' : ℤ) (E : Finset (X × Y)), (∀ q ∈ E, form U (f q.1) (g q.2) = c') →
      ∀ (S : Finset X) (R : Finset Y), S.Nonempty → R.Nonempty → ∀ a : ℝ, δ/2 + η ≤ a →
      SymmCount.Dense E a S R →
      ∃ S' ⊆ S, ∃ R' ⊆ R, S'.Nonempty ∧ R'.Nonempty ∧
        (2:ℝ)^(-(primeLoss A₀ A c s)) * S.card ≤ S'.card ∧
        (2:ℝ)^(-(primeLoss A₀ A c s)) * R.card ≤ R'.card ∧
        (∀ x ∈ S', ∀ y ∈ R', Divisible p (form U (f x) (g y) - c')) ∧
        SymmCount.Dense E (a - η) S' R' := by
  obtain ⟨c, t₀, ht₀, H⟩ := digit_rel p C hFR δ δ0 δ1 hp
  have ε0 : 0 < η/8 := by positivity
  have εδ : η/8 < δ/6 := by linarith
  refine ⟨truncA δ (η/8), c, t₀ + 16/η, truncA_nonneg δ0 δ1 ε0 εδ,
    fun s hs n hn X Y _ _ f g U hU hdet c' E hE S R hS hR a ha hd => ?_⟩
  have h16 : 0 < 16/η := by positivity
  have t1 := T_ge s
  set t := T s with ht
  have t0 : 0 < t := by linarith
  obtain ⟨v, m, hm, hv, hvb⟩ := val_bound (p := p) U.det hU
  have l0 := ell_pos s
  obtain ⟨S₁, hS₁, R₁, hR₁, nS, nR, h1, h2, h3, h4⟩ := truncate_rel (p := p) f g U hU c' v m hm hv
    (ell s) l0 E S R hS hR hE δ a (η/8) δ0 δ1 ε0 εδ (by linarith) hd
  set β := 4*(1/t^10) with hβ
  have β0 : 0 ≤ β := by positivity
  have hell : (ell s : ℝ) ≤ t^8 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hell' : t^8 ≤ (ell s : ℝ) := Nat.le_ceil _
  have hlb : ((ell s + 1 : ℕ):ℝ) * β ≤ 3*η/4 := by
    push_cast
    have : (ell s + 1 : ℝ) ≤ 3*t^8 := by
      have := one_le_pow₀ t1 (n := 8); linarith
    calc (ell s + 1 : ℝ)*β ≤ 3*t^8*β := by gcongr
      _ = 12/t^2 := by rw [hβ]; field_simp; norm_num
      _ ≤ 12/t := div_le_div_of_nonneg_left (by norm_num) t0 (by nlinarith)
      _ ≤ 12/(16/η) := div_le_div_of_nonneg_left (by norm_num) h16 (by linarith)
      _ = 3*η/4 := by field_simp; norm_num
  obtain ⟨S₂, hS₂, R₂, hR₂, mS, mR, g1, g2, g3, g4⟩ := digits_down (p := p) f g U c' δ β
    (((s:ℝ)+1)/t^12 + t^c) β0 E (fun S R hS hR a ha hd M hM => H s (by linarith) X Y E S R hS hR a
      ha hd M (hM.trans (by omega))) hE (ell s + 1) S₁ R₁ nS nR (a - 2*(η/8)) (by linarith) h4
    (fun x hx y hy => ⟨_, h3 x hx y hy, by rw [pow_succ]; ring⟩)
  have L0 : 0 ≤ ((s:ℝ)+1)/t^12 + t^c := by positivity
  have loss : (2:ℝ)^(-(primeLoss A₀ (truncA δ (η/8)) c s)) ≤
      (2:ℝ)^(-(((ell s + 1 : ℕ):ℝ) * (((s:ℝ)+1)/t^12 + t^c))) *
        (2:ℝ)^(-(truncA δ (η/8) * ((v:ℝ)/ell s+1))) := by
    rw [← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have a1 : ((ell s + 1 : ℕ):ℝ) * (((s:ℝ)+1)/t^12 + t^c) ≤ (t^8+2) * (((s:ℝ)+1)/t^12 + t^c) := by
      gcongr; push_cast; linarith
    have a2 : (v:ℝ)/ell s ≤ A₀*s*t/t^8 := by
      have : (v:ℝ) ≤ A₀*s*t := hvb.trans hdet
      exact div_le_div₀ ((Nat.cast_nonneg v).trans this) this (by positivity) hell'
    have a3 : truncA δ (η/8) * ((v:ℝ)/ell s+1) ≤ truncA δ (η/8) * (A₀*s*t/t^8+1) :=
      mul_le_mul_of_nonneg_left (by linarith) (truncA_nonneg δ0 δ1 ε0 εδ)
    unfold primeLoss; rw [← ht]; linarith
  refine ⟨S₂, hS₂.trans hS₁, R₂, hR₂.trans hR₁, mS, mR, ?_, ?_, g3, g4.mono (by linarith)⟩
  · calc _ ≤ _ := mul_le_mul_of_nonneg_right loss (Nat.cast_nonneg _)
      _ ≤ _ := by rw [mul_assoc]; exact le_trans (by gcongr) g1
  · calc _ ≤ _ := mul_le_mul_of_nonneg_right loss (Nat.cast_nonneg _)
      _ ≤ _ := by rw [mul_assoc]; exact le_trans (by gcongr) g2

end FiniteMath.SymmRect
