module

public import Review.ExpansionSecondProof.SmallPrimes
public import Review.ExpansionSecondProof.LargePrimes
public import Review.ExpansionProof.Quotient

@[expose] public section

/-! # The probability of a large denominator -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Filter Topology
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight)

/-- Multiply prime factors until the product first reaches Z. -/
theorem exists_divisor_between {Z P : ℝ} (hZ : 1 ≤ Z) (hP : 1 ≤ P) :
    ∀ n : ℕ, n ≠ 0 → Z ≤ n → (∀ p, p.Prime → p ∣ n → (p : ℝ) ≤ P) →
      ∃ d, d ∣ n ∧ Z ≤ d ∧ (d : ℝ) ≤ P * Z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn hZn hprimes
  by_cases h : (n : ℝ) ≤ P * Z
  · exact ⟨n, dvd_rfl, hZn, h⟩
  push Not at h
  have hn1 : 1 < n := by
    have : (1:ℝ) < n := lt_of_le_of_lt (by nlinarith) h
    exact_mod_cast this
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hpd := Nat.minFac_dvd n
  have hpP := hprimes _ hp hpd
  have hpos : 0 < n / n.minFac := Nat.div_pos (Nat.minFac_le (by omega)) hp.pos
  have hmul : (n : ℝ) = ((n / n.minFac : ℕ) : ℝ) * n.minFac := by
    exact_mod_cast (Nat.div_mul_cancel hpd).symm
  have hp₀ : (0:ℝ) < n.minFac := by exact_mod_cast hp.pos
  have h₁ : Z ≤ ((n / n.minFac : ℕ) : ℝ) := by
    by_contra! hc
    have : (n:ℝ) ≤ Z * P := by
      rw [hmul]
      exact mul_le_mul hc.le hpP hp₀.le (by linarith)
    linarith
  obtain ⟨d, hd, h₂⟩ := ih _ (Nat.div_lt_self (by omega) hp.one_lt) hpos.ne' h₁
    fun p hp' hpd' => hprimes p hp' (hpd'.trans (Nat.div_dvd_of_dvd hpd))
  exact ⟨d, hd.trans (Nat.div_dvd_of_dvd hpd), h₂⟩

/-- The parts of an integer on the primes up to D and above D. -/
theorem exists_split (D : ℕ) : ∀ n : ℕ, n ≠ 0 → ∃ s l, n = s * l ∧
    (∀ p, p.Prime → p ∣ s → p ≤ D) ∧ ∀ p, p.Prime → p ∣ l → D < p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hpd := Nat.minFac_dvd n
    have hpos : 0 < n / n.minFac := Nat.div_pos (Nat.minFac_le (by omega)) hp.pos
    obtain ⟨s, l, hsl, hs, hl⟩ := ih _ (Nat.div_lt_self (by omega) hp.one_lt) hpos.ne'
    have hmul : n = s * l * n.minFac := by rw [← hsl, Nat.div_mul_cancel hpd]
    rcases Nat.lt_or_ge D n.minFac with hD | hD
    · refine ⟨s, l * n.minFac, by rw [← mul_assoc]; exact hmul, hs, fun p hp' h => ?_⟩
      rcases (hp'.dvd_mul).mp h with h | h
      · exact hl p hp' h
      · rw [(Nat.prime_dvd_prime_iff_eq hp' hp).mp h]; exact hD
    · refine ⟨s * n.minFac, l, by rw [mul_right_comm]; exact hmul, fun p hp' h => ?_, hl⟩
      rcases (hp'.dvd_mul).mp h with h | h
      · exact hs p hp' h
      · rw [(Nat.prime_dvd_prime_iff_eq hp' hp).mp h]; exact hD
  · have : n = 1 := by omega
    refine ⟨1, 1, by rw [this], fun p hp h => ?_, fun p hp h => ?_⟩ <;>
      exact absurd (Nat.dvd_one.mp h) hp.ne_one

/-- An exponent above exp(0.66m) has a divisor in one of the two lists. -/
theorem order_cases {D m n : ℕ} (hD : 1 ≤ D) (hm : 0 < m) (hn : n ≠ 0)
    (h : Real.exp (0.66 * m) ≤ n) :
    (∃ q, q ∣ n ∧ SmallOrder D m q) ∨
      ∃ q, q ∣ n ∧ Large D m q ∧ Real.exp (0.31 * m) ≤ q := by
  have hm₀ : (0:ℝ) < m := by exact_mod_cast hm
  have hZ : (1:ℝ) < Real.exp (0.31 * m) := Real.one_lt_exp_iff.mpr (by positivity)
  obtain ⟨s, l, rfl, hs, hl⟩ := exists_split D n hn
  have hs₀ : s ≠ 0 := left_ne_zero_of_mul hn
  have hl₀ : l ≠ 0 := right_ne_zero_of_mul hn
  by_cases h₁ : Real.exp (0.31 * m) ≤ s
  · left
    obtain ⟨d, hd, h₂, h₃⟩ := exists_divisor_between hZ.le
      (show (1:ℝ) ≤ D by exact_mod_cast hD) s hs₀ h₁
      fun p hp hpd => by exact_mod_cast hs p hp hpd
    exact ⟨d, hd.trans (dvd_mul_right _ _), fun h0 => hs₀ (by
      rw [h0] at hd; exact Nat.eq_zero_of_zero_dvd hd), fun p hp hpd => hs p hp (hpd.trans hd),
      h₂, h₃⟩
  · right
    push Not at h₁
    have h₂ : Real.exp (0.31 * m) ≤ l := by
      by_contra! hc
      push_cast at h
      have h₃ : (s:ℝ) * l ≤ Real.exp (0.31*m) * Real.exp (0.31*m) :=
        mul_le_mul h₁.le hc.le (Nat.cast_nonneg _) (Real.exp_pos _).le
      rw [← Real.exp_add] at h₃
      have := Real.exp_le_exp.mp (h.trans h₃)
      linarith
    by_cases hbig : ∃ p, p.Prime ∧ p ∣ l ∧ Real.exp (0.31 * m) ≤ p
    · obtain ⟨p, hp, hpl, hge⟩ := hbig
      refine ⟨p, hpl.trans (dvd_mul_left _ _), ⟨hp.one_lt, fun r hr hrp => ?_, Or.inl hp⟩, hge⟩
      rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp hrp]
      exact hl p hp hpl
    · push Not at hbig
      obtain ⟨d, hd, h₃, h₄⟩ := exists_divisor_between hZ.le hZ.le l hl₀ h₂
        fun p hp hpd => (hbig p hp hpd).le
      refine ⟨d, hd.trans (dvd_mul_left _ _), ⟨?_, fun p hp hpd => hl p hp (hpd.trans hd),
        Or.inr ?_⟩, h₃⟩
      · have : (1:ℝ) < d := hZ.trans_le h₃
        exact_mod_cast this
      · refine h₄.trans_eq ?_
        rw [← Real.exp_add]; congr 1; ring

variable {m : ℕ}

/-- A large denominator in terms of the letters. -/
def BigDenominator (x : Arr m) : Prop := FiniteMath.Boundary.largeExponent 0.66 (matZ (tr x))

/-- An integral witness gives primitive residues at every divisor. -/
theorem primZ_of_primitive {q : ℕ} {v : Fin m → ℤ} (h : FiniteMath.Boundary.primitive q v) {d : ℕ}
    (hd : d ∣ q) : PrimZ d v := by
  obtain ⟨c, hc⟩ := h
  intro p hp hpd
  by_contra! hcon
  have h₁ : (p : ℤ) ∣ ∑ i, v i * c i := dvd_sum fun i _ => (hcon i).mul_right _
  have h₂ : (p : ℤ) ∣ (∑ i, v i * c i) - 1 := (Int.natCast_dvd_natCast.mpr (hpd.trans hd)).trans hc
  have h₃ : (p : ℤ) ∣ 1 := by
    have := dvd_sub h₁ h₂
    rwa [sub_sub_cancel] at this
  have := Int.natCast_dvd_natCast.mp (by exact_mod_cast h₃ : (p:ℤ) ∣ ((1:ℕ):ℤ))
  exact hp.ne_one (Nat.dvd_one.mp this)

theorem primV_of_primZ {q : ℕ} {v : Fin m → ℤ} (h : PrimZ q v) :
    PrimV (fun i => (v i : ZMod q)) := by
  intro p hp hd h0
  obtain ⟨i, hi⟩ := h p hp hd
  apply hi
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have := congrFun h0 i
  unfold red at this
  rwa [map_intCast] at this

theorem big_cases {D : ℕ} (hD : 1 ≤ D) (hm : 0 < m) {x : Arr m} (hx : BigDenominator x) :
    SmallElig D x ∨ LargeOrder D x := by
  have hfull : FullRow (tr x) := hx.1
  have hfin := hx.1.finite_columnQuotient
  set n := AddMonoid.exponent (FiniteMath.Boundary.ColumnQuotient (matZ (tr x)))
  have hn₀ : n ≠ 0 := AddMonoid.exponent_ne_zero_of_finite
  have hn : Real.exp (0.66 * m) ≤ n := hx.le_quotient_exponent
  obtain ⟨v, hv, hk⟩ := (hx.1.deficient_iff_dvd_exponent (Nat.pos_of_ne_zero hn₀)).mpr dvd_rfl
  have hhit : ∀ j, ((n:ℕ) : ℤ) ∣ dot v (x j) := hk
  rcases order_cases hD hm hn₀ hn with ⟨q, hqn, hq⟩ | ⟨q, hqn, hq, hge⟩
  · left
    have : NeZero q := ⟨hq.ne_zero⟩
    obtain ⟨w, hw, hwr⟩ := exists_box fun i => (v i : ZMod q)
    refine ⟨q, hq, w, hw, by rw [hwr]; exact primV_of_primZ (primZ_of_primitive hv hqn),
      fun j => ?_⟩
    rw [hwr, ← hit_iff_test]
    exact (Int.natCast_dvd_natCast.mpr hqn).trans (hhit j)
  · right
    exact ⟨hfull, q, v, ⟨hq, hge, primZ_of_primitive hv hqn⟩,
      fun j => (Int.natCast_dvd_natCast.mpr hqn).trans (hhit j)⟩

/-- The denominator bound, uniformly over laws near the fair signs. -/
theorem big_denominator {η : ℝ} (hη : 0 < η) : ∃ w > 0, ∀ᶠ m : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ →
    ρ ≤ w → |δ| ≤ w →
      mass (weight fun _ : Fin (m+1) => origCol ρ δ m) BigDenominator ≤
        Real.exp (-((cost - η) * m)) := by
  obtain ⟨D₀, hlarge⟩ := large_primes
  let D := max D₀ 2
  have hD : 2 ≤ D := le_max_right _ _
  obtain ⟨r₀, hr₀, hsmall⟩ := small_primes hD
  refine ⟨min r₀ (1/10^11), lt_min hr₀ (by norm_num), ?_⟩
  have hcost := cost_lt
  filter_upwards [hsmall, hlarge D (le_max_left _ _) (η/2) (by linarith), eventually_gt_atTop 0,
    eventually_poly_le 2 0 (show 0 < min (η/2) 0.001 from lt_min (by linarith) (by norm_num))]
    with m h₁ h₂ hm h₃ ρ δ hρ hρ' hδ
  simp only [pow_zero, mul_one] at h₃
  have hm₀ : (0:ℝ) < m := by exact_mod_cast hm
  have h₁ := h₁ ρ δ hρ (hρ'.trans (min_le_left _ _)) (hδ.trans (min_le_left _ _))
  have hN : Near0 ρ δ := ⟨hρ, hρ'.trans (min_le_right _ _), hδ.trans (min_le_right _ _)⟩
  have h₂ := h₂ ρ δ hN
  have hlaw := Law.weight (ι := Fin (m+1)) fun _ => hN.lawCol m
  refine (mass_mono hlaw.nonneg fun x hx => big_cases (by omega : 1 ≤ D) hm hx).trans
    ((mass_or_le hlaw.nonneg _ _).trans ((add_le_add h₁ h₂).trans ?_))
  set t := min (η/2) 0.001
  have ht₁ : t ≤ η/2 := min_le_left _ _
  have ht₂ : t ≤ 0.001 := min_le_right _ _
  have hsum : ∀ a : ℝ, (cost - η) + t ≤ a →
      2 * Real.exp (-(a * m)) ≤ Real.exp (-((cost - η) * m)) := by
    intro a ha
    calc 2 * Real.exp (-(a*m)) ≤ Real.exp (t*m) * Real.exp (-(a*m)) :=
          mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le
      _ = Real.exp (t*m + -(a*m)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by
          have := mul_le_mul_of_nonneg_right ha hm₀.le; linarith)
  have h₄ := hsum 0.3 (by linarith)
  have h₅ := hsum (cost - η/2) (by linarith)
  linarith

end FiniteMath.SecondTerm
end
