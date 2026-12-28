module

public import Review.SymmCatalogueProof.Theorem

@[expose] public section

/-! # Failure of log-concavity near the crossing -/

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical

theorem slope_gap (a : ℕ → ℝ) (c : ℕ) (D : ℝ) (h : ℕ) (hc : h ≤ c)
    (hD : ∀ r : ℕ, c < r + h → r < c + h → a (r+1) - 2*a r + a (r-1) ≤ D) :
    ∀ i : ℕ, i < h → (a (c+i+1) - a (c+i)) - (a (c-i) - a (c-i-1)) ≤ (2*i+1)*D := by
  intro i
  induction i with
  | zero =>
    intro hi
    have := hD c (by omega) (by omega)
    simp only [Nat.cast_zero, add_zero, Nat.sub_zero]
    linarith
  | succ i ih =>
    intro hi
    have h0 := ih (by omega)
    have h1 := hD (c+i+1) (by omega) (by omega)
    have h2 := hD (c-i-1) (by omega) (by omega)
    have e1 : c+i+1-1 = c+i := by omega
    have e2 : c-i-1+1 = c-i := by omega
    have e3 : c-(i+1) = c-i-1 := by omega
    rw [e1] at h1
    rw [e2] at h2
    rw [e3, ← add_assoc]
    push_cast
    linarith

theorem second_sum (a : ℕ → ℝ) (c : ℕ) (D : ℝ) (h : ℕ) (hc : h ≤ c)
    (hD : ∀ r : ℕ, c < r + h → r < c + h → a (r+1) - 2*a r + a (r-1) ≤ D) :
    ∀ i : ℕ, i ≤ h → a (c+i) + a (c-i) - 2*a c ≤ (i:ℝ)^2*D := by
  intro i
  induction i with
  | zero => intro _; simp; linarith
  | succ i ih =>
    intro hi
    have h0 := ih (by omega)
    have h1 := slope_gap a c D h hc hD i (by omega)
    have e3 : c-(i+1) = c-i-1 := by omega
    rw [e3, ← add_assoc]
    push_cast
    linarith

theorem lead_bend {n c h : ℝ} (n0 : 0 ≤ n) (h0 : 0 ≤ h) (h1 : c ≤ 4*n/5) (h2 : 4*n/5 - 1 ≤ c)
    (c0 : 0 ≤ c) :
    h*(n/2 - 5/4) - n ≤ lead n (c+h) + lead n (c-h) - 2*lead n c := by
  have e1 : (c+h)^2/2 ≤ lead n (c+h) := le_max_left _ _
  have e2 : n*(c-h)/2 - (c-h)^2/8 ≤ lead n (c-h) := le_max_right _ _
  have e3 : lead n c = n*c/2 - c^2/8 := by
    unfold lead
    refine max_eq_right ?_
    nlinarith [mul_nonneg c0 (sub_nonneg.2 h1)]
  rw [e3]
  nlinarith [mul_nonneg c0 (sub_nonneg.2 h2), mul_nonneg h0 (sub_nonneg.2 h2), sq_nonneg h]

/-- One scale: near the crossing some second difference is at least `D`. -/
theorem bend_exists (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf)
    (hollow exactRank : Bool) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1/20) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ r : ℕ, |(r:ℝ) - 4*n/5| ≤ 3*δ*n ∧ 1 ≤ r ∧
      0 < (family n r hollow exactRank).card ∧
      (2:ℝ)^(1/(16*δ)) * ((family n r hollow exactRank).card:ℝ)^2 ≤
        (family n (r-1) hollow exactRank).card * (family n (r+1) hollow exactRank).card := by
  obtain ⟨t₀, ht⟩ := (count_theorem p Cf hFR).2.1 (δ/16) (by positivity)
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (max (17/δ) (max 20 (2*t₀+2)))
  refine ⟨n₁, fun n hn => ?_⟩
  have nn : (n₁:ℝ) ≤ n := by exact_mod_cast hn
  have a1 : 17/δ < n := lt_of_lt_of_le ((le_max_left _ _).trans_lt hn₁) nn
  have a2 : (20:ℝ) < n := lt_of_lt_of_le (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn₁) nn
  have a3 : (2*t₀+2:ℝ) < n := lt_of_lt_of_le (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hn₁) nn
  have a1' : 17 < δ*n := by rwa [div_lt_iff₀ hδ, mul_comm] at a1
  have n20 : 20 < n := by exact_mod_cast a2
  set a : ℕ → ℝ := fun r => Real.logb 2 (family n r hollow exactRank).card with ha
  set c := 4*n/5 with hcdef
  have c1 : (c:ℝ) ≤ 4*n/5 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : c*5 ≤ 4*n)
  have c2 : 4*(n:ℝ)/5 - 1 ≤ c := by
    have : (4*n:ℝ) ≤ 5*c+5 := by exact_mod_cast (by omega : 4*n ≤ 5*c+5)
    linarith
  obtain ⟨h, h1, h2⟩ : ∃ h : ℕ, δ*n ≤ h ∧ (h:ℝ) ≤ 2*(δ*n) :=
    ⟨⌈δ*n⌉₊, Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ δ*n)]⟩
  have h3 : (h:ℝ) ≤ n/10 := by nlinarith
  have hcn : (c:ℝ) + h ≤ n := by linarith
  have hcn' : c + h ≤ n := by exact_mod_cast hcn
  have hch : (n:ℝ)/2 ≤ c - h := by linarith
  have hhc : h ≤ c := by
    have : (h:ℝ) ≤ c := by linarith
    exact_mod_cast this
  have range : ∀ r : ℕ, c ≤ r + h → r ≤ c + h → (n:ℝ)/2 ≤ r ∧ t₀ ≤ r ∧ r ≤ n := by
    intro r hr hr'
    have b1 : (c:ℝ) ≤ r + h := by exact_mod_cast hr
    have b2 : (n:ℝ)/2 ≤ r := by linarith
    refine ⟨b2, ?_, hr'.trans hcn'⟩
    have : (t₀:ℝ) ≤ r := by linarith
    exact_mod_cast this
  have near : ∀ r : ℕ, c ≤ r + h → r ≤ c + h → |a r - lead n r| ≤ δ/16*(n:ℝ)^2 := by
    intro r hr hr'
    obtain ⟨b1, b2, b3⟩ := range r hr hr'
    refine (ht n r hollow exactRank b2 b3).trans ?_
    have : (r:ℝ) ≤ n := by exact_mod_cast b3
    have : (n:ℝ)*r ≤ (n:ℝ)^2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have pos : ∀ r : ℕ, c ≤ r + h → r ≤ c + h → 0 < (family n r hollow exactRank).card := by
    intro r hr hr'
    rcases Nat.eq_zero_or_pos (family n r hollow exactRank).card with h0 | h0
    · exfalso
      have b := near r hr hr'
      have b1 := (range r hr hr').1
      simp only [ha] at b
      rw [h0, Nat.cast_zero, Real.logb_zero, zero_sub, abs_neg] at b
      have b4 : (r:ℝ)^2/2 ≤ lead n r := le_max_left _ _
      have := (le_abs_self _).trans b
      nlinarith
    · exact h0
  have Dne : 0 < 1/(16*δ) := by positivity
  by_contra hcon
  push Not at hcon
  have small : ∀ r : ℕ, c < r + h → r < c + h → a (r+1) - 2*a r + a (r-1) ≤ 1/(16*δ) := by
    intro r hr hr'
    have p0 := pos r hr.le hr'.le
    have p1 := pos (r+1) (by omega) (by omega)
    have p2 := pos (r-1) (by omega) (by omega)
    have r1 : 1 ≤ r := by omega
    have b1 : (r:ℝ) ≤ c + h := by exact_mod_cast hr'.le
    have b2 : (c:ℝ) ≤ r + h := by exact_mod_cast hr.le
    have q := hcon r (abs_le.2 ⟨by linarith, by linarith⟩) r1 p0
    have q0 : (0:ℝ) < (family n r hollow exactRank).card := by exact_mod_cast p0
    have q1 : (0:ℝ) < (family n (r+1) hollow exactRank).card := by exact_mod_cast p1
    have q2 : (0:ℝ) < (family n (r-1) hollow exactRank).card := by exact_mod_cast p2
    have := Real.logb_lt_logb one_lt_two (mul_pos q2 q1) q
    rw [Real.logb_mul q2.ne' q1.ne', Real.logb_mul (by positivity) (by positivity),
      Real.logb_rpow two_pos (by norm_num), Real.logb_pow] at this
    push_cast at this
    simp only [ha]
    linarith
  have up := second_sum a c _ h hhc small h le_rfl
  have lo := lead_bend (n := n) (c := c) (h := h) (by positivity) (by positivity) c1 c2 (by positivity)
  have z1 := (abs_le.1 (near (c+h) (by omega) (by omega))).1
  have z2 := (abs_le.1 (near (c-h) (by omega) (by omega))).1
  have z3 := (abs_le.1 (near c (by omega) (by omega))).2
  rw [Nat.cast_add] at z1
  rw [Nat.cast_sub hhc] at z2
  have u1 : (h:ℝ)^2*(1/(16*δ)) ≤ h*n/8 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) h)]
  have u2 : δ/4*(n:ℝ)^2 ≤ h*n/4 := by nlinarith
  have u3 : (h:ℝ)*(5/4) ≤ h*n/16 := by nlinarith
  have u4 : (n:ℝ) < h*n/16 := by nlinarith
  linarith

theorem log_concavity_fails (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf)
    (hollow exactRank : Bool) :
    ∃ r : ℕ → ℕ, Filter.Tendsto (fun n => (r n:ℝ)/n) Filter.atTop (nhds (4/5)) ∧
      Filter.Tendsto (fun n => ((family n (r n - 1) hollow exactRank).card *
        (family n (r n + 1) hollow exactRank).card : ℝ) /
          ((family n (r n) hollow exactRank).card : ℝ)^2) Filter.atTop Filter.atTop := by
  let P : ℕ → ℕ → ℕ → Prop := fun n k r => |(r:ℝ)/n - 4/5| ≤ 1/((k:ℝ)+1) ∧
    (k:ℝ) ≤ ((family n (r - 1) hollow exactRank).card *
        (family n (r + 1) hollow exactRank).card : ℝ) / ((family n r hollow exactRank).card : ℝ)^2
  have step : ∀ k : ℕ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∃ r, P n k r := by
    intro k
    have k0 : (0:ℝ) < 20*(k+1) := by positivity
    obtain ⟨n₀, h⟩ := bend_exists p Cf hFR hollow exactRank (1/(20*(k+1))) (by positivity)
      (one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
    refine ⟨n₀+1, fun n hn => ?_⟩
    obtain ⟨r, h1, _, h3, h4⟩ := h n (by omega)
    have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    refine ⟨r, ?_, ?_⟩
    · have : (r:ℝ)/n - 4/5 = ((r:ℝ) - 4*n/5)/n := by field_simp
      rw [this, abs_div, abs_of_pos n0, div_le_iff₀ n0]
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ n0.le)
      rw [mul_one_div, div_le_div_iff₀ k0 (by positivity)]
      nlinarith
    · rw [le_div_iff₀ (by positivity)]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h4
      have e : (1:ℝ)/(16*(1/(20*(k+1)))) = 5/4*(k+1) := by field_simp; norm_num
      rw [e]
      calc (k:ℝ) ≤ 2^k := by exact_mod_cast Nat.lt_two_pow_self.le
        _ = (2:ℝ)^(k:ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have mono : ∀ n k k' r, k ≤ k' → P n k' r → P n k r := by
    rintro n k k' r hk ⟨h1, h2⟩
    have hk' : (k:ℝ) ≤ k' := by exact_mod_cast hk
    exact ⟨h1.trans (one_div_le_one_div_of_le (by positivity) (by linarith)), hk'.trans h2⟩
  let g : ℕ → ℕ := fun n => Nat.findGreatest (fun k => ∃ r, P n k r) n
  let R : ℕ → ℕ := fun n => if h : ∃ r, P n (g n) r then h.choose else 0
  have large : ∀ k : ℕ, ∀ᶠ n in Filter.atTop, P n k (R n) := by
    intro k
    obtain ⟨n₀, h⟩ := step k
    filter_upwards [Filter.eventually_ge_atTop (max n₀ k)] with n hn
    have h1 := h n (le_of_max_le_left hn)
    have h2 : k ≤ g n := Nat.le_findGreatest (le_of_max_le_right hn) h1
    have h3 : ∃ r, P n (g n) r :=
      Nat.findGreatest_spec (P := fun k => ∃ r, P n k r) (le_of_max_le_right hn) h1
    have h4 : R n = h3.choose := by simp only [R]; exact dif_pos h3
    rw [h4]
    exact mono n k _ _ h2 h3.choose_spec
  refine ⟨R, ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    filter_upwards [large k] with n hn
    rw [Real.dist_eq]
    exact hn.1.trans_lt hk
  · rw [Filter.tendsto_atTop]
    intro b
    obtain ⟨k, hk⟩ := exists_nat_ge b
    filter_upwards [large k] with n hn
    exact hk.trans hn.2

end FiniteMath.SymmCount
