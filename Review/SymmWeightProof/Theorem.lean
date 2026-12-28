module

public import Review.SymmWeightProof.Bias
public import Review.SymmCatalogueProof.Theorem

@[expose] public section

/-! # Theorem 8.1 with error `O_p(n t ω_t)` in the lower bound -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmRate
open Finset Matrix FiniteMath.SymmCount FiniteMath.SymmWeight FiniteMath.SymmBias
open scoped Classical

/-- The probability of rank `t`, or at most `t`. -/
def rankP (p : ℝ) (hol exactRank : Bool) (n t : ℕ) : ℝ :=
  ex (bern p) n fun ω => ind (if exactRank then (mat (ent hol) n ω).rank = t else (mat (ent hol) n ω).rank ≤ t)

theorem rankP_ge {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (hol exactRank : Bool) (n t : ℕ) :
    rankProb p hol n t ≤ rankP p hol exactRank n t := by
  refine ex_nonneg_mono (fun i j _ _ => bern_nonneg hp.le hp1.le i j) fun ω => ind_mono fun h => ?_
  cases exactRank
  · simpa using h.le
  · simpa using h

theorem rankP_le {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (hol exactRank : Bool) (n t : ℕ) :
    rankP p hol exactRank n t ≤ ex (bern p) n fun ω => ind ((mat (ent hol) n ω).rank ≤ t) := by
  refine ex_nonneg_mono (fun i j _ _ => bern_nonneg hp.le hp1.le i j) fun ω => ind_mono fun h => ?_
  cases exactRank
  · simpa using h
  · simp only [if_true] at h; exact h.le

/-- The two-sided bounds. -/
theorem rate_bounds {c pr : ℕ} [Fact pr.Prime] (hc : CharBound pr c) (hN : Catalogues) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (n t : ℕ) (hol exactRank : Bool), 2 ≤ t → t ≤ n →
      0 < rankP p hol exactRank n t ∧
      Real.logb 2 (1/max p (1-p)) * ((n:ℝ)*(n-1)/2 - lead n t) - K*((n:ℝ)*t*omega t) ≤
        -Real.logb 2 (rankP p hol exactRank n t) ∧
      (p ≤ 1/2 ∨ hol = false → -Real.logb 2 (rankP p hol exactRank n t) ≤
        Real.logb 2 (1/max p (1-p)) * ((n:ℝ)*(n-1)/2 - lead n t) + K*n) ∧
      -Real.logb 2 (rankP p hol exactRank n t) ≤
        Real.logb 2 (1/max p (1-p)) * ((n:ℝ)*(n-1)/2 - lead n t) + K*(n*√t + (n:ℝ)^2/√t) := by
  obtain ⟨K1, K10, H1⟩ := rate_lower hc hN hp hp1
  obtain ⟨K2, K20, H2⟩ := rate_upper hp hp1
  obtain ⟨K3, K30, H3⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ (n t : ℕ), 1/2 < p → 2 ≤ t → t ≤ n →
      0 < rankProb p true n t ∧ -Real.logb 2 (rankProb p true n t) ≤
        Real.logb 2 (1/max p (1-p)) * ((n:ℝ)*(n-1)/2 - lead n t) + K*(n*√t + (n:ℝ)^2/√t) := by
    by_cases h : 1/2 < p
    · obtain ⟨K, K0, H⟩ := rate_upper_dense h hp1
      exact ⟨K, K0, fun n t _ => H n t⟩
    · exact ⟨0, le_rfl, fun _ _ h' => absurd h' h⟩
  refine ⟨K1+K2+K3, by positivity, fun n t hol ex' ht hn => ?_⟩
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have s1 : (1:ℝ) ≤ √t := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ t))
  have V0 : 0 ≤ (n:ℝ)*t*omega t := by have : 0 ≤ omega t := Real.sqrt_nonneg _; positivity
  have S0 : 0 ≤ (n:ℝ)^2/√t := by positivity
  have nS : (n:ℝ) ≤ n*√t + (n:ℝ)^2/√t := by nlinarith
  have ge := rankP_ge hp hp1 hol ex' n t
  have pos : 0 < rankP p hol ex' n t := by
    refine lt_of_lt_of_le ?_ ge
    by_cases hd : p ≤ 1/2 ∨ hol = false
    · exact (H2 hol n t ht hn hd).1
    · push Not at hd
      obtain rfl : hol = true := by simpa using hd.2
      exact (H3 n t hd.1 ht hn).1
  have mono : ∀ {x : ℝ}, 0 < rankProb p hol n t → -Real.logb 2 (rankProb p hol n t) ≤ x →
      -Real.logb 2 (rankP p hol ex' n t) ≤ x := fun h h' =>
    (neg_le_neg (Real.logb_le_logb_of_le (by norm_num) h ge)).trans h'
  refine ⟨pos, ?_, fun hd => ?_, ?_⟩
  · have h1 := (rankP_le hp hp1 hol ex' n t).trans (H1 n t hol ht hn)
    have h2 := (Real.logb_le_iff_le_rpow one_lt_two pos).2 h1
    have : 0 ≤ (K2+K3)*((n:ℝ)*t*omega t) := by positivity
    linarith
  · obtain ⟨a, b⟩ := H2 hol n t ht hn hd
    have : 0 ≤ (K1+K3)*(n:ℝ) := by positivity
    exact mono a (by linarith)
  · by_cases hd : p ≤ 1/2 ∨ hol = false
    · obtain ⟨a, b⟩ := H2 hol n t ht hn hd
      have h1 := mul_le_mul_of_nonneg_left nS K20
      have : 0 ≤ (K1+K3)*((n:ℝ)*√t + (n:ℝ)^2/√t) := by positivity
      exact mono a (by linarith)
    · push Not at hd
      obtain rfl : hol = true := by simpa using hd.2
      obtain ⟨a, b⟩ := H3 n t hd.1 ht hn
      have : 0 ≤ (K1+K2)*((n:ℝ)*√t + (n:ℝ)^2/√t) := by positivity
      exact mono a (by linarith)

/-- The `o(n²)` form. -/
theorem rate_small {L K : ℝ} (K0 : 0 ≤ K) (I : ℕ → ℕ → Bool → Bool → ℝ)
    (h1 : ∀ (n t : ℕ) (hol e : Bool), 2 ≤ t → t ≤ n →
      L*((n:ℝ)*(n-1)/2 - lead n t) - K*((n:ℝ)*t*omega t) ≤ I n t hol e)
    (h2 : ∀ (n t : ℕ) (hol e : Bool), 2 ≤ t → t ≤ n →
      I n t hol e ≤ L*((n:ℝ)*(n-1)/2 - lead n t) + K*(n*√t + (n:ℝ)^2/√t)) (ε : ℝ) (ε0 : 0 < ε) :
    ∃ t₀ : ℕ, ∀ (n t : ℕ) (hol e : Bool), t₀ ≤ t → t ≤ n →
      |I n t hol e - L*((n:ℝ)*(n-1)/2 - lead n t)| ≤ ε*(n:ℝ)^2 := by
  have δ0 : 0 < ε/(2*K+1) := by positivity
  obtain ⟨s₀, -, hs⟩ := omega_small (ε/(2*K+1)) δ0
  obtain ⟨m, hm⟩ := exists_nat_ge ((1/(ε/(2*K+1)))^2)
  refine ⟨max 2 (max s₀ m), fun n t hol e ht hn => ?_⟩
  have t2 : 2 ≤ t := (le_max_left _ _).trans ht
  have w := hs t ((le_max_left _ _).trans ((le_max_right _ _).trans ht))
  have tm : ((m:ℕ):ℝ) ≤ t := by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have tn : (t:ℝ) ≤ n := by exact_mod_cast hn
  have t0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have n0 : (0:ℝ) < n := by linarith
  have sq0 : 0 < √(t:ℝ) := Real.sqrt_pos.2 t0
  have sb : 1/(ε/(2*K+1)) ≤ √t := Real.le_sqrt_of_sq_le (hm.trans tm)
  have inv : 1/√(t:ℝ) ≤ ε/(2*K+1) := by rwa [one_div_le sq0 δ0]
  have e1 : (n:ℝ)^2/√t ≤ (n:ℝ)^2*(ε/(2*K+1)) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left inv (sq_nonneg _)
  have e2 : (n:ℝ)*√t ≤ (n:ℝ)^2/√t := by
    rw [le_div_iff₀ sq0, mul_assoc, Real.mul_self_sqrt t0.le, sq]; gcongr
  have e3 : (n:ℝ)*t*omega t ≤ (n:ℝ)^2*(ε/(2*K+1)) := by
    calc (n:ℝ)*t*omega t ≤ n*n*(ε/(2*K+1)) := by
          have : 0 ≤ omega t := Real.sqrt_nonneg _
          gcongr
      _ = _ := by ring
  have e4 : 2*K*((n:ℝ)^2*(ε/(2*K+1))) ≤ ε*(n:ℝ)^2 := by
    have : 2*K*((n:ℝ)^2*(ε/(2*K+1))) = (2*K/(2*K+1))*(ε*(n:ℝ)^2) := by field_simp
    rw [this]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have a1 := h1 n t hol e t2 hn
  have a2 := h2 n t hol e t2 hn
  have b1 := mul_le_mul_of_nonneg_left e3 K0
  have b2 := mul_le_mul_of_nonneg_left (add_le_add (e2.trans e1) e1) K0
  have b3 : 0 ≤ K*((n:ℝ)^2*(ε/(2*K+1))) := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- The limiting exponent for `t/n → ρ`. -/
theorem rate_limit {L : ℝ} (L0 : 0 < L) (I : ℕ → ℕ → Bool → Bool → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℕ, ∀ (n t : ℕ) (hol e : Bool), t₀ ≤ t → t ≤ n →
      |I n t hol e - L*((n:ℝ)*(n-1)/2 - lead n t)| ≤ ε*(n:ℝ)^2)
    (ρ : ℝ) (r0 : 0 < ρ) (r1 : ρ < 1) (ε : ℝ) (ε0 : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ (n t : ℕ) (hol e : Bool), n₀ ≤ n → |(t:ℝ)/n - ρ| ≤ δ →
      |I n t hol e/(n:ℝ)^2 - L*min ((1-ρ^2)/2) ((1-ρ/2)^2/2)| ≤ ε := by
  obtain ⟨t₀, ht₀⟩ := h (ε/3) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_ge (2*(t₀:ℝ)/ρ)
  obtain ⟨m', hm'⟩ := exists_nat_ge (3*L/ε)
  refine ⟨min (min (ρ/2) (1-ρ)) (ε/(3*L)), lt_min (lt_min (by linarith) (by linarith)) (by positivity),
    max 1 (max m m'), fun n t hol e hn hd => ?_⟩
  have n1 : 1 ≤ n := (le_max_left _ _).trans hn
  have n0 : (0:ℝ) < n := by exact_mod_cast n1
  have nm : (m:ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have nm' : (m':ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  set x := (t:ℝ)/n with hx
  have d1 := hd.trans ((min_le_left _ _).trans (min_le_left _ _))
  have d2 := hd.trans ((min_le_left _ _).trans (min_le_right _ _))
  have d3 := hd.trans (min_le_right _ _)
  rw [abs_le] at d1 d2
  have x1 : x ≤ 1 := by linarith
  have x0 : ρ/2 ≤ x := by linarith
  have et : (t:ℝ) = x*n := by rw [hx]; field_simp
  have tn : t ≤ n := by
    have : (t:ℝ) ≤ n := by rw [et]; nlinarith
    exact_mod_cast this
  have tt : t₀ ≤ t := by
    have h1 : 2*(t₀:ℝ)/ρ ≤ n := hm.trans nm
    rw [div_le_iff₀ r0] at h1
    have : (t₀:ℝ) ≤ t := by rw [et]; nlinarith
    exact_mod_cast this
  have a := ht₀ n t hol e tt tn
  have el : lead n t = (n:ℝ)^2 * max (x^2/2) (x/2 - x^2/8) := by
    unfold lead; rw [mul_max_of_nonneg _ _ (sq_nonneg _), et]; congr 1 <;> ring
  have em : min ((1-ρ^2)/2) ((1-ρ/2)^2/2) = 1/2 - max (ρ^2/2) (ρ/2 - ρ^2/8) := by
    rw [← min_sub_sub_left]; congr 1 <;> ring
  have lip : |max (x^2/2) (x/2 - x^2/8) - max (ρ^2/2) (ρ/2 - ρ^2/8)| ≤ |x-ρ| := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · have : x^2/2 - ρ^2/2 = (x-ρ)*((x+ρ)/2) := by ring
      rw [this, abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
    · have : x/2 - x^2/8 - (ρ/2 - ρ^2/8) = (x-ρ)*(1/2 - (x+ρ)/8) := by ring
      rw [this, abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
  set φ := max (x^2/2) (x/2 - x^2/8)
  set ψ := max (ρ^2/2) (ρ/2 - ρ^2/8)
  have key : I n t hol e/(n:ℝ)^2 - L*min ((1-ρ^2)/2) ((1-ρ/2)^2/2) =
      (I n t hol e - L*((n:ℝ)*(n-1)/2 - lead n t))/(n:ℝ)^2 + (-(L*(1/(2*n))) - L*(φ-ψ)) := by
    rw [em, el]; field_simp; ring
  rw [key]
  have p1 : |(I n t hol e - L*((n:ℝ)*(n-1)/2 - lead n t))/(n:ℝ)^2| ≤ ε/3 := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < (n:ℝ)^2), div_le_iff₀ (by positivity)]; exact a
  have p2 : |L*(φ-ψ)| ≤ ε/3 := by
    rw [abs_mul, abs_of_pos L0]
    calc L*|φ-ψ| ≤ L*(ε/(3*L)) := by gcongr; exact lip.trans d3
      _ = _ := by field_simp
  have p3 : |L*(1/(2*n))| ≤ ε/3 := by
    rw [abs_of_nonneg (by positivity)]
    have : 3*L/ε ≤ n := hm'.trans nm'
    rw [div_le_iff₀ ε0] at this
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc _ ≤ |(I n t hol e - L*((n:ℝ)*(n-1)/2 - lead n t))/(n:ℝ)^2| + |(-(L*(1/(2*n))) - L*(φ-ψ))| := abs_add_le _ _
    _ ≤ ε/3 + (|-(L*(1/(2*n)))| + |L*(φ-ψ)|) := add_le_add p1 (abs_sub _ _)
    _ ≤ ε/3 + (ε/3 + ε/3) := by rw [abs_neg]; linarith
    _ = ε := by ring

theorem rate_meet {ρ : ℝ} (r : 0 < ρ) : (1-ρ^2)/2 = (1-ρ/2)^2/2 ↔ ρ = 4/5 := by
  constructor
  · intro h
    have : ρ*(5*ρ-4) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h r.ne'
    · linarith
  · rintro rfl; norm_num

/-- Theorem 8.1 with error `O_p(n t ω_t)` in the lower bound, in the internal notation. -/
theorem biased_rate (pr : ℕ) [Fact pr.Prime] (Cf : ℕ) (hFR : FreimanRuzsa pr Cf) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    (∃ K : ℝ, ∀ (n t : ℕ) (hol e : Bool), 2 ≤ t → t ≤ n →
      0 < rankP p hol e n t ∧
      Real.logb 2 (1/max p (1-p)) * ((n:ℝ)*(n-1)/2 - lead n t) - K*((n:ℝ)*t*omega t) ≤
        -Real.logb 2 (rankP p hol e n t) ∧
      (p ≤ 1/2 ∨ hol = false → -Real.logb 2 (rankP p hol e n t) ≤
        Real.logb 2 (1/max p (1-p)) * ((n:ℝ)*(n-1)/2 - lead n t) + K*n) ∧
      -Real.logb 2 (rankP p hol e n t) ≤
        Real.logb 2 (1/max p (1-p)) * ((n:ℝ)*(n-1)/2 - lead n t) + K*(n*√t + (n:ℝ)^2/√t)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ t₀ : ℕ, ∀ (n t : ℕ) (hol e : Bool), t₀ ≤ t → t ≤ n →
      |-Real.logb 2 (rankP p hol e n t) - Real.logb 2 (1/max p (1-p)) * ((n:ℝ)*(n-1)/2 - lead n t)| ≤
        ε*(n:ℝ)^2) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ (n t : ℕ) (hol e : Bool),
      n₀ ≤ n → |(t:ℝ)/n - ρ| ≤ δ →
      |-Real.logb 2 (rankP p hol e n t)/(n:ℝ)^2 -
        Real.logb 2 (1/max p (1-p)) * min ((1-ρ^2)/2) ((1-ρ/2)^2/2)| ≤ ε) := by
  obtain ⟨c, hc⟩ := character_bias_sample pr Cf hFR
  have hN := catalogues_of_naming (naming_of_inputs hc (SymmNaming.peeling_input pr (Fact.out : pr.Prime).two_le)
    (SymmNaming.short_input Cf hFR))
  obtain ⟨K, K0, H⟩ := rate_bounds hc hN hp hp1
  have L0 : 0 < Real.logb 2 (1/max p (1-p)) := Real.logb_pos one_lt_two
    ((one_lt_div (lt_max_of_lt_left hp)).2 (max_lt hp1 (by linarith)))
  have small := rate_small (L := Real.logb 2 (1/max p (1-p))) K0
    (fun n t hol e => -Real.logb 2 (rankP p hol e n t))
    (fun n t hol e ht hn => (H n t hol e ht hn).2.1) (fun n t hol e ht hn => (H n t hol e ht hn).2.2.2)
  exact ⟨⟨K, H⟩, small, fun ρ r0 r1 ε ε0 => rate_limit L0 _ small ρ r0 r1 ε ε0⟩

end FiniteMath.SymmRate
