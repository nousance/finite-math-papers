module

public import Review.SymmSharpProof.High
public import Review.SymmWeightProof.Theorem

@[expose] public section

/-! # Sharp rates for symmetric binary matrices

The two catalogue bounds follow from `endpoints` and `fair_endpoints`.
The Bernoulli reduction uses the same model, lower constructions and
two diagonal conventions as `SymmWeightProof.Theorem`.
-/

noncomputable section
namespace FiniteMath.SymmWeight.Sharp
open Finset Matrix FiniteMath.SymmCount FiniteMath.SymmRate FiniteMath.SymmBias
open scoped Classical

/-- Fair entries, both exact and cumulative rank. -/
theorem binary_count (ℓ : ℕ) [Fact ℓ.Prime] (c : ℕ) (hFR : FreimanRuzsa ℓ c) :
    ∃ K : ℝ, ∀ (n t : ℕ) (hollow exactRank : Bool), 2 ≤ t → t ≤ n →
      |Real.logb 2 (family n t hollow exactRank).card - lead n t| ≤ K*((n:ℝ)*t/scaleT t) := by
  obtain ⟨a,hc⟩ := character_bias_sample ℓ c hFR
  have bits : Bits 1 (fun _ => 1) := by unfold Bits; norm_num
  obtain ⟨K,K0,hK⟩ := upper_mass hc (Fact.out : ℓ.Prime).two_le one_pos bits (fair_endpoints c hFR)
  refine ⟨K+4, fun n t hol ex ht tn => ?_⟩
  have hσ : IsSym ((2:ℝ)^(1:ℝ)) (fun (_ : Sym2 (Fin n)) (_ : Bool) => (1:ℝ)) :=
    ⟨by intros; norm_num, by intros; norm_num, by intros; norm_num⟩
  have up := hK n t hol _ hσ (fun _ _ => rfl) ht tn
  simp only [bwt, prod_const_one, sum_const, nsmul_eq_mul, mul_one, one_mul] at up
  have sub : family n t hol ex ⊆ family n t hol false := by
    intro X hx
    obtain ⟨a,b,d⟩ := mem_filter.1 hx
    refine mem_filter.2 ⟨a,b,?_⟩
    cases ex
    · exact d
    · simp at d ⊢; exact d.le
  have lo := lower_count n t hol ex ht tn
  have n0 : (0:ℝ) < (family n t hol ex).card := lt_of_lt_of_le (by positivity) lo
  have a := (Real.logb_le_iff_le_rpow one_lt_two n0).2 ((Nat.cast_le.2 (card_le_card sub)).trans up)
  have b := (Real.le_logb_iff_rpow_le one_lt_two n0).2 lo
  have m := order_le n (by omega : 1 ≤ t)
  have T1 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) t)
  have e : 0 ≤ K*((n:ℝ)*t/scaleT t) := by positivity
  rw [abs_le]
  constructor <;> linarith

theorem rate_lower {c pr : ℕ} [Fact pr.Prime] (hc : CharBound pr c) {p : ℝ}
    (ep : Endpoints pr (Real.logb 2 (1/max p (1-p))) (tilted p))
    (hp : 0 < p) (hp1 : p < 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (n t : ℕ) (hol : Bool), 2 ≤ t → t ≤ n →
      ex (bern p) n (fun ω => ind ((mat (ent hol) n ω).rank ≤ t)) ≤
        (2:ℝ)^(-(Real.logb 2 (1/max p (1-p)) * ((n:ℝ)*(n-1)/2 - lead n t) - K*((n:ℝ)*t/scaleT t))) := by
  have q0 : 0 < max p (1-p) := lt_max_of_lt_left hp
  have q1 : max p (1-p) < 1 := max_lt hp1 (by linarith)
  set κ := Real.logb 2 (1/max p (1-p)) with hκ
  have κ0 : 0 < κ := Real.logb_pos one_lt_two ((one_lt_div q0).2 q1)
  have eκ : (2:ℝ)^κ = 1/max p (1-p) := Real.rpow_logb two_pos (by norm_num) (by positivity)
  have bits : Bits κ (tilted p) := by
    have grid := tilt_grid (n := 1) hp hp1
    unfold Bits
    rw [eκ]
    exact ⟨grid.nonneg 0, grid.le_one 0, grid.total 0⟩
  obtain ⟨K, K0, hK⟩ := upper_mass hc (Fact.out : pr.Prime).two_le κ0 bits ep
  refine ⟨K, K0, fun n t hol ht hn => (low_rank_prob hp hp1 hol t).trans ?_⟩
  have h1 := hK n t hol (biasW p) (by rw [eκ]; exact biasW_sym hp hp1)
    (by intro z hz; funext b; rw [biasW, ite_eq_right hz]; rfl) ht hn
  have e : max p (1-p) ^ n.choose 2 = (2:ℝ)^(-(κ*((n:ℝ)*(n-1)/2))) := by
    have e1 : max p (1-p) = (2:ℝ)^(-κ) := by rw [Real.rpow_neg two_pos.le, eκ]; simp
    have e2 : ((n.choose 2 : ℕ):ℝ) = (n:ℝ)*(n-1)/2 := by
      rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num)]
      rcases n with _ | n
      · simp
      · push_cast; simp
    rw [e1, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, e2]; congr 1; ring
  rw [e]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
  rw [← Real.rpow_add two_pos]; congr 1; ring

/-- The two-sided bounds. -/
theorem biased_rate (ℓ : ℕ) [Fact ℓ.Prime] (c : ℕ) (hFR : FreimanRuzsa ℓ c)
    (p : ℝ)
    (hp : 0 < p) (hp1 : p < 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (n t : ℕ) (hol exactRank : Bool), 2 ≤ t → t ≤ n →
      0 < rankP p hol exactRank n t ∧
      Real.logb 2 (1/max p (1-p)) * ((n:ℝ)*(n-1)/2 - lead n t) - K*((n:ℝ)*t/scaleT t) ≤
        -Real.logb 2 (rankP p hol exactRank n t) ∧
      (p ≤ 1/2 ∨ hol = false → -Real.logb 2 (rankP p hol exactRank n t) ≤
        Real.logb 2 (1/max p (1-p)) * ((n:ℝ)*(n-1)/2 - lead n t) + K*n) ∧
      -Real.logb 2 (rankP p hol exactRank n t) ≤
        Real.logb 2 (1/max p (1-p)) * ((n:ℝ)*(n-1)/2 - lead n t) + K*(n*√t + (n:ℝ)^2/√t) := by
  obtain ⟨a,hc⟩ := character_bias_sample ℓ c hFR
  obtain ⟨K1, K10, H1⟩ := rate_lower hc (endpoints c hFR hp hp1) hp hp1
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
  have V0 : 0 ≤ (n:ℝ)*t/scaleT t := by have := one_le_scaleT (Nat.cast_nonneg (α := ℝ) t); positivity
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
    have : 0 ≤ (K2+K3)*((n:ℝ)*t/scaleT t) := by positivity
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

end FiniteMath.SymmWeight.Sharp
