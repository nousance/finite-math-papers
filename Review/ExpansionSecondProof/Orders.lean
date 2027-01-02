module

public import Mathlib.Tactic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! # Few divisors below a bound

Rankin's bound for the numbers up to Z whose prime divisors lie in a fixed finite set. -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset
open scoped Classical

theorem prime_rpow_lt_one {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 0 < s) : (p : ℝ) ^ (-s) < 1 := by
  apply Real.rpow_lt_one_of_one_lt_of_neg
  · exact_mod_cast hp.one_lt
  · linarith

theorem sum_rpow_le {s : ℝ} (hs : 0 < s) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∀ T : Finset ℕ, (∀ q ∈ T, q ≠ 0 ∧ q.primeFactors ⊆ S) →
      ∑ q ∈ T, (q : ℝ) ^ (-s) ≤ ∏ p ∈ S, (1 - (p : ℝ) ^ (-s))⁻¹ := by
  induction S using Finset.induction_on with
  | empty =>
    intro T hT
    have : T ⊆ {1} := by
      intro q hq
      obtain ⟨h, h'⟩ := hT q hq
      rw [subset_empty, Nat.primeFactors_eq_empty] at h'
      exact mem_singleton.mpr (h'.resolve_left h)
    refine (sum_le_sum_of_subset_of_nonneg this fun _ _ _ => by positivity).trans ?_
    simp
  | insert p S hpS ih =>
    intro T hT
    have hp : p.Prime := hS p (mem_insert_self _ _)
    set x : ℝ := (p : ℝ) ^ (-s)
    have hx₀ : 0 ≤ x := by positivity
    have hx₁ : x < 1 := prime_rpow_lt_one hp hs
    let T' := T.image fun q => q / p ^ q.factorization p
    let M := T.sup (fun q => q.factorization p) + 1
    have hT' : ∀ q ∈ T', q ≠ 0 ∧ q.primeFactors ⊆ S := by
      intro r hr
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hr
      obtain ⟨h, h'⟩ := hT q hq
      refine ⟨(Nat.ordCompl_pos p h).ne', fun t ht => ?_⟩
      have h₁ : t ∈ q.primeFactors :=
        Nat.primeFactors_mono (Nat.ordCompl_dvd q p) h ht
      rcases mem_insert.mp (h' h₁) with rfl | h₂
      · exact absurd (Nat.dvd_of_mem_primeFactors ht) (Nat.not_dvd_ordCompl hp h)
      · exact h₂
    have hinj : ∑ q ∈ T, (q : ℝ) ^ (-s) ≤ ∑ z ∈ range M ×ˢ T', x ^ z.1 * (z.2 : ℝ) ^ (-s) := by
      rw [← sum_image (s := T) (g := fun q => (q.factorization p, q / p ^ q.factorization p))
        (f := fun z : ℕ × ℕ => ((p ^ z.1 * z.2 : ℕ) : ℝ) ^ (-s)) ?_ |>.trans
        (sum_congr rfl fun q _ => by rw [Nat.ordProj_mul_ordCompl_eq_self])]
      · refine (sum_congr rfl fun z _ => ?_).trans_le (sum_le_sum_of_subset_of_nonneg
          (f := fun z : ℕ × ℕ => x ^ z.1 * (z.2 : ℝ) ^ (-s)) ?_ fun _ _ _ => by positivity)
        · push_cast
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity), mul_comm (z.1 : ℝ), Real.rpow_mul (by positivity),
            Real.rpow_natCast]
        · intro z hz
          obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
          exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
            (le_sup (f := fun q : ℕ => q.factorization p) hq)), mem_image_of_mem _ hq⟩
      · intro a _ b _ hab
        have h := Prod.ext_iff.mp hab
        dsimp only at h
        rw [← Nat.ordProj_mul_ordCompl_eq_self a p, ← Nat.ordProj_mul_ordCompl_eq_self b p]
        rw [h.2, h.1]
    refine hinj.trans ?_
    rw [sum_product, prod_insert hpS]
    simp only [← mul_sum, ← sum_mul]
    apply mul_le_mul _ (ih (fun r hr => hS r (mem_insert_of_mem hr)) T' hT')
      (sum_nonneg fun _ _ => by positivity) (inv_nonneg.mpr (by linarith))
    rw [geom_sum_eq hx₁.ne, inv_eq_one_div, ← neg_div_neg_eq, neg_sub, neg_sub]
    apply div_le_div_of_nonneg_right _ (by linarith)
    linarith [pow_nonneg hx₀ M]

/-- Rankin's bound for the number of divisors up to Z. -/
theorem card_divisors_le {n : ℕ} (hn : n ≠ 0) {Z s : ℝ} (hs : 0 < s) (hZ : 0 < Z) :
    ((n.divisors.filter fun q : ℕ => (q : ℝ) ≤ Z).card : ℝ) ≤
      Z ^ s * ∏ p ∈ n.primeFactors, (1 - (p : ℝ) ^ (-s))⁻¹ := by
  have hsum := sum_rpow_le hs n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
    (n.divisors.filter fun q : ℕ => (q : ℝ) ≤ Z) (fun q hq => by
      have hq := Nat.mem_divisors.mp (mem_filter.mp hq).1
      exact ⟨fun h => hn (by simpa [h] using hq.1), Nat.primeFactors_mono hq.1 hn⟩)
  calc ((n.divisors.filter fun q : ℕ => (q : ℝ) ≤ Z).card : ℝ)
      = ∑ q ∈ n.divisors.filter (fun q : ℕ => (q : ℝ) ≤ Z), (1 : ℝ) := by simp
    _ ≤ ∑ q ∈ n.divisors.filter (fun q : ℕ => (q : ℝ) ≤ Z), Z ^ s * (q : ℝ) ^ (-s) := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨hq, hqZ⟩ := mem_filter.mp hq
        have hq₀ : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_mem_divisors hq
        rw [Real.rpow_neg hq₀.le, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact Real.rpow_le_rpow hq₀.le hqZ hs.le
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hsum (by positivity)

theorem inv_one_sub_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    (1 - x)⁻¹ ≤ Real.exp ((1 - y)⁻¹ * x) := by
  have h₁ : 0 < 1 - x := by linarith
  have h₂ : (1 - x)⁻¹ = (1 - x)⁻¹ * x + 1 := by field_simp; ring
  rw [h₂]
  refine (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr ?_)
  apply mul_le_mul_of_nonneg_right _ hx
  exact inv_anti₀ (by linarith) (by linarith)

theorem sum_prime_rpow_le {s T : ℝ} (hs : 0 < s) (hT : 0 < T) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) : ∑ p ∈ P, (p : ℝ) ^ (-s) ≤ T + P.card * T ^ (-s) := by
  rw [← sum_filter_add_sum_filter_not P (fun p : ℕ => (p : ℝ) ≤ T)]
  apply add_le_add
  · refine (sum_le_card_nsmul _ _ 1 fun p hp => ?_).trans ?_
    · exact (prime_rpow_lt_one (hP p (mem_filter.mp hp).1) hs).le
    · rw [nsmul_eq_mul, mul_one]
      have : P.filter (fun p : ℕ => (p : ℝ) ≤ T) ⊆ Icc 1 ⌊T⌋₊ := by
        intro p hp
        obtain ⟨hp, hpT⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨(hP p hp).one_le, Nat.le_floor hpT⟩
      have h := card_le_card this
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h
      exact (Nat.cast_le.mpr h).trans (Nat.floor_le hT.le)
  · refine (sum_le_card_nsmul _ _ (T ^ (-s)) fun p hp => ?_).trans ?_
    · have := not_le.mp (mem_filter.mp hp).2
      exact Real.rpow_le_rpow_of_nonpos hT this.le (by linarith)
    · rw [nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast card_filter_le _ _

theorem card_primeFactors_mul_log_le {n : ℕ} (hn : n ≠ 0) :
    (n.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log n := by
  have h₁ : 2 ^ n.primeFactors.card ≤ n := by
    refine le_trans ?_ (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n))
    rw [← prod_const]
    exact prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  rw [← Real.log_pow]
  apply Real.log_le_log (by positivity)
  exact_mod_cast h₁

open Filter Topology

/-- The number of orders of either kind is subexponential. -/
theorem eventually_orders (κ : ℝ) (hκ : 0 < κ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, n ≠ 0 → (n : ℝ) ≤ (2*m)^m →
      ((n.divisors.filter fun q : ℕ => (q : ℝ) ≤ Real.exp (κ*m)).card : ℝ) + n.primeFactors.card ≤
        Real.exp (ε*m) := by
  let s := ε / (4*κ)
  have hs : 0 < s := by positivity
  let y : ℝ := (2 : ℝ) ^ (-s)
  have hy : y < 1 := prime_rpow_lt_one Nat.prime_two hs
  let c := (1 - y)⁻¹
  have hc : 0 < c := inv_pos.mpr (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcast : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlim₁ : Tendsto (fun x : ℝ => x ^ (-(1/2) : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hlim₂ : Tendsto (fun x : ℝ => Real.log x / x ^ (s/2)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by positivity)).tendsto_div_nhds_zero
  have hlim₃ : Tendsto (fun x : ℝ => x ^ (-(s/2))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by positivity)
  have hlim : Tendsto (fun x : ℝ => c * (x ^ (-(1/2) : ℝ) +
      (Real.log 2 * x ^ (-(s/2)) + Real.log x / x ^ (s/2)) / Real.log 2)) atTop (𝓝 0) := by
    have := (hlim₁.add (((hlim₃.const_mul (Real.log 2)).add hlim₂).div_const (Real.log 2))).const_mul c
    simpa using this
  have hlim₄ : Tendsto (fun x : ℝ => x * x * Real.exp (-(ε*x))) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_id.const_mul_atTop hε)
    have h₂ := this.const_mul (1/ε^2)
    rw [mul_zero] at h₂
    refine h₂.congr fun x => ?_
    simp only [Function.comp_apply, id]
    field_simp
  filter_upwards [eventually_ge_atTop 2, hcast.eventually (hlim.eventually (gt_mem_nhds
    (show (0:ℝ) < ε/4 by positivity))), hcast.eventually (hlim₄.eventually (gt_mem_nhds
    (show (0:ℝ) < 1/16 by norm_num))), hcast.eventually_ge_atTop (4 * Real.log 2 / ε)]
    with m hm hsmall hpoly hbig n hn hnm
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlogn : Real.log n ≤ m * (Real.log 2 + Real.log m) := by
    have h₁ := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn) hnm
    rwa [Real.log_pow, Real.log_mul (by norm_num) hm₀.ne'] at h₁
  have hP := (card_primeFactors_mul_log_le hn).trans hlogn
  set P := n.primeFactors
  have hP' : (P.card : ℝ) ≤ m * (Real.log 2 + Real.log m) / Real.log 2 := by
    rwa [le_div_iff₀ hl2]
  -- the divisors up to the bound
  have h₁ : ((n.divisors.filter fun q : ℕ => (q : ℝ) ≤ Real.exp (κ*m)).card : ℝ) ≤
      Real.exp (ε*m/2) := by
    refine (card_divisors_le hn hs (Real.exp_pos (κ*m))).trans ?_
    have h₂ : ∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹ ≤ Real.exp (c * ∑ p ∈ P, (p : ℝ) ^ (-s)) := by
      rw [mul_sum, Real.exp_sum]
      refine prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_
      · exact inv_nonneg.mpr (by linarith [prime_rpow_lt_one (Nat.prime_of_mem_primeFactors hp) hs])
      · apply inv_one_sub_le (by positivity) _ hy
        apply Real.rpow_le_rpow_of_nonpos (by norm_num) _ (by linarith)
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have h₃ := sum_prime_rpow_le hs (T := (m : ℝ) ^ (1/2 : ℝ)) (by positivity) P
      fun p hp => Nat.prime_of_mem_primeFactors hp
    have h₄ : c * ((m : ℝ) ^ (1/2 : ℝ) + P.card * ((m : ℝ) ^ (1/2 : ℝ)) ^ (-s)) ≤ ε/4 * m := by
      have e₁ : (m : ℝ) ^ (1/2 : ℝ) = m * (m : ℝ) ^ (-(1/2) : ℝ) := by
        rw [← Real.rpow_one_add' hm₀.le (by norm_num)]; norm_num
      have e₂ : ((m : ℝ) ^ (1/2 : ℝ)) ^ (-s) = (m : ℝ) ^ (-(s/2)) := by
        rw [← Real.rpow_mul hm₀.le]; congr 1; ring
      have e₃ : Real.log m / (m : ℝ) ^ (s/2) = Real.log m * (m : ℝ) ^ (-(s/2)) := by
        rw [Real.rpow_neg hm₀.le, div_eq_mul_inv]
      rw [e₂]
      calc c * ((m : ℝ) ^ (1/2 : ℝ) + P.card * (m : ℝ) ^ (-(s/2)))
          ≤ c * ((m : ℝ) ^ (1/2 : ℝ) +
              m * (Real.log 2 + Real.log m) / Real.log 2 * (m : ℝ) ^ (-(s/2))) := by gcongr
        _ = (c * ((m : ℝ) ^ (-(1/2) : ℝ) + (Real.log 2 * (m : ℝ) ^ (-(s/2)) +
              Real.log m / (m : ℝ) ^ (s/2)) / Real.log 2)) * m := by rw [e₃, e₁]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsmall.le hm₀.le
    calc Real.exp (κ*m) ^ s * ∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹
        ≤ Real.exp (ε/4*m) * Real.exp (ε/4*m) := by
          apply mul_le_mul _ (h₂.trans (Real.exp_le_exp.mpr
            ((mul_le_mul_of_nonneg_left h₃ hc.le).trans h₄))) _ (Real.exp_pos _).le
          · rw [← Real.exp_mul]
            apply Real.exp_le_exp.mpr
            apply le_of_eq
            simp only [s]
            field_simp
          · exact prod_nonneg fun p hp => inv_nonneg.mpr (by
              linarith [prime_rpow_lt_one (Nat.prime_of_mem_primeFactors hp) hs])
      _ = Real.exp (ε*m/2) := by rw [← Real.exp_add]; congr 1; ring
  -- the prime divisors
  have h₅ : (P.card : ℝ) ≤ Real.exp (ε*m) / 2 := by
    have hlogm : Real.log m ≤ m - 1 := Real.log_le_sub_one_of_pos hm₀
    have hl2'' : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith
    have hl2' : (1/2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2); linarith
    have h₆ : (P.card : ℝ) ≤ 4 * (m*m) := by
      refine hP'.trans ?_
      rw [div_le_iff₀ hl2]
      calc (m:ℝ) * (Real.log 2 + Real.log m) ≤ m * m :=
            mul_le_mul_of_nonneg_left (by linarith) hm₀.le
        _ ≤ 4 * (m*m) * (1/2) := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hl2' (by positivity)
    rw [Real.exp_neg] at hpoly
    have h₇ : (m : ℝ) * m < 1/16 * Real.exp (ε*m) := by
      rwa [← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)] at hpoly
    linarith
  have h₈ : Real.exp (ε*m/2) ≤ Real.exp (ε*m) / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    calc Real.exp (ε*m/2) * 2 = Real.exp (ε*m/2 + Real.log 2) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          rw [div_le_iff₀ hε] at hbig
          nlinarith
  linarith

end FiniteMath.SecondTerm
end
