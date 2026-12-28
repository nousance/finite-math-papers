module

public import Review.SymmRectProof.Chord

@[expose] public section

/-! # Summing the levels -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmDeduct
open FiniteMath.SymmCount Finset
open scoped Classical

/-- The leading exponent at rank `t`. -/
def lead (n t : ℕ) : ℝ := max ((t:ℝ)^2/2) (3*(t:ℝ)^2/8 + ((n:ℝ)-t)*t/2)

theorem lead_mono {n s t : ℕ} (h : s ≤ t) (ht : t ≤ n) : lead n s ≤ lead n t := by
  have a : (s:ℝ) ≤ t := by exact_mod_cast h
  have b : (t:ℝ) ≤ n := by exact_mod_cast ht
  have c : (0:ℝ) ≤ s := Nat.cast_nonneg s
  unfold lead
  refine max_le_max ?_ ?_
  · nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 b), mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 a),
      mul_nonneg (sub_nonneg.2 a) c]

theorem rank_small (n s : ℕ) (hollow : Bool) (hs : s ≤ n) :
    ((family n s hollow true).card : ℝ) ≤ (2:ℝ)^((n:ℝ) + (s:ℝ)^2 + s*n) := by
  have h1 := pivot_sum n s hollow
  have h2 : ∑ U ∈ pivots s, lists U (n-s) ≤ 2^(s*s) * 2^(s*n) := by
    have a1 : ∀ U ∈ pivots s, lists U (n-s) ≤ 2^(s*n) := by
      intro U _
      refine (Fintype.card_subtype_le _).trans ?_
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
        ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    refine (sum_le_sum a1).trans ?_
    rw [sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ ((card_le_univ _).trans (le_of_eq ?_))
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul]
  have h3 : (family n s hollow true).card ≤ 2^(n + s^2 + s*n) := by
    refine h1.trans ((Nat.mul_le_mul (Nat.choose_le_two_pow n s) h2).trans (le_of_eq ?_))
    ring
  calc ((family n s hollow true).card : ℝ) ≤ ((2^(n + s^2 + s*n) : ℕ) : ℝ) := by exact_mod_cast h3
    _ = _ := by
      push_cast
      rw [← Real.rpow_natCast]; push_cast; rfl

theorem rank_large (τ : ℝ) (τ0 : 0 < τ) (τ1 : τ < 1/10) (n s : ℕ) (hollow : Bool) (hs : s ≤ n)
    (H1 : ∀ U ∈ pivots s, Real.logb 2 (heavyMax U (bigL τ)) ≤ s/2 + τ*s)
    (H2 : ∀ j : ℕ, 2*j ≤ s → (((pivots s).filter fun U => level U (bigL τ) = j).card : ℝ) ≤
        (2:ℝ)^((s:ℝ)^2/2 - j*s/4 + 4*τ*(s:ℝ)^2 + τ*s)) :
    ((family n s hollow true).card : ℝ) ≤ (2:ℝ)^(lead n s + 5*τ*n*s + 4*n) := by
  set R := n - s with hR
  have nR : (n:ℝ) = R + s := by exact_mod_cast (Nat.sub_add_cancel hs).symm
  have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have R0 : (0:ℝ) ≤ R := Nat.cast_nonneg R
  have sR := mul_nonneg s0 R0
  let e : ℝ → ℝ := fun j => (R:ℝ) + (τ*(s:ℝ)^2 + s) + R*(j + 1 + τ*s)
  have hlev : ∀ U ∈ pivots s, 2*level U (bigL τ) ≤ s ∧
      Real.logb 2 (heavyMax U (bigL τ)) ≤ level U (bigL τ) + 1 + τ*s := by
    intro U hU
    have h1 : (1:ℝ) ≤ heavyMax U (bigL τ) := by exact_mod_cast one_le_heavyMax U _ (bigL_pos τ0)
    have h2 := Real.logb_nonneg (b := 2) (by norm_num) h1
    have h4 : 0 ≤ min (Real.logb 2 (heavyMax U (bigL τ))) ((s:ℝ)/2) := le_min h2 (by positivity)
    constructor
    · have : (level U (bigL τ) : ℝ) ≤ s/2 := (Nat.floor_le h4).trans (min_le_right _ _)
      have : (2:ℝ)*level U (bigL τ) ≤ s := by linarith
      exact_mod_cast this
    · have := Nat.lt_floor_add_one (min (Real.logb 2 (heavyMax U (bigL τ))) ((s:ℝ)/2))
      have h5 : Real.logb 2 (heavyMax U (bigL τ)) - τ*s ≤
          min (Real.logb 2 (heavyMax U (bigL τ))) ((s:ℝ)/2) :=
        le_min (by linarith [mul_nonneg τ0.le s0]) (by linarith [H1 U hU])
      unfold level; linarith
  have hlist : ∀ U ∈ pivots s, (lists U R : ℝ) ≤ (2:ℝ)^(e (level U (bigL τ))) := by
    intro U hU
    have h1 : (0:ℝ) < heavyMax U (bigL τ) := by exact_mod_cast one_le_heavyMax U _ (bigL_pos τ0)
    refine (greedy U hU (bigL τ) (bigL_pos τ0) R).trans ?_
    have h2 : (heavyMax U (bigL τ) : ℝ)^R = (2:ℝ)^(R * Real.logb 2 (heavyMax U (bigL τ))) := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) h1,
        Real.rpow_natCast]
    rw [h2, ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have L0 : (0:ℝ) < bigL τ := by exact_mod_cast bigL_pos τ0
    have h3 : (s:ℝ)/bigL τ ≤ τ*s := by
      rw [div_le_iff₀ L0]
      have : 1/τ ≤ bigL τ := Nat.le_ceil _
      rw [div_le_iff₀ τ0] at this
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 s0
    have h5 := mul_le_mul_of_nonneg_left (hlev U hU).2 R0
    simp only [e]; nlinarith
  let B : ℝ := lead n s + 5*τ*n*s + 2*n
  have part : ∀ j : ℕ, 2*j ≤ s →
      (s:ℝ)^2/2 - j*s/4 + 4*τ*(s:ℝ)^2 + τ*s + e j ≤ B := by
    intro j hj
    have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
    have hj' : (j:ℝ) ≤ s/2 := by
      have : (2:ℝ)*j ≤ s := by exact_mod_cast hj
      linarith
    have br : (s:ℝ)^2/2 + j*(R - s/4) ≤ lead n s := by
      unfold lead
      rcases le_total ((s:ℝ)/4) R with h | h
      · refine le_trans ?_ (le_max_right _ _)
        have := mul_le_mul_of_nonneg_right hj' (sub_nonneg.2 h)
        rw [nR]; nlinarith
      · refine le_trans ?_ (le_max_left _ _)
        have := mul_nonneg j0 (sub_nonneg.2 h)
        nlinarith
    have t1 : τ*(s*R) ≤ 5*τ*(s*R) := by nlinarith [mul_nonneg τ0.le sR]
    have t2 : τ*s ≤ s := by nlinarith
    simp only [B, e]
    have nn : 5*τ*(n:ℝ)*s = 5*τ*(s:ℝ)^2 + 5*τ*(s*R) := by rw [nR]; ring
    rw [nn, nR] at *
    nlinarith
  have hsum : (∑ U ∈ pivots s, (lists U R : ℝ)) ≤ (s+1) * (2:ℝ)^B := by
    rw [← sum_fiberwise_of_maps_to (s := pivots s) (t := range (s+1))
      (g := fun U => level U (bigL τ)) (fun U hU => mem_range.2 (by
        have := (hlev U hU).1; omega))]
    calc ∑ j ∈ range (s+1), ∑ U ∈ (pivots s).filter (fun U => level U (bigL τ) = j), (lists U R : ℝ)
        ≤ ∑ _j ∈ range (s+1), (2:ℝ)^B := sum_le_sum fun j _ => by
          by_cases hj : 2*j ≤ s
          · calc _ ≤ ∑ _U ∈ (pivots s).filter (fun U => level U (bigL τ) = j), (2:ℝ)^(e j) :=
                  sum_le_sum fun U hU => by
                    obtain ⟨a1, a2⟩ := mem_filter.1 hU
                    have := hlist U a1
                    rwa [a2] at this
              _ = ((pivots s).filter fun U => level U (bigL τ) = j).card * (2:ℝ)^(e j) := by
                  rw [sum_const, nsmul_eq_mul]
              _ ≤ (2:ℝ)^((s:ℝ)^2/2 - j*s/4 + 4*τ*(s:ℝ)^2 + τ*s) * (2:ℝ)^(e j) := by
                  have := H2 j hj; gcongr
              _ = (2:ℝ)^((s:ℝ)^2/2 - j*s/4 + 4*τ*(s:ℝ)^2 + τ*s + e j) := by
                  rw [← Real.rpow_add (by norm_num)]
              _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (part j hj)
          · rw [sum_eq_zero]
            · positivity
            · intro U hU
              obtain ⟨a1, a2⟩ := mem_filter.1 hU
              exact absurd (a2 ▸ (hlev U a1).1) hj
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have hp : ((family n s hollow true).card : ℝ) ≤ (n.choose s : ℝ) * ∑ U ∈ pivots s, (lists U R : ℝ) := by
    exact_mod_cast pivot_sum n s hollow
  have hch : (n.choose s : ℝ) ≤ (2:ℝ)^(n:ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast Nat.choose_le_two_pow n s
  have hs1 : (s:ℝ)+1 ≤ (2:ℝ)^(n:ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := s))).trans
      (Nat.pow_le_pow_right (by norm_num) hs)
  calc _ ≤ _ := hp
    _ ≤ (2:ℝ)^(n:ℝ) * ((2:ℝ)^(n:ℝ) * (2:ℝ)^B) := by
      refine mul_le_mul hch (hsum.trans (by gcongr)) (sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; simp only [B]; ring

/-- The upper bound for all ranks at most `t`. -/
theorem deduction (hFR : ∀ p : ℕ, p.Prime → ∃ C, FreimanRuzsa p C) (τ : ℝ) (τ0 : 0 < τ)
    (τ1 : τ < 1/10) : ∃ A : ℝ, ∀ n t : ℕ, t ≤ n → ∀ hollow : Bool,
      Real.logb 2 (family n t hollow false).card ≤ lead n t + 5*τ*n*t + A*n := by
  obtain ⟨s₀, H⟩ := chord hFR τ τ0 τ1
  refine ⟨5 + 2*s₀ + 1, fun n t ht hollow => ?_⟩
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  let B : ℝ := lead n t + 5*τ*n*t + (4 + 2*s₀ + 1)*n
  have L0 : 0 ≤ lead n t := (by positivity : (0:ℝ) ≤ (t:ℝ)^2/2).trans (le_max_left _ _)
  have each : ∀ s ∈ range (t+1), ((family n s hollow true).card : ℝ) ≤ (2:ℝ)^B := by
    intro s hs
    have hst : s ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hs)
    have hst' : (s:ℝ) ≤ t := by exact_mod_cast hst
    have hsn : (s:ℝ) ≤ n := by exact_mod_cast hst.trans ht
    have s1 : (0:ℝ) ≤ s := Nat.cast_nonneg s
    have t1 : (0:ℝ) ≤ t := Nat.cast_nonneg t
    have s2 : (0:ℝ) ≤ s₀ := Nat.cast_nonneg s₀
    by_cases h : s₀ ≤ s
    · refine (rank_large τ τ0 τ1 n s hollow (hst.trans ht) (H s h).1 (H s h).2).trans ?_
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have := lead_mono hst ht
      have h2 : 5*τ*n*s ≤ 5*τ*n*t := by gcongr
      simp only [B]; nlinarith [mul_nonneg s2 n0]
    · refine (rank_small n s hollow (hst.trans ht)).trans ?_
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h3 : (s:ℝ) ≤ s₀ := by exact_mod_cast (not_le.1 h).le
      have h4 : (s:ℝ)^2 ≤ s₀*n := by nlinarith
      have h5 : (s:ℝ)*n ≤ s₀*n := by gcongr
      have h6 : 0 ≤ 5*τ*n*t := by positivity
      simp only [B]; nlinarith
  have sub : family n t hollow false ⊆ (range (t+1)).biUnion fun s => family n s hollow true := by
    intro X hX
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hX
    refine mem_biUnion.2 ⟨(rational X).rank, mem_range.2 (Nat.lt_succ_of_le (by simpa using h2)),
      mem_filter.2 ⟨mem_univ _, h1, by simp⟩⟩
  have total : ((family n t hollow false).card : ℝ) ≤ (2:ℝ)^(B + n) := by
    calc _ ≤ (((range (t+1)).biUnion fun s => family n s hollow true).card : ℝ) := by
            exact_mod_cast card_le_card sub
      _ ≤ ∑ s ∈ range (t+1), ((family n s hollow true).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _s ∈ range (t+1), (2:ℝ)^B := sum_le_sum each
      _ = ((t+1 : ℕ):ℝ) * (2:ℝ)^B := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ (2:ℝ)^(n:ℝ) * (2:ℝ)^B := by
        have : ((t+1 : ℕ):ℝ) ≤ (2:ℝ)^(n:ℝ) := by
          rw [Real.rpow_natCast]
          exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := t))).trans
            (Nat.pow_le_pow_right (by norm_num) ht)
        gcongr
      _ = _ := by rw [← Real.rpow_add (by norm_num), add_comm]
  rcases Nat.eq_zero_or_pos (family n t hollow false).card with h0 | h0
  · rw [h0]; simp only [Nat.cast_zero, Real.logb_zero]; positivity
  · rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast h0)]
    refine total.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_eq ?_))
    simp only [B]; ring

end FiniteMath.SymmDeduct
