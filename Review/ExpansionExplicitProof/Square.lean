module

public import Review.ExpansionExplicitProof.Smith
public import Review.ExpansionProof.Singularity
public import Review.ExpansionProof.SignRank

@[expose] public section

/-! # Pair-free singular squares at any base above exp(-2^(-43))/2 -/

noncomputable section
namespace FiniteMath.Boundary.Explicit

open Finset Filter
open NearFair.RefinedCompressible (smallSubsets mem_smallSubsets smallSubsets_card_le)
open scoped Classical

/-- The saving z of the manuscript. -/
def z : ℝ := 1 / 2 ^ 44

theorem two_z : 1 / 2 ^ 43 = 2 * z := by unfold z; norm_num

/-- The upper base for the pair-free squares. -/
theorem base_gt : 23/50 < 1/2 * Real.exp (-(2*z)) := by
  have h := Real.add_one_le_exp (-(2*z))
  unfold z at *
  linarith only [h]

/-- The compressible case has every base above 9/20. -/
private theorem head_base (d : ℕ) (hd : 1 ≤ d) : ∀ᶠ n : ℕ in atTop,
    (1/4 : ℝ)^n + d * ((n : ℝ) + 1)^d * ((7/16)^n + (9/20 : ℝ)^n) ≤ (23/50)^n := by
  filter_upwards [eventually_ge_atTop 1, Square.eventually_poly_mul_pow
    (show (0:ℝ) ≤ 9/20 by norm_num) (show (9/20 : ℝ) < 23/50 by norm_num) (3 * d * 2^d) d]
    with n hn hbound
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : 1 ≤ d * ((n : ℝ)+1)^d :=
    one_le_mul_of_one_le_of_one_le hd₁ (one_le_pow₀ (by linarith))
  calc
    _ ≤ d * ((n : ℝ)+1)^d * (9/20)^n + d * ((n : ℝ)+1)^d * ((9/20)^n+(9/20)^n) := by
      apply add_le_add
      · exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (1:ℝ)/4 ≤ 9/20) n).trans
          (le_mul_of_one_le_left (by positivity) hD)
      · exact mul_le_mul_of_nonneg_left (add_le_add
          (pow_le_pow_left₀ (by norm_num) (by norm_num) _) le_rfl) (by positivity)
    _ = 3 * d * ((n : ℝ)+1)^d * (9/20)^n := by ring
    _ ≤ 3 * d * (2 * (n : ℝ))^d * (9/20)^n := by gcongr; linarith
    _ = 3 * d * 2^d * (n : ℝ)^d * (9/20)^n := by rw [mul_pow]; ring
    _ ≤ _ := hbound.le

private theorem compression (T : ℝ) (hT : 0 ≤ T) :
    ∃ α ν w : ℝ, 0 < α ∧ α ≤ 1/2 ∧ 0 < ν ∧ ν ≤ 1 ∧ 0 < w ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n:ℝ)*δ^2 ≤ T →
        prob ρ (pos ρ δ) (neg ρ δ) (Square.leftCompressed (n := n) α ν) ≤ (23/50)^n := by
  obtain ⟨α, ν, H, hα, hα', hν, hν', hLoc⟩ :=
    localization_target T (3/4) (1/4) hT (by norm_num) (by norm_num)
  obtain ⟨N, hLoc'⟩ := hLoc 0 0
  obtain ⟨w₀, hw₀, hdep⟩ := bounded_head_base (7/16) (by norm_num)
  obtain ⟨w₁, hw₁, hind⟩ := prescribed_rank_failure T (3/5) hT (by norm_num)
  refine ⟨α, ν, min (1/4) (min w₀ w₁), hα, hα', hν, hν', by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N, hdep T hT H, hind H,
    head_base (H+1) (Nat.succ_pos _), Square.eventually_bias_small T]
    with n hn hd hi hbound hb ρ δ hρ hρ' hT'
  obtain ⟨hρ₁, hρ₂⟩ := le_min_iff.mp hρ'
  have hδ := hb δ hT'
  have hp := pos_nonneg (show ρ ≤ 1 by linarith) hδ
  have hm := neg_nonneg (show ρ ≤ 1 by linarith) hδ
  obtain ⟨E, hE, hrest⟩ := hLoc' n n hn le_rfl le_rfl ρ δ hρ hρ₁ hδ hT' ⊥ (by simp)
  let L (I : Finset (Fin n)) (x : Sample n n) := pairFree x ∧ ¬independentRows I x
  let R (I : Finset (Fin n)) (x : Sample n n) :=
    E I x ∧ independentRows I x ∧ ¬full (mat x)
  let A (I : Finset (Fin n)) (x : Sample n n) := L I x ∨ R I x
  have hA (I : Finset (Fin n)) (hI : I ∈ smallSubsets (H+1) n) :
      prob ρ (pos ρ δ) (neg ρ δ) (A I) ≤ (7/16)^n + (9/20 : ℝ)^n := by
    have hIH : I.card ≤ H := Nat.lt_succ_iff.mp ((mem_smallSubsets I).mp hI)
    refine (prob_or_le hρ hp hm (L I) (R I)).trans (add_le_add
      (hd ρ δ hρ (le_min_iff.mp hρ₂).1 hT' I hIH) ?_)
    refine (hi ρ δ hρ (le_min_iff.mp hρ₂).2 hT' I hIH (E I) (hE I hIH).2).trans ?_
    rw [show (9/20 : ℝ) = 3/4 * (3/5) by norm_num, mul_pow]
    exact mul_le_mul_of_nonneg_right (hE I hIH).1 (by positivity)
  let B (x : Sample n n) := Compressible α ν ⊥ x ∧ ¬∃ I, I.card ≤ H ∧ E I x
  have hsplit (x : Sample n n) (hx : Square.leftCompressed α ν x) :
      B x ∨ ∃ I ∈ smallSubsets (H+1) n, A I x := by
    by_cases he : ∃ I, I.card ≤ H ∧ E I x
    · obtain ⟨I, hI, heI⟩ := he
      refine Or.inr ⟨I, (mem_smallSubsets I).mpr (Nat.lt_succ_of_le hI), ?_⟩
      by_cases hr : independentRows I x
      · exact Or.inr ⟨heI, hr, hx.1⟩
      · exact Or.inl ⟨hx.2.1, hr⟩
    · exact Or.inl ⟨hx.2.2, he⟩
  refine (prob_mono hρ hp hm hsplit).trans ((prob_or_le hρ hp hm B _).trans
    (le_trans (add_le_add hrest ?_) hbound))
  refine (prob_exists_mem_le hρ hp hm _ A).trans ?_
  refine (sum_le_sum hA).trans ?_
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast smallSubsets_card_le (H+1) n

/-- The two atom slacks at a base above exp(-c)/2. -/
private theorem fresh_base (c C : ℝ) (hC : 1/2 * Real.exp (-c) < C) :
    ∃ a b : ℝ, 1/2 < a ∧ 0 < b ∧ b < C ∧ ∀ᶠ m : ℕ in atTop,
      Real.exp (-(c*m)) * a^(m+1) ≤ b^(m+1) := by
  obtain ⟨a, ha, ha'⟩ := exists_between ((lt_div_iff₀ (Real.exp_pos _)).mpr hC)
  have ha₀ : 0 < a := by linarith
  have hd : 0 < Real.exp (-c) * a := by positivity
  obtain ⟨b, hb, hb'⟩ := exists_between
    (show Real.exp (-c) * a < C by rw [mul_comm]; exact (lt_div_iff₀ (Real.exp_pos _)).mp ha')
  refine ⟨a, b, ha, hd.trans hb, hb', ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
    (Square.eventually_poly_mul_pow hd.le hb (Real.exp c) 0)] with m hm
  rw [pow_zero, mul_one, mul_pow, ← Real.exp_natCast_mul, ← mul_assoc, ← Real.exp_add] at hm
  refine le_trans (le_of_eq ?_) hm.le
  congr 2
  push_cast
  ring

private theorem union_base {b C : ℝ} (hb : 0 < b) (hb' : b < C) (hC : 23/50 < C) :
    ∀ᶠ n : ℕ in atTop,
      (23/50)^n + ((23/50)^n + ((1/4 : ℝ)^n +
        ((n : ℝ) * ((1/4 : ℝ)^n + b^n) +
         (n : ℝ) * (n * ((1/4 : ℝ)^n + ((3/5 : ℝ)^n)^2))))) ≤ C^n := by
  let a := max (23/50) b
  have hab : b ≤ a := le_max_right _ _
  have ha₁ : 23/50 ≤ a := le_max_left _ _
  have ha₀ : 0 < a := by linarith
  filter_upwards [eventually_ge_atTop 1,
    Square.eventually_poly_mul_pow ha₀.le (max_lt hC hb') 7 2] with n hn hbound
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc₁ := pow_le_pow_left₀ (by norm_num) ha₁ n
  have hb₁ := pow_le_pow_left₀ hb.le hab n
  have he₁ := pow_le_pow_left₀ (by norm_num) (show (1:ℝ)/4 ≤ a by linarith) n
  have hg₁ : ((3/5 : ℝ)^n)^2 ≤ a^n := by
    rw [← pow_mul, mul_comm n, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hmul₁ := le_mul_of_one_le_left (pow_nonneg ha₀.le n) hn₁
  have hmul₂ := mul_le_mul_of_nonneg_left hmul₁ (Nat.cast_nonneg (α := ℝ) n)
  calc
    _ ≤ a^n + (a^n + (a^n + ((n:ℝ) * (a^n + a^n) + n * (n * (a^n + a^n))))) := by
      gcongr
    _ ≤ 7 * (n:ℝ)^2 * a^n := by linarith
    _ ≤ _ := hbound.le

private theorem kappa : 1/4 ≤ Square.κ := by
  unfold Square.κ
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4/3)
  linarith only [h]

/-- Lemma 7 at every base above exp(-2^(-43))/2. -/
theorem square_base (T : ℝ) (hT : 0 ≤ T) (C : ℝ) (hC : 1/2 * Real.exp (-(2*z)) < C) :
    ∃ w : ℝ, 0 < w ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n : ℝ)*δ^2 ≤ T →
      prob ρ (pos ρ δ) (neg ρ δ)
        (fun x : Sample n n => ¬ full (mat x) ∧ pairFree x) ≤ C^n := by
  obtain ⟨α, ν, w₀, hα, hα', hν, hν', hw₀, hcomp⟩ := compression T hT
  obtain ⟨w₁, hw₁, hw₁', hfirst⟩ := Square.oversized_bound hα hα' hν hν'
    (show (1/2 : ℝ) < 3/5 by norm_num) T hT
  obtain ⟨w₂, hw₂, htail⟩ := smith_tail T Square.κ Square.κ_pos
  have hrate : min (Square.κ / 4) (1 / 2 ^ 43) = 2*z := by
    rw [two_z.symm]
    exact min_eq_right (by linarith only [kappa])
  rw [hrate] at htail
  obtain ⟨a, b, ha, hb, hb', hfresh⟩ := fresh_base (2*z) C hC
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htail.and hfresh)
  obtain ⟨w₃, hw₃, _, hsecond⟩ := Square.oversized_bound hα hα' hν hν' ha T hT
  refine ⟨min (min w₀ w₁) (min w₂ w₃), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (M+2), hcomp, hfirst, hsecond,
    union_base hb hb' (base_gt.trans hC),
    Square.eventually_height, Square.eventually_bias_small T]
    with n hn hl h₁ h₂ hsum hh hd ρ δ hρ hρ' hT'
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m+2 := ⟨n-2, by omega⟩
  simp only [le_min_iff] at hρ'
  have hδ := hd δ hT'
  have hρ₁ : ρ ≤ 1 := hρ'.1.2.trans (hw₁'.trans (by norm_num))
  have hatom := h₁ ρ δ hρ hρ'.1.2 hδ hT'
  refine (Square.square_union hρ hρ₁ hδ hb.le hh (hl ρ δ hρ hρ'.1.1 hT')
    (hatom _ le_rfl (by omega)) ?_ ?_).trans hsum
  · intro i
    refine (Square.rowTest_le hρ hρ₁ hδ (show 0 ≤ a by linarith) α ν i).trans
      (add_le_add (h₂ ρ δ hρ hρ'.2.2 hδ hT' (m+1) (by omega) (by omega)) ?_)
    have hδ' : ((m+1 : ℕ) : ℝ)*δ^2 ≤ T :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (sq_nonneg δ)).trans hT'
    refine (mul_le_mul_of_nonneg_right
      ((hM (m+1) (by omega)).1 ρ δ hρ hρ'.2.1 hδ') (pow_nonneg (by linarith) _)).trans ?_
    exact (hM (m+1) (by omega)).2
  · intro j k
    refine (Square.twoTests_le hρ hρ₁ hδ (show (0 : ℝ) ≤ 3/5 by norm_num) α ν j k).trans ?_
    exact add_le_add (hatom m (by omega) le_rfl) le_rfl

/-- The remainder base γ of Theorem 1. -/
def γ : ℝ := 1/2 * Real.exp (-z)

theorem gamma_gt : 1/2 * Real.exp (-(2*z)) < γ := by
  unfold γ
  have : Real.exp (-(2*z)) < Real.exp (-z) := Real.exp_lt_exp.mpr (by unfold z; norm_num)
  linarith

private theorem square_rate {b c : ℝ} (hb : 0 < b) (hb' : b < c) (hc : 9/25 < c) :
    ∀ᶠ n : ℕ in atTop, Pairs.error n (b^(n+1)) ≤ c^(n+1) := by
  let a := max b (9/25)
  have hba : b ≤ a := le_max_left _ _
  have h₉ : 9/25 ≤ a := le_max_right _ _
  have ha := hb.trans_le hba
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
    (Square.eventually_poly_mul_pow ha.le (max_lt hb' hc) 53 4)] with n hn
  simp only [Nat.cast_add, Nat.cast_one] at hn
  have h₁ : 1 ≤ (n : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₄ : (n : ℝ)+1 ≤ ((n : ℝ)+1)^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ h₁ (by decide : 1 ≤ (4:ℕ))
  have hb₁ : b^(n+1) ≤ ((n : ℝ)+1)^4 * a^(n+1) :=
    (pow_le_pow_left₀ hb.le hba _).trans
      (le_mul_of_one_le_left (pow_nonneg ha.le _) (h₁.trans h₄))
  have hq : (1/4 : ℝ) ≤ a := by linarith
  calc
    Pairs.error n (b^(n+1)) =
        50 * ((n : ℝ)+1)^4 * (9/25 : ℝ)^(n+1) +
          (b^(n+1) + 2 * ((n : ℝ)+1) * (1/4 : ℝ)^(n+1)) := by
      unfold Pairs.error Pairs.loss
      rw [pow_succ (9/25 : ℝ)]
      ring
    _ ≤ 50 * ((n : ℝ)+1)^4 * a^(n+1) +
          (((n : ℝ)+1)^4 * a^(n+1) + 2 * ((n : ℝ)+1)^4 * a^(n+1)) := by
      refine add_le_add ?_ (add_le_add hb₁ ?_) <;> gcongr
    _ = 53 * ((n : ℝ)+1)^4 * a^(n+1) := by ring
    _ ≤ _ := hn.le

/-- The signed-pair formula with remainder base γ. -/
theorem uniform_square (T : ℝ) (hT : 0 ≤ T) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (n : ℝ) * δ^2 ≤ T →
      |prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample n n =>
        ((mat x).map (Int.castRingHom ℝ)).rank < n) - 2 * Pairs.main ρ δ n n| ≤ γ^n ∧
      |prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample n n =>
        ((mat x).map (Int.castRingHom ℝ)).rank = n-1) - 2 * Pairs.main ρ δ n n| ≤ γ^n ∧
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample n n =>
        ((mat x).map (Int.castRingHom ℝ)).rank ≤ n-2) ≤ γ^n := by
  obtain ⟨b, hb₁, hb'⟩ := exists_between gamma_gt
  have hb : 0 < b := lt_trans (by positivity) hb₁
  have hγ : γ < 1/2 := by
    have : Real.exp (-z) < 1 := Real.exp_lt_one_iff.mpr (by unfold z; norm_num)
    unfold γ
    linarith
  obtain ⟨w, hw, hg⟩ := square_base T hT b hb₁
  have hr := square_rate hb hb' (lt_trans (by norm_num) (base_gt.trans gamma_gt))
  refine ⟨min w (1/4), lt_min hw (by norm_num), ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hg.and (hr.and (eventually_ge_atTop 1)))
  filter_upwards [eventually_ge_atTop (N+1), hg, Pairs.eventually_small T]
    with n hn hgn hs ρ δ hρ hρ' hd
  obtain ⟨hρw, hρ4⟩ := le_min_iff.mp hρ'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨hgk, hrk, hk⟩ := hN k (by omega)
  have hdk : (k : ℝ) * δ^2 ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) (sq_nonneg δ)).trans hd
  have hek : Pairs.exception ρ δ k ≤ (3/5)^k :=
    (hgk ρ δ hρ hρw hdk).trans (pow_le_pow_left₀ hb.le (by linarith) k)
  exact Pairs.square_bounds (hs ρ δ hρ hρ4 hd) hk hek (hgn ρ δ hρ hρw hd) hrk

end FiniteMath.Boundary.Explicit
end
