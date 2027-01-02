module

public import Review.BallsWeightsProof.Main

@[expose] public section

/-! Theorem 3.1, the lower bound and the final form. -/

noncomputable section
namespace BallsWeights
open Finset BallsBalance BallsSigns
open scoped Classical
open BallsRect (A Q card_A card_Q sum_A compatible P)

variable {r n : ℕ}

theorem In_anti {L : Finset (Fin r → ℕ)} {a b : ℕ} (h : a ≤ b) : In L b ≤ In L a := by
  unfold In
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have i : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun θ => ‖phi L θ‖ ^ k) (cube r) := fun k =>
    (by fun_prop : Continuous fun θ => ‖phi L θ‖ ^ k).continuousOn.integrableOn_compact cube_compact
  exact MeasureTheory.setIntegral_mono (i b) (i a) fun θ => pow_le_pow_of_le_one (norm_nonneg _) (phi_le_one L θ) h

set_option maxHeartbeats 1600000 in
theorem lower (hr : 1 ≤ r) : ∃ (N₁ : ℕ), ∀ n : ℕ, 1 ≤ n → N₁ ≤ n → ∀ X : Table n, Half X →
    ∀ σ τ : Fin n → ℤ, (∀ i, σ i = 1 ∨ σ i = -1) → (∀ i, τ i = 1 ∨ τ i = -1) → Minimizing X (real σ) (real τ) →
    32 * matching (errors X (real σ) (real τ)) ≤ n →
    lead r * (KK r ^ n * (In (A r) n * In (Q r) n)) ≤ 8 * #(ball r X) * KK r ^ (4 * matching (errors X (real σ) (real τ))) := by
  obtain ⟨C₁, c₁, -, -, lab⟩ := labels hr
  have a1 : 1 ≤ #(A r) := card_pos.mpr ⟨_, (good_A r).zero⟩
  have q1' : 1 ≤ #(Q r) := card_pos.mpr ⟨_, (good_Q r).zero⟩
  have a1R : (1 : ℝ) ≤ #(A r) := by exact_mod_cast a1
  have q1R : (1 : ℝ) ≤ #(Q r) := by exact_mod_cast q1'
  set K : ℕ := #(A r) * #(Q r) with hK
  have KR : (K : ℝ) = KK r := by rw [hK]; push_cast; exact K_AQ r
  have K2 : 2 ≤ K := by
    rw [hK, card_A, card_Q]
    calc 2 ≤ (r + 1) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ Nat.one_le_two_pow
  have K2' : (2 : ℝ) ≤ K := by exact_mod_cast K2
  set q : ℝ := 1 - 1 / K with hq
  have q0 : 0 < q := by rw [hq, sub_pos, div_lt_one (by linarith)]; linarith
  have q1 : q < 1 := by linarith [show 0 < 1 / (K : ℝ) by positivity]
  have x0 : 0 < √q := Real.sqrt_pos.mpr q0
  have x1 : √q < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using q1
  obtain ⟨D, y, D0, y0, y1, tl⟩ := tail x0 x1 r
  have L0 := lead_pos r
  refine ⟨⌈4 * K * D⌉₊, fun n hn big X hX σ τ hσ hτ mn small => ?_⟩
  set H := errors X (real σ) (real τ)
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨M, sub, i1, i2, eq, cover⟩ := largest H
  set m := matching H
  have cR : #(M.image Prod.fst) = m := (card_image_of_injOn i1).trans eq
  have cC : #(M.image Prod.snd) = m := (card_image_of_injOn i2).trans eq
  have bτ := imbalance_cols X hX hσ hτ _ _ cR cC cover
  have bσ := imbalance_cols (fun i j => X j i) ⟨hX.2, hX.1⟩ hτ hσ _ _ cC cR
    (fun e he => (cover _ ((errors_swap X σ τ e).mp he)).symm)
  obtain ⟨R, R1, R2, R3⟩ := rebalance _ σ hσ cR.le bσ
  obtain ⟨C, C1, C2, C3⟩ := rebalance _ τ hτ cC.le bτ
  have neA : A r ≠ {0} := fun h => by have := card_A r; rw [h, card_singleton] at this; omega
  have neQ : Q r ≠ {0} := fun h => by
    have := (single_Q (r := r) ⟨0, hr⟩); rw [h, mem_singleton] at this
    have := congrFun this ⟨0, hr⟩; simp at this
  have z1 := held_zeros (good_A r) neA R σ hσ R3
  have z2 := held_zeros (good_Q r) neQ C τ hτ C3
  have hsub : ∀ {S : Finset (Fin r → ℕ)} {R : Finset (Fin n)}, 0 ∈ S → ∀ i, held R S i ⊆ S := by
    intro S R h i; unfold held; split_ifs; exacts [singleton_subset_iff.mpr h, Subset.rfl]
  have W := miss (good_A r).zero (good_Q r).zero (H := H) (σ := σ) (τ := τ) R C hK
    (zeros (held R (A r)) σ ×ˢ zeros (held C (Q r)) τ) (fun p hp => by
      obtain ⟨p1, p2⟩ := mem_product.mp hp
      obtain ⟨a, b⟩ := mem_filter.mp p1
      obtain ⟨a', b'⟩ := mem_filter.mp p2
      rw [Fintype.mem_piFinset] at a a'
      refine mem_filter.mpr ⟨mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => hsub (good_A r).zero i (a i),
        Fintype.mem_piFinset.mpr fun i => hsub (good_Q r).zero i (a' i)⟩, b, b', fun e he => ?_⟩
      rcases cover e he with h | h
      · have := a e.1; unfold held at this; rw [if_pos (R1 h), mem_singleton] at this
        rw [this, zero_dotProduct]
      · have := a' e.2; unfold held at this; rw [if_pos (C1 h), mem_singleton] at this
        rw [this, dotProduct_zero])
    (fun p hp => ⟨(mem_filter.mp (mem_product.mp hp).1).1, (mem_filter.mp (mem_product.mp hp).2).1⟩)
  rw [card_product] at W
  push_cast at W
  rw [z1, z2] at W
  set G := (#(A r) : ℝ) ^ (n - #R) * (#(Q r) : ℝ) ^ (n - #C) with hG
  have G0 : 0 < G := by positivity
  set J := In (A r) n * In (Q r) n with hJ
  have IA : 0 < In (A r) n := by
    obtain ⟨c, c0, l⟩ := (good_A r).lower; exact lt_of_lt_of_le (by positivity) (l n hn)
  have IQ : 0 < In (Q r) n := by
    obtain ⟨c, c0, l⟩ := (good_Q r).lower; exact lt_of_lt_of_le (by positivity) (l n hn)
  have J0 : 0 < J := mul_pos IA IQ
  have w1 : J * G ≤ In (A r) (n - #R) * (#(A r) : ℝ) ^ (n - #R) * (In (Q r) (n - #C) * (#(Q r) : ℝ) ^ (n - #C)) := by
    calc J * G = (In (A r) n * (#(A r) : ℝ) ^ (n - #R)) * (In (Q r) n * (#(Q r) : ℝ) ^ (n - #C)) := by rw [hJ, hG]; ring
      _ ≤ _ := by
        have h1 : In (A r) n ≤ In (A r) (n - #R) := In_anti (Nat.sub_le _ _)
        have h2 : In (Q r) n ≤ In (Q r) (n - #C) := In_anti (Nat.sub_le _ _)
        have := IA.trans_le h1; have := IQ.trans_le h2
        gcongr
  have qb : 2 * (K : ℝ) * q ^ (n - #R - #C) ≤ J / 2 := by
    have h1 : q ^ (n - #R - #C) ≤ √q ^ n := by
      have : q ^ (n - #R - #C) = √q ^ (2 * (n - #R - #C)) := by rw [pow_mul, Real.sq_sqrt q0.le]
      rw [this]; exact pow_le_pow_of_le_one x0.le x1.le (by omega)
    have h2 : √q ^ n ≤ D * J / n := by
      refine (tl n hn).trans ?_
      have : y ^ n ≤ 1 := pow_le_one₀ y0.le y1.le
      apply div_le_div_of_nonneg_right _ n0.le
      exact mul_le_of_le_one_right (by positivity) this
    have h3 : 4 * K * D ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast big)
    calc _ ≤ 2 * (K : ℝ) * (D * J / n) := by gcongr; exact h1.trans h2
      _ = (4 * K * D) * J / n / 2 := by ring
      _ ≤ n * J / n / 2 := by gcongr
      _ = J / 2 := by field_simp
  have w2 : J * G / 2 ≤ #(onto (A r) (Q r) H σ τ) := by
    have h1 : 2 * (K : ℝ) * (G * q ^ (n - #R - #C)) ≤ J / 2 * G := by
      calc _ = 2 * (K : ℝ) * q ^ (n - #R - #C) * G := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right qb G0.le
    linarith
  have b1 := (lab n X σ τ hσ hτ mn).1
  have p0 : (0 : ℝ) ≤ #(onto (Q r) (A r) H σ τ) := Nat.cast_nonneg _
  have b2 : lead r * (J * G) ≤ 4 * #(ball r X) := by
    have := mul_le_mul_of_nonneg_left w2 L0.le
    have := mul_nonneg L0.le p0
    linarith
  have g : KK r ^ n ≤ G * KK r ^ (4 * m) := by
    have e1 : (#(A r) : ℝ) ^ n ≤ (#(A r) : ℝ) ^ (n - #R) * (#(A r) : ℝ) ^ (4 * m) := by
      rw [← pow_add]; exact pow_le_pow_right₀ a1R (by omega)
    have e2 : (#(Q r) : ℝ) ^ n ≤ (#(Q r) : ℝ) ^ (n - #C) * (#(Q r) : ℝ) ^ (4 * m) := by
      rw [← pow_add]; exact pow_le_pow_right₀ q1R (by omega)
    rw [← K_AQ, mul_pow, mul_pow]
    calc _ ≤ ((#(A r) : ℝ) ^ (n - #R) * (#(A r) : ℝ) ^ (4 * m)) * ((#(Q r) : ℝ) ^ (n - #C) * (#(Q r) : ℝ) ^ (4 * m)) := by gcongr
      _ = _ := by rw [hG]; ring
  have K0 : 0 < KK r := by rw [← KR]; linarith
  calc _ ≤ lead r * (G * KK r ^ (4 * m) * J) := by gcongr
    _ = lead r * (J * G) * KK r ^ (4 * m) := by ring
    _ ≤ 4 * #(ball r X) * KK r ^ (4 * m) := by gcongr
    _ ≤ _ := by gcongr; norm_num

theorem self_mem (X : Table n) : X ∈ ball r X := by
  refine mem_filter.mpr ⟨mem_univ _, fun _ => rfl, fun _ => rfl, ?_⟩
  have : difference X X = 0 := by ext i j; simp [difference]
  rw [this, Matrix.rank_zero]; exact Nat.zero_le _

theorem center_signs (n : ℕ) : (∀ i, side0 n i = 1 ∨ side0 n i = -1) ∧ (∀ i, -side0 n i = 1 ∨ -side0 n i = -1) := by
  constructor <;> intro i <;> unfold side0 <;> split_ifs <;> simp

theorem center_min (n : ℕ) : Minimizing (center n) (real (side0 n)) (real fun j => -side0 n j) :=
  ⟨real_signs (center_signs n).1, real_signs (center_signs n).2, fun _ _ _ _ => by rw [center_errors]; simp⟩

theorem P_nonneg (H : Finset (Fin n × Fin n)) : 0 ≤ P r H := by
  unfold P compatible; positivity

theorem P_empty : P r (∅ : Finset (Fin n × Fin n)) = 1 := by
  have a0 : (0 : ℝ) < #(A r) := (good_A r).card_pos
  have q0 : (0 : ℝ) < #(Q r) := (good_Q r).card_pos
  unfold P compatible
  simp only [notMem_empty, false_imp_iff, imp_true_iff, filter_true, card_product, Fintype.card_piFinset, prod_const,
    card_univ, Fintype.card_fin]
  push_cast
  rw [div_self (by positivity), div_self (by positivity)]; norm_num

theorem matching_empty : matching (∅ : Finset (Fin n × Fin n)) = 0 := by
  obtain ⟨M, sub, -, -, eq, -⟩ := largest (∅ : Finset (Fin n × Fin n))
  rw [← eq, subset_empty.mp sub, card_empty]

theorem matching_le (H : Finset (Fin n × Fin n)) : matching H ≤ n := by
  obtain ⟨M, -, i, -, eq, -⟩ := largest H
  rw [← eq, ← card_image_of_injOn i]; simpa using card_le_univ (M.image Prod.fst)

set_option maxHeartbeats 1600000 in
theorem ratio (hr : 1 ≤ r) :
    (∃ C s : ℝ, 0 < s ∧ s < 1 ∧ 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → Even n → ∀ X : Table n, Half X →
      ∀ σ τ : Fin n → ℤ, (∀ i, σ i = 1 ∨ σ i = -1) → (∀ i, τ i = 1 ∨ τ i = -1) → Minimizing X (real σ) (real τ) →
      |(#(ball r X) : ℝ) / #(ball r (center n)) - P r (errors X (real σ) (real τ))| ≤
        C * s ^ matching (errors X (real σ) (real τ)) / n ∧
      (#(ball r X) : ℝ) / #(ball r (center n)) ≤ (1 + C) * s ^ matching (errors X (real σ) (real τ))) ∧
    ∃ a : ℝ, 0 < a ∧ ∀ n : ℕ, 1 ≤ n → Even n → ∀ X : Table n, Half X →
      ∀ σ τ : Fin n → ℤ, (∀ i, σ i = 1 ∨ σ i = -1) → (∀ i, τ i = 1 ∨ τ i = -1) → Minimizing X (real σ) (real τ) →
      a ≤ (#(ball r X) : ℝ) / #(ball r (center n)) * KK r ^ (32 * matching (errors X (real σ) (real τ))) := by
  obtain ⟨C, s, C0, s0, s1, sc⟩ := scale hr
  obtain ⟨N₁, low⟩ := lower hr
  have L0 := lead_pos r
  have K1 : 1 ≤ KK r := by
    rw [← K_AQ]; have a := (good_A r).card_pos; have b := (good_Q r).card_pos
    have a' : (1 : ℝ) ≤ #(A r) := by exact_mod_cast (by exact_mod_cast a : 0 < #(A r))
    have b' : (1 : ℝ) ≤ #(Q r) := by exact_mod_cast (by exact_mod_cast b : 0 < #(Q r))
    nlinarith
  have K0 : 0 < KK r := by linarith
  -- the center
  set N₀ : ℕ := ⌈2 * C⌉₊ + 1 with hN₀
  have cent : ∀ n : ℕ, 1 ≤ n → Even n → let G := lead r * (KK r ^ n * (In (A r) n * In (Q r) n)); 0 < G ∧
      |(#(ball r (center n)) : ℝ) - G| ≤ C * G / n := by
    intro n hn ev
    have IA : 0 < In (A r) n := by
      obtain ⟨c, c0, l⟩ := (good_A r).lower; exact lt_of_lt_of_le (by positivity) (l n hn)
    have IQ : 0 < In (Q r) n := by
      obtain ⟨c, c0, l⟩ := (good_Q r).lower; exact lt_of_lt_of_le (by positivity) (l n hn)
    refine ⟨by positivity, ?_⟩
    have h := (sc n hn (center n) (center_half ev) _ _ (center_signs n).1 (center_signs n).2 (center_min n)).1
    rwa [center_errors, P_empty, matching_empty, pow_zero, mul_one, mul_one] at h
  have pos0 : ∀ n, 1 ≤ (#(ball r (center n)) : ℝ) := fun n => by
    exact_mod_cast card_pos.mpr ⟨_, self_mem (r := r) (center n)⟩
  have half : ∀ n : ℕ, 1 ≤ n → N₀ ≤ n → Even n → let G := lead r * (KK r ^ n * (In (A r) n * In (Q r) n));
      G / 2 ≤ #(ball r (center n)) ∧ (#(ball r (center n)) : ℝ) ≤ 2 * G := by
    intro n hn big ev G
    obtain ⟨G0, h⟩ := cent n hn ev
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have b : 2 * C ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2 * C⌉₊ ≤ n by omega))
    have : C * G / n ≤ G / 2 := by rw [div_le_div_iff₀ n0 two_pos]; nlinarith
    have := abs_le.mp h
    constructor <;> linarith
  set S₀ : ℝ := (2 ^ (N₀ * N₀) + 1) * N₀ / s ^ N₀ with hS₀
  have S00 : 0 ≤ S₀ := by positivity
  refine ⟨⟨4 * C + S₀, s, s0, s1, by positivity, fun n hn ev X hX σ τ hσ hτ mn => ?_⟩, ?_⟩
  · have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨h1, h2⟩ := sc n hn X hX σ τ hσ hτ mn
    set H := errors X (real σ) (real τ)
    set m := matching H
    have sm : 0 < s ^ m := by positivity
    have P0 := P_nonneg (r := r) H
    have P1 : P r H ≤ 1 := h2.trans (pow_le_one₀ s0.le s1.le)
    have B0 := pos0 n
    set b := (#(ball r X) : ℝ)
    set b₀ := (#(ball r (center n)) : ℝ)
    have main : |b / b₀ - P r H| ≤ (4 * C + S₀) * s ^ m / n := by
      by_cases big : N₀ ≤ n
      · obtain ⟨G0, hc⟩ := cent n hn ev
        have hf := (half n hn big ev).1
        set G := lead r * (KK r ^ n * (In (A r) n * In (Q r) n))
        have b0 : 0 < b₀ := by linarith
        have e : b / b₀ - P r H = ((b - G * P r H) - (b₀ - G) * P r H) / b₀ := by field_simp; ring
        rw [e, abs_div, abs_of_pos b0, div_le_iff₀ b0]
        have t : |(b₀ - G) * P r H| ≤ C * G / n * s ^ m := by
          rw [abs_mul, abs_of_nonneg P0]; exact mul_le_mul hc h2 P0 (by positivity)
        refine (abs_sub _ _).trans ((add_le_add h1 t).trans ?_)
        have : C * G * s ^ m / n + C * G / n * s ^ m = 4 * C * s ^ m / n * (G / 2) := by ring
        rw [this]
        refine mul_le_mul ?_ hf (by positivity) (by positivity)
        gcongr; linarith
      · push Not at big
        have hb : b ≤ 2 ^ (N₀ * N₀) := by
          have : #(ball r X) ≤ 2 ^ (n * n) := (card_le_univ _).trans (by simp [pow_mul])
          have h' : #(ball r X) ≤ 2 ^ (N₀ * N₀) := this.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul big.le big.le))
          calc b ≤ ((2 ^ (N₀ * N₀) : ℕ) : ℝ) := Nat.cast_le.mpr h'
            _ = _ := by push_cast; rfl
        have hq : b / b₀ ≤ 2 ^ (N₀ * N₀) := (div_le_self (Nat.cast_nonneg _) B0).trans hb
        have hq0 : 0 ≤ b / b₀ := by positivity
        have l1 : |b / b₀ - P r H| ≤ 2 ^ (N₀ * N₀) + 1 := by
          have : (0 : ℝ) < 2 ^ (N₀ * N₀) := by positivity
          rw [abs_le]; constructor <;> linarith
        refine l1.trans ?_
        have mN : m ≤ N₀ := (matching_le H).trans big.le
        have sN : s ^ N₀ ≤ s ^ m := pow_le_pow_of_le_one s0.le s1.le mN
        have nN : (n : ℝ) ≤ N₀ := by exact_mod_cast big.le
        have : (2 : ℝ) ^ (N₀ * N₀) + 1 ≤ S₀ * s ^ m / n := by
          rw [le_div_iff₀ n0, hS₀, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          gcongr
        refine this.trans ?_
        gcongr; linarith
    refine ⟨main, ?_⟩
    have := (abs_le.mp main).2
    have t : (4 * C + S₀) * s ^ m / n ≤ (4 * C + S₀) * s ^ m := div_le_self (by positivity) n1
    linarith
  · set N₂ := max N₀ N₁
    set V : ℝ := (1 + C) * lead r * KK r ^ N₂ with hV
    have V0 : 0 < V := by positivity
    refine ⟨min (1 / 16) (1 / V), by positivity, fun n hn ev X hX σ τ hσ hτ mn => ?_⟩
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    set H := errors X (real σ) (real τ)
    set m := matching H
    have B0 := pos0 n
    have b1 : (1 : ℝ) ≤ #(ball r X) := by exact_mod_cast card_pos.mpr ⟨_, self_mem (r := r) X⟩
    have b0 : (0 : ℝ) < #(ball r (center n)) := by linarith
    obtain ⟨G0, hc⟩ := cent n hn ev
    rw [div_mul_eq_mul_div, le_div_iff₀ b0]
    by_cases c : N₂ ≤ n ∧ 32 * m ≤ n
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) b0.le).trans ?_
      have h1 := (half n hn ((le_max_left _ _).trans c.1) ev).2
      have h2 := low n hn ((le_max_right _ _).trans c.1) X hX σ τ hσ hτ mn c.2
      have h3 : KK r ^ (4 * m) ≤ KK r ^ (32 * m) := pow_le_pow_right₀ K1 (by omega)
      have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ #(ball r X) by linarith)
      linarith
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) b0.le).trans ?_
      have J1 : In (A r) n * In (Q r) n ≤ 1 := by
        have IQ : 0 ≤ In (Q r) n := by unfold In; positivity
        exact mul_le_one₀ (In_le_one n) IQ (In_le_one n)
      have up : (#(ball r (center n)) : ℝ) ≤ (1 + C) * lead r * KK r ^ n := by
        have h := (abs_le.mp hc).2
        have h' : C * (lead r * (KK r ^ n * (In (A r) n * In (Q r) n))) / n ≤ C * (lead r * (KK r ^ n * (In (A r) n * In (Q r) n))) :=
          div_le_self (by positivity) n1
        have h'' : lead r * (KK r ^ n * (In (A r) n * In (Q r) n)) ≤ lead r * KK r ^ n := by
          have := mul_le_mul_of_nonneg_left J1 (show 0 ≤ lead r * KK r ^ n by positivity)
          linarith
        nlinarith
      have e : KK r ^ n ≤ KK r ^ N₂ * KK r ^ (32 * m) := by
        rw [← pow_add]; refine pow_le_pow_right₀ K1 ?_
        rw [not_and_or, not_le, not_le] at c; omega
      rw [one_div, inv_mul_le_iff₀ V0]
      calc _ ≤ _ := up
        _ ≤ (1 + C) * lead r * (KK r ^ N₂ * KK r ^ (32 * m)) := by gcongr
        _ = V * (1 * KK r ^ (32 * m)) := by rw [hV]; ring
        _ ≤ _ := by gcongr

end BallsWeights
