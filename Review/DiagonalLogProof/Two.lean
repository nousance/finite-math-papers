module

public import Review.DiagonalLogProof.Deficiency
public import Review.DiagonalRank.Solution
public import Mathlib.Analysis.SpecialFunctions.Stirling

@[expose] public section

/-! # Rank two at half density -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalLog
open Finset Filter Topology
open DiagonalExpansion hiding R W B D
open FiniteMath.Verification.DiagonalIdentities
open FiniteMath.Verification.DiagonalFourth (HansonWrightStatement)
open FiniteMath.Verification.MarginRate (rank)
open scoped Classical Matrix.Norms.L2Operator Nat

theorem half {k : ℕ} (hk : 1 ≤ k) : density (2 * k) k = 1 / 2 := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  rw [density]; push_cast; field_simp

theorem card_low {n k : ℕ} (h : k ≤ n) : #{i : Fin n | (i : ℕ) < k} = k := by
  have := sum_act (n := n) h
  simp only [act, sum_boole] at this; exact_mod_cast this

/-- Two blocks. -/
theorem blocks_two {k : ℕ} (hk : 1 ≤ k) : ∃ H : Fin (2 * k) → Fin (2 * k) → Bool, Regular k k H ∧ rank H = 2 := by
  have c1 : #{i : Fin (2 * k) | (i : ℕ) < k} = k := card_low (by omega)
  have c2 : #{i : Fin (2 * k) | ¬ (i : ℕ) < k} = k := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * k)))) (fun i => (i : ℕ) < k)
    rw [c1, card_univ, Fintype.card_fin] at this; omega
  have cc : ∀ P : Prop, #{i : Fin (2 * k) | (P ↔ (i : ℕ) < k)} = k := by
    intro P
    by_cases hP : P
    · exact (congrArg Finset.card (by ext i; simp [hP])).trans c1
    · exact (congrArg Finset.card (by ext i; simp [hP])).trans c2
  have cb : ∀ b : Fin 2, #{i : Fin (2 * k) | (if (i : ℕ) < k then (0 : Fin 2) else 1) = b} = k := by
    intro b
    refine (congrArg Finset.card ?_).trans (cc (b = 0))
    ext i
    simp only [mem_filter, mem_univ, true_and]
    fin_cases b <;> by_cases hi : (i : ℕ) < k <;> simp [hi]
  set H : Fin (2 * k) → Fin (2 * k) → Bool := fun i j => decide (((i : ℕ) < k) ↔ (j : ℕ) < k) with hH
  have hr : Regular k k H := by
    constructor
    · intro i; exact (congrArg Finset.card (by ext j; simp [hH])).trans (cc ((i : ℕ) < k))
    · intro j; exact (congrArg Finset.card (by ext i; simp [hH]; tauto)).trans (cc ((j : ℕ) < k))
  refine ⟨H, hr, (FiniteMath.Verification.DiagonalRank.rank_blocks (by omega) hk rfl H hr).mpr
    ⟨2, fun i => if (i : ℕ) < k then 0 else 1, fun j => if (j : ℕ) < k then 0 else 1, cb, cb, ?_⟩⟩
  intro i j
  by_cases hi : (i : ℕ) < k <;> by_cases hj : (j : ℕ) < k <;> simp [hH, hi, hj]

theorem R_two {k : ℕ} (hk : 1 ≤ k) (H : Fin (2 * k) → Fin (2 * k) → Bool) (h : Regular k k H) (r : rank H = 2) :
    R k H = 4 ^ k / (2 * k).choose k := by
  have q := FiniteMath.Verification.DiagonalRank.half_density hk H h r
  rw [column_permutation (Function.Embedding.refl _) H, half hk]
  have e : (#{τ : Equiv.Perm (Fin (2 * k)) | Prescribed (Function.Embedding.refl (Fin (2 * k))) fun i j => H i (τ j)} : ℝ) / (2 * k)! =
      1 / (2 * k).choose k := by
    rw [← q]; congr 2; congr!
  rw [e, pow_mul]
  have : ((1 / 2 : ℝ) ^ 2) ^ k = 1 / 4 ^ k := by rw [← one_div_pow]; norm_num
  rw [this]; field_simp

theorem central {k : ℕ} (hk : 1 ≤ k) : (4 : ℝ) ^ k / (2 * k).choose k = Real.sqrt k * (Stirling.stirlingSeq k ^ 2 / Stirling.stirlingSeq (2 * k)) := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have c := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  rw [show 2 * k - k = k by omega] at c
  have c' : ((2 * k).choose k : ℝ) * k ! * k ! = (2 * k)! := by exact_mod_cast c
  have f0 : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have c0 : (0 : ℝ) < (2 * k).choose k := by exact_mod_cast Nat.choose_pos (show k ≤ 2 * k by omega)
  have E := Real.exp_pos 1
  rw [Stirling.stirlingSeq, Stirling.stirlingSeq, ← c']
  push_cast
  have s1 : Real.sqrt (2 * (2 * k)) = 2 * Real.sqrt k := by
    rw [show (2 : ℝ) * (2 * k) = 2 ^ 2 * k by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have s2 : Real.sqrt (2 * k) ^ 2 = 2 * k := Real.sq_sqrt (by positivity)
  have s0 : 0 < Real.sqrt k := Real.sqrt_pos.mpr k0
  have s3 : Real.sqrt k ^ 2 = k := Real.sq_sqrt k0.le
  have p1 : ((2 * k : ℝ) / Real.exp 1) ^ (2 * k) = 4 ^ k * ((k / Real.exp 1) ^ k) ^ 2 := by
    rw [show (2 * k : ℝ) / Real.exp 1 = 2 * (k / Real.exp 1) by ring, mul_pow, pow_mul, ← pow_mul (k / Real.exp 1), mul_comm k 2]; norm_num
  rw [s1, p1, div_pow, mul_pow, s2]
  set P := ((k : ℝ) / Real.exp 1) ^ k with hP
  have P0 : 0 < P := by positivity
  field_simp
  rw [s3]

theorem lim_two {η : ℝ} (hη : 0 < η) (h12 : η ≤ 1 / 2) (hw : HansonWrightStatement) :
    Tendsto (fun k : ℕ => mean (2 * k) (2 * k) k k (fun H => rank H = 2) (R k) / mean (2 * k) (2 * k) k k (fun _ => True) (R k) /
      Real.sqrt (Real.pi * (2 * k : ℕ) / (2 * Real.exp 1))) atTop (𝓝 1) := by
  obtain ⟨C, c, C0, c0, h⟩ := base hη hw
  -- the unconditional mean
  have two : Tendsto (fun k : ℕ => 2 * k) atTop atTop := tendsto_id.const_mul_atTop' (by norm_num)
  have l1 : Tendsto (fun k : ℕ => Real.log (mean (2 * k) (2 * k) k k (fun _ => True) (R k))) atTop (𝓝 (1 / 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have g : Tendsto (fun k : ℕ => (C + 1) * (1 / ((k : ℕ) : ℝ))) atTop (𝓝 0) := by
      have := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using this.const_mul (C + 1)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ g
    filter_upwards [eventually_ge_atTop 1] with k hk
    have k0 : (0 : ℝ) < k := by exact_mod_cast hk
    have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hh := half hk
    obtain ⟨H, hr, -⟩ := blocks_two hk
    obtain ⟨-, -, -, -, -, b⟩ := h (2 * k) (2 * k) k k (by omega) le_rfl (by rw [hh]; exact h12) (by rw [hh]; linarith) ⟨H, hr⟩
    have a1 : al (2 * k) k = 1 := by rw [al, hh]; norm_num
    have v1 : v (2 * k) (2 * k) k = 1 := by rw [v_eq, a1]; push_cast; field_simp
    rw [bb, v1, a1] at b
    push_cast at b
    have m1 : (0 : ℝ) < 2 * k - 1 := by linarith
    have e : (1 : ℝ) / 2 - 1 * (2 + 1 + 3 * 1) / (12 * (2 * k)) + (1 ^ 2 / (2 * k - 1) + 1 ^ 2 / (2 * k)) / 4 = 1 / 2 + (1 / (2 * k - 1) - 1 / (2 * k)) / 4 := by
      field_simp; ring
    rw [e] at b
    have b2 : (2 * k : ℝ) / (2 * k) ^ 3 ≤ 1 / k := by
      rw [div_le_div_iff₀ (by positivity) k0]; nlinarith [pow_pos k0 2, pow_pos k0 3]
    have b3 : 0 ≤ (1 / (2 * (k : ℝ) - 1) - 1 / (2 * k)) / 4 := by
      have := one_div_le_one_div_of_le m1 (by linarith : 2 * (k : ℝ) - 1 ≤ 2 * k); linarith
    have b4 : (1 / (2 * (k : ℝ) - 1) - 1 / (2 * k)) / 4 ≤ 1 / k := by
      have h1 : 1 / (2 * (k : ℝ) - 1) ≤ 1 / k := one_div_le_one_div_of_le k0 (by linarith)
      have h2 : 0 ≤ 1 / (2 * (k : ℝ)) := by positivity
      have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
      linarith
    have b5 : C * ((2 * k : ℝ) / (2 * k) ^ 3) ≤ C * (1 / k) := by gcongr
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨x1, x2⟩ := abs_le.mp b
    constructor <;> linarith
  have l2 : Tendsto (fun k : ℕ => mean (2 * k) (2 * k) k k (fun _ => True) (R k)) atTop (𝓝 (Real.exp (1 / 2))) := by
    refine ((Real.continuous_exp.tendsto _).comp l1).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hh := half hk
    obtain ⟨H, hr, -⟩ := blocks_two hk
    obtain ⟨b1, -⟩ := h (2 * k) (2 * k) k k (by omega) le_rfl (by rw [hh]; exact h12) (by rw [hh]; linarith) ⟨H, hr⟩
    exact Real.exp_log ((mul_pos_iff_of_pos_left (Real.exp_pos _)).mp (lt_of_lt_of_le c0 b1))
  -- Stirling
  have π0 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have s1 := Stirling.tendsto_stirlingSeq_sqrt_pi
  have s2 := s1.comp two
  have s3 := ((s1.pow 2).div s2 π0.ne').div l2 (Real.exp_pos _).ne'
  have s4 := s3.div_const (Real.sqrt Real.pi / Real.exp (1 / 2))
  have e : Real.sqrt Real.pi ^ 2 / Real.sqrt Real.pi / Real.exp (1 / 2) / (Real.sqrt Real.pi / Real.exp (1 / 2)) = 1 := by
    have := Real.exp_pos (1 / 2); field_simp
  rw [e] at s4
  refine s4.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨H, hr, h2⟩ := blocks_two hk
  have f0 : (0 : ℝ) < #(fam (2 * k) (2 * k) k k fun H => rank H = 2) := by exact_mod_cast card_pos.mpr ⟨H, mem_fam.mpr ⟨hr, h2⟩⟩
  have mF : mean (2 * k) (2 * k) k k (fun H => rank H = 2) (R k) = 4 ^ k / (2 * k).choose k := by
    refine le_antisymm (mean_le (by positivity) fun H hr h2 => (R_two hk H hr h2).le) (le_mean f0 fun H hr h2 => (R_two hk H hr h2).ge)
  have sq : Real.sqrt (Real.pi * (2 * k : ℕ) / (2 * Real.exp 1)) = Real.sqrt Real.pi * Real.sqrt k / Real.exp (1 / 2) := by
    have e1 : Real.pi * (2 * k : ℕ) / (2 * Real.exp 1) = (Real.pi * k) / Real.exp 1 := by push_cast; field_simp
    rw [e1, Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le, Real.exp_half]
  rw [mF, central hk, sq]
  have := Real.exp_pos (1 / 2)
  have s0 : 0 < Real.sqrt k := Real.sqrt_pos.mpr k0
  simp only [Pi.div_apply, Function.comp]
  field_simp

end DiagonalLog
