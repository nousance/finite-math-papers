module

public import Review.CorankFastProof.Words
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

/-! # A common support for many light words -/

noncomputable section
namespace CorankFast
open Finset Sparse
open scoped BigOperators Classical

variable {N k t : ℕ}

lemma le_two_rpow {x : ℝ} (hx : 0 < x) : x ≤ (2:ℝ) ^ x := by
  have h2 : (1:ℝ) < 2 := by norm_num
  rw [← Real.log_le_log_iff hx (by positivity), Real.log_rpow (by norm_num)]
  have h := Real.log_le_sub_one_of_pos (show 0 < x * (1/2) by positivity)
  rw [Real.log_mul hx.ne' (by norm_num), one_div, Real.log_inv] at h
  nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- The number of light patterns on at most `k` positions. -/
lemma patterns {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/16) :
    (Real.exp 1 / (2*ρ^2)) ^ (2*k*ρ^2) ≤ (2:ℝ) ^ (16*k*ρ/3) := by
  have h1 : 1/ρ ≤ (2:ℝ) ^ (1/ρ) := le_two_rpow (by positivity)
  have h2 : Real.exp 1 / (2*ρ^2) ≤ (2:ℝ) ^ (1 + 2/ρ) := by
    have e : Real.exp 1 / (2*ρ^2) = Real.exp 1 / 2 * (1/ρ)^2 := by field_simp
    have h3 : (1/ρ)^2 ≤ ((2:ℝ) ^ (1/ρ))^2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [Real.rpow_add (by norm_num), Real.rpow_one, e, show 2/ρ = 1/ρ*(2:ℕ) by push_cast; ring,
      Real.rpow_mul_natCast (by norm_num)]
    exact mul_le_mul (by linarith [Real.exp_one_lt_three]) h3 (by positivity) (by norm_num)
  refine (Real.rpow_le_rpow (by positivity) h2 (by positivity)).trans ?_
  rw [← Real.rpow_mul (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have e : (1 + 2/ρ) * (2*k*ρ^2) = 2*k*ρ*ρ + 4*k*ρ := by field_simp; ring
  rw [e]
  have : 2*(k:ℝ)*ρ*ρ ≤ 2*k*ρ*(1/16) := mul_le_mul_of_nonneg_left hρ' (by positivity)
  have : 0 ≤ (k:ℝ)*ρ := by positivity
  linarith

lemma sum_flag {X : Type*} [Fintype X] (Y : Finset X) : ∑ x, Smooth.flag (x ∈ Y) = (#Y : ℝ) := by
  have h (x : X) : Smooth.flag (x ∈ Y) = if x ∈ Y then 1 else 0 := by
    unfold Smooth.flag; split_ifs <;> rfl
  rw [sum_congr rfl fun x _ => h x, sum_boole]
  simp

/-- Many light words in a space of dimension `k`. Sums of two of them give many independent words
on a small common support. -/
theorem common_support {a : ℝ} (A : Submodule (ZMod 2) (Vec N))
    (hA : Module.finrank (ZMod 2) A ≤ k) (hk : t ≤ k) (ht : 18 ≤ t) (Y : Finset (Vec N))
    (hY : ∀ y ∈ Y, y ∈ A ∧ (weight y : ℝ) ≤ a) (hc : 2 ^ t ≤ #Y) :
    ∃ (I : Finset (Fin N)) (w : Fin (t/2) → Vec N), (#I : ℝ) * t^2 ≤ 256 * k^2 * a ∧
      LinearIndependent (ZMod 2) w ∧ ∀ j, w j ∈ A ∧ On I (w j) ∧ (weight (w j) : ℝ) ≤ 2*a := by
  have htR : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hkR : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have htk : (t:ℝ) ≤ k := by exact_mod_cast hk
  set ρ : ℝ := t/(16*k) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ' : ρ ≤ 1/16 := by
    rw [hρdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hYpos : (0:ℝ) < #Y := by
    exact_mod_cast (by positivity : 0 < 2^t).trans_le hc
  let f (i : Fin N) : ℕ := #{y ∈ Y | y i ≠ 0}
  let I : Finset (Fin N) := univ.filter fun i => ρ^2 * #Y < f i
  -- the number of nonzero entries on a set of positions
  have swap (K : Finset (Fin N)) : ∑ y ∈ Y, #{i ∈ K | y i ≠ 0} = ∑ i ∈ K, f i :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (y : Vec N) i => y i ≠ 0)
  have hI : (#I : ℝ) * t^2 ≤ 256 * k^2 * a := by
    have h1 : (#I : ℝ) * (ρ^2 * #Y) ≤ a * #Y := by
      calc (#I : ℝ) * (ρ^2 * #Y) = ∑ _i ∈ I, ρ^2 * #Y := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ I, (f i : ℝ) := sum_le_sum fun i hi => (mem_filter.mp hi).2.le
        _ ≤ ∑ i, (f i : ℝ) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun _ _ _ => Nat.cast_nonneg _
        _ = ∑ y ∈ Y, (weight y : ℝ) := by
          have := swap univ
          exact_mod_cast this.symm
        _ ≤ ∑ _y ∈ Y, a := sum_le_sum fun y hy => (hY y hy).2
        _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
    have h2 : (#I : ℝ) * ρ^2 ≤ a := by
      apply le_of_mul_le_mul_right _ hYpos
      linarith
    have e : (#I : ℝ) * t^2 = 256 * k^2 * (#I * ρ^2) := by rw [hρdef]; field_simp; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  obtain ⟨K, hK, hKI, hoff⟩ := coordinates_off A hA I
  let wt (y : Vec N) : ℕ := #{i ∈ K | y i ≠ 0}
  let Y1 := Y.filter fun y => (wt y : ℝ) ≤ 2*k*ρ^2
  have hY1 : (#Y : ℝ) ≤ 2 * #Y1 := by
    have h1 : ∑ y ∈ Y, (wt y : ℝ) ≤ k * (ρ^2 * #Y) := by
      calc ∑ y ∈ Y, (wt y : ℝ) = ∑ i ∈ K, (f i : ℝ) := by exact_mod_cast swap K
        _ ≤ ∑ _i ∈ K, ρ^2 * #Y := sum_le_sum fun i hi => by
          by_contra! h
          exact hKI i hi (mem_filter.mpr ⟨mem_univ _, h⟩)
        _ = #K * (ρ^2 * #Y) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (by positivity)
    have h2 : (#(Y.filter fun y => ¬ (wt y : ℝ) ≤ 2*k*ρ^2) : ℝ) * (2*k*ρ^2) ≤
        ∑ y ∈ Y, (wt y : ℝ) := by
      calc _ = ∑ _y ∈ Y.filter fun y => ¬ (wt y : ℝ) ≤ 2*k*ρ^2, 2*k*ρ^2 := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ Y.filter fun y => ¬ (wt y : ℝ) ≤ 2*k*ρ^2, (wt y : ℝ) :=
          sum_le_sum fun y hy => (not_le.mp (mem_filter.mp hy).2).le
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ => Nat.cast_nonneg _
    have h3 : (#Y1 : ℝ) + #(Y.filter fun y => ¬ (wt y : ℝ) ≤ 2*k*ρ^2) = #Y := by
      rw [← Nat.cast_add]
      exact congrArg _ (card_filter_add_card_filter_not (s := Y) fun y => (wt y : ℝ) ≤ 2*k*ρ^2)
    have h4 : (#(Y.filter fun y => ¬ (wt y : ℝ) ≤ 2*k*ρ^2) : ℝ) * 2 ≤ #Y := by
      have hp : 0 < (k:ℝ) * ρ^2 := by positivity
      apply le_of_mul_le_mul_right _ hp
      nlinarith
    linarith
  let pat (y : Vec N) : Vec N := fun i => if i ∈ K then y i else 0
  have hpat (y : Vec N) : weight (pat y) = wt y := by
    unfold weight
    congr 1
    ext i
    by_cases hi : i ∈ K <;> simp [pat, hi]
  have hP : (#(Y1.image pat) : ℝ) ≤ (2:ℝ) ^ ((t:ℝ)/3) := by
    refine (ball K (x := 2*ρ^2) (s := 2*k*ρ^2) (M := k) (by positivity) ?_
      (by exact_mod_cast hK) (by linarith) _ ?_).trans ?_
    · nlinarith
    · intro v hv
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
      refine ⟨fun i hi => ?_, ?_⟩
      · by_contra h
        exact hi (ite_eq_right h)
      · rw [hpat]
        exact (mem_filter.mp hy).2
    · refine (patterns hρ hρ').trans (le_of_eq ?_)
      congr 1
      rw [hρdef]; field_simp
  have hne : Y1.Nonempty := by
    rw [← card_pos]
    by_contra h
    have h0 : #Y1 = 0 := by omega
    rw [h0, Nat.cast_zero] at hY1
    linarith
  have hmul : #(Y1.image pat) * 2^(t/2+1) ≤ #Y1 := by
    have h1 : (2:ℝ)^t ≤ #Y := by exact_mod_cast hc
    have h2 : (2:ℝ) ^ ((t:ℝ)/3) * 2^(t/2+1) * 2 ≤ 2^t := by
      rw [mul_assoc, ← pow_succ, ← Real.rpow_natCast 2 t, ← Real.rpow_natCast 2 (t/2+1+1),
        ← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h3 : ((t/2 : ℕ) : ℝ) ≤ t/2 := Nat.cast_div_le
      have h4 : (18:ℝ) ≤ t := by exact_mod_cast ht
      push_cast at *
      linarith
    have h5 : (#(Y1.image pat) : ℝ) * 2^(t/2+1) ≤ #Y1 := by
      have := mul_le_mul_of_nonneg_right hP (by positivity : (0:ℝ) ≤ 2^(t/2+1))
      linarith
    exact_mod_cast h5
  obtain ⟨c, _, hfib⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (fun a ha => mem_image_of_mem pat ha) (hne.image pat) hmul
  let Y2 := Y1.filter fun y => pat y = c
  obtain ⟨y0, h0⟩ : Y2.Nonempty := card_pos.mp ((by positivity : 0 < 2^(t/2+1)).trans_le hfib)
  have hin {y} (hy : y ∈ Y2) : y ∈ A ∧ (weight y : ℝ) ≤ a :=
    hY y (mem_filter.mp (mem_filter.mp hy).1).1
  let Y3 := Y2.image (· - y0)
  have hY3 : 2^(t/2+1) ≤ #Y3 := by
    rw [card_image_of_injective _ sub_left_injective]
    exact hfib
  have hpr : (Fintype.card (Smooth.Cube (Fin N)) : ℝ) * Smooth.pr (fun x : Vec N => x ∈ Y3) = #Y3 := by
    rw [Smooth.pr, Fintype.card_mul_expect]
    exact sum_flag Y3
  have hcount := Smooth.independent_count (I := Fin N) (s := t/2) (fun x : Vec N => x ∈ Y3) (by
    rw [hpr]; exact_mod_cast hY3)
  rw [hpr] at hcount
  have hpos : (0:ℝ) < (#Y3 / 2)^(t/2) := by
    have : (0:ℝ) < #Y3 := by exact_mod_cast (by positivity : 0 < 2^(t/2+1)).trans_le hY3
    positivity
  obtain ⟨w, -, hw⟩ := exists_ne_zero_of_sum_ne_zero (hpos.trans_le hcount).ne'
  have hw' : LinearIndependent (ZMod 2) w ∧ ∀ j, w j ∈ Y3 := by
    by_contra h
    exact hw (ite_eq_right h)
  refine ⟨I, w, hI, hw'.1, fun j => ?_⟩
  obtain ⟨y, hy, hyw⟩ := mem_image.mp (hw'.2 j)
  rw [← hyw]
  have hA' := A.sub_mem (hin hy).1 (hin h0).1
  refine ⟨hA', fun i hi => ?_, ?_⟩
  · by_contra hiI
    refine hi (hoff _ hA' (fun l hl => ?_) i hiI)
    have e := congrFun ((mem_filter.mp hy).2.trans (mem_filter.mp h0).2.symm) l
    simp only [pat, ite_eq_left hl] at e
    rw [Pi.sub_apply, e, sub_self]
  · have h1 := (Nat.cast_le (α := ℝ)).mpr (weight_sub y y0)
    push_cast at h1
    linarith [(hin hy).2, (hin h0).2]

end CorankFast
