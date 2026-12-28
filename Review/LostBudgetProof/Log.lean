module

public import Review.LostBudgetProof.Scales

@[expose] public section

/-!
# The logarithm in the lower bound for preassigned sizes
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostBudget
open LostSample LostTypes LostRisk LostStable LostMove LostFit LostSharp

/-- The error for the two tilted mixtures, when all groups together tell little. -/
theorem tilted_risk {m₀ : ℕ} {c : Fin m₀ → Fin m₀} (F : Frame c)
    [MeasurableSingletonClass (Types (LostLabels.renamings c))] {M h : ℕ} (Mh : M ≤ h) {m : ℕ → ℝ}
    (W : Tilts M m) (hb : 0 < LostLabels.largest c) (he : 2 ≤ LostLabels.largest c * (M-1)) {δ : ℝ}
    (hδ : ∀ j < 3, ∀ k < 3, j ≠ k → ∀ s < LostLabels.largest c,
      δ ≤ LostSharp.apart (LostLabels.largest c) j k s) {ρ : Set.Icc (0:ℝ) 1} (r1 : (ρ:ℝ) ≤ 1/2)
    {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1/12) {k : ℕ} (l : Fin k → ℕ)
    (few : 144 * a^2 * ∑ i, min 1 ((l i * (ρ:ℝ)^2)^2) ≤ 1/4) :
    ENNReal.ofReal (2*a*(ρ*δ)/8) ≤ riskList (LostLabels.renamings c) h l := by
  have h2 := W.two
  have aa : |a| ≤ 1/12 := by rwa [abs_of_nonneg a0]
  have aa' : |-a| ≤ 1/12 := by rwa [abs_neg]
  have t1 : ∀ i : Fin M, 0 < tilt M m a i := fun i => W.tilt_pos aa i.2
  have t2 : ∀ i : Fin M, 0 < tilt M m (-a) i := fun i => W.tilt_pos aa' i.2
  have p1 : IsProbabilityMeasure (tilted F M m ρ a) := mix_probability _ t1 (W.tilt_sum a)
  have p2 : IsProbabilityMeasure (tilted F M m ρ (-a)) := mix_probability _ t2 (W.tilt_sum (-a))
  let φ : C(Types (LostLabels.renamings c), ℝ) := ⟨fun s => typeDist _ s (F.type ρ 1), dist_continuous _⟩
  have φe (s) : φ s = typeDist _ s (F.type ρ 1) := rfl
  have R := two_points_list (h := h) (l := l) p1 p2 (mix_atMost Mh _ _) (mix_atMost Mh _ _) φ
    (fun s s' => by have := typeDist_triangle s s' (F.type ρ 1); rw [φe, φe]; linarith) (by
      refine (Finset.sum_le_sum fun i _ => tilted_near F W hb he r1 a0 a1 (l i)).trans ?_
      rw [← Finset.mul_sum]
      exact few)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) R
  refine div_le_div_of_nonneg_right (le_trans ?_ (le_abs_self _)) (by norm_num)
  rw [tilted, tilted, mix_integral _ t1, mix_integral _ t2, ← Finset.sum_sub_distrib,
    Fin.sum_univ_eq_sum_range (fun i => tilt M m a i * φ (F.type ρ i) - tilt M m (-a) i * φ (F.type ρ i)) M]
  have low : ∑ k ∈ range M, 2*a*((if k = 1 then 0 else (-1)^k * m k) * (ρ*δ)) ≤
      ∑ k ∈ range M, (tilt M m a k * φ (F.type ρ k) - tilt M m (-a) k * φ (F.type ρ k)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have kM := Finset.mem_range.mp hk
    have h3 := W.three
    have e : tilt M m a k * φ (F.type ρ k) - tilt M m (-a) k * φ (F.type ρ k) =
        2*a*((-1)^k * m k * φ (F.type ρ k)) := by unfold tilt; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases k1 : k = 1
    · subst k1
      simp [φe, typeDist_self]
    · rw [ite_eq_right k1]
      have ev : (-1:ℝ)^k = 1 := by
        obtain rfl | rfl : k = 0 ∨ k = 2 := by omega
        · simp
        · norm_num
      rw [ev, one_mul]
      exact mul_le_mul_of_nonneg_left (F.apart hδ ρ (by omega) (by omega) k1) (W.pos k kM).le
  refine le_trans (le_of_eq ?_) low
  rw [← Finset.mul_sum, ← Finset.sum_mul, W.even, one_mul]

/-- For every list of positive sizes with sum at most T some scale is seen badly. -/
theorem bad_scale {T J k : ℕ} (hJ : 1 ≤ J) (l : Fin k → ℕ) (hl : ∀ i, 1 ≤ l i) (lT : ∑ i, l i ≤ T) :
    ∃ j < J, J * ((4:ℝ)^(j+1) * ∑ i, min 1 (((l i:ℝ)/4^(j+1))^2)) ≤ 10/3*T := by
  by_contra! H
  have J0 : (0:ℝ) < J := by exact_mod_cast hJ
  have s1 : ∑ j ∈ range J, (4:ℝ)^(j+1) * ∑ i, min 1 (((l i:ℝ)/4^(j+1))^2) ≤ 10/3*T := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun i _ => scales (by exact_mod_cast hl i : (0:ℝ) < l i) J).trans ?_
    rw [← Finset.mul_sum, ← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast lT) (by norm_num)
  have s2 : ∑ _j ∈ range J, 10/3*(T:ℝ)/J < ∑ j ∈ range J,
      (4:ℝ)^(j+1) * ∑ i, min 1 (((l i:ℝ)/4^(j+1))^2) := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun j hj => ?_
    rw [div_lt_iff₀' J0]
    exact H j (Finset.mem_range.mp hj)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ J0.ne'] at s2
  linarith

/-- The logarithm of the budget counts the scales. -/
theorem log_scales {T : ℕ} (hT : 16 ≤ T) : Real.log (2*T) ≤ 9 * (Nat.log 16 T : ℝ) := by
  set J := Nat.log 16 T with hJ
  have J1 : 1 ≤ J := Nat.log_pos (by norm_num) hT
  have lt : T < 16^(J+1) := Nat.lt_pow_succ_log_self (by norm_num) T
  have T0 : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have J1' : (1:ℝ) ≤ J := by exact_mod_cast J1
  have h : (2*T:ℝ) ≤ 2^(5+4*J) := by
    have : 2*T ≤ 2^(5+4*J) := by
      have e : 2^(5+4*J) = 2*16^(J+1) := by
        rw [show (16:ℕ) = 2^4 by norm_num, ← pow_mul]; ring
      rw [e]; omega
    exact_mod_cast this
  have l2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith
  have l20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc _ ≤ Real.log (2^(5+4*J)) := Real.log_le_log (by positivity) h
    _ = ((5+4*J : ℕ):ℝ) * Real.log 2 := Real.log_pow _ _
    _ ≤ ((5+4*J : ℕ):ℝ) * 1 := mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg _)
    _ ≤ _ := by push_cast; linarith

theorem list_log (b h : ℕ) (hb : 0 < b) (hh : 2 ≤ h) (ex : ¬ (b = 1 ∧ h = 2)) : ∃ a : ℝ, 0 < a ∧
    ∀ (m : ℕ) (_ : 2 ≤ m) (c : Fin m → Fin m), LostLabels.largest c = b → ∀ (T : ℕ), 1 ≤ T →
      ENNReal.ofReal (a * √(Real.log (2*T)/T)) ≤ riskAny (LostLabels.renamings c) h T := by
  obtain ⟨δ, δ0, hδ⟩ := gap_exists hb 3
  obtain ⟨a₁, a10, H1⟩ := list_one b h hb (by omega)
  obtain ⟨M, M2, M3, Mh, he⟩ : ∃ M, 2 ≤ M ∧ M ≤ 3 ∧ M ≤ h ∧ 2 ≤ b*(M-1) := by
    by_cases b1 : b = 1
    · exact ⟨3, by omega, le_rfl, by omega, by omega⟩
    · exact ⟨2, le_rfl, by omega, hh, by omega⟩
  obtain ⟨w, W⟩ := tilts_exist M2 M3
  refine ⟨min (a₁/3) (δ/576), lt_min (by positivity) (by positivity), fun m hm c hc T hT => ?_⟩
  have T0 : (0:ℝ) < T := by exact_mod_cast hT
  have rT : (0:ℝ) < √T := Real.sqrt_pos.mpr T0
  rcases Nat.lt_or_ge T 16 with small | big
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (H1 m hm c hc T hT)
    have lg : Real.log (2*T) ≤ 9 := by
      have l2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith
      have h : (2*T:ℝ) ≤ 2^5 := by
        have : (T:ℝ) ≤ 16 := by exact_mod_cast small.le
        linarith
      calc _ ≤ Real.log (2^5) := Real.log_le_log (by positivity) h
        _ = ((5:ℕ):ℝ) * Real.log 2 := Real.log_pow _ _
        _ ≤ _ := by push_cast; linarith
    have s : √(Real.log (2*T)/T) ≤ 3 * (T:ℝ)^(-(1/2:ℝ)) := by
      rw [← root_power, Real.sqrt_div' _ T0.le, mul_one_div]
      refine div_le_div_of_nonneg_right ?_ rT.le
      calc √(Real.log (2*T)) ≤ √9 := Real.sqrt_le_sqrt lg
        _ = 3 := by rw [show (9:ℝ) = 3^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    calc _ ≤ a₁/3 * (3 * (T:ℝ)^(-(1/2:ℝ))) :=
          mul_le_mul (min_le_left _ _) s (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  · subst hc
    obtain ⟨F⟩ := frame_exists c (by simpa using hm)
    have sing := singletons (block_separates (c := c) hb)
    refine le_iInf fun k => le_iInf fun l => le_iInf fun ⟨hl, lT⟩ => ?_
    set J := Nat.log 16 T with hJ
    have J1 : 1 ≤ J := Nat.log_pos (by norm_num) big
    have J0 : (0:ℝ) < J := by exact_mod_cast J1
    have JT : (J:ℝ)*4^J ≤ T := by
      have h1 : 16^J ≤ T := Nat.pow_log_le_self 16 (by omega)
      have h2 : J ≤ 4^J := (Nat.lt_pow_self (by norm_num)).le
      have : J*4^J ≤ T := by
        calc _ ≤ 4^J*4^J := Nat.mul_le_mul_right _ h2
          _ = 16^J := by rw [← mul_pow]; norm_num
          _ ≤ T := h1
      exact_mod_cast this
    obtain ⟨j, hj, bad⟩ := bad_scale J1 l hl lT
    set q := √((J:ℝ)/T) with hq
    have q0 : 0 < q := Real.sqrt_pos.mpr (by positivity)
    have q2 : q^2 = J/T := Real.sq_sqrt (by positivity)
    let ρ : Set.Icc (0:ℝ) 1 := ⟨(1/2)^(j+1), by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
    have ρe : (ρ:ℝ) = (1/2)^(j+1) := rfl
    have ρ2 : (ρ:ℝ)^2 = 1/4^(j+1) := by
      rw [ρe, ← pow_mul, mul_comm, pow_mul]; norm_num [div_pow]
    set a := q*2^(j+1)/48 with ha
    have a0 : 0 ≤ a := by positivity
    have a2 : a^2 = J/T*4^(j+1)/2304 := by
      rw [ha, div_pow, mul_pow, q2, ← pow_mul, mul_comm (j+1) 2, pow_mul]; norm_num
    have a1 : a ≤ 1/12 := by
      have : a^2 ≤ (1/12)^2 := by
        rw [a2]
        have h1 : (4:ℝ)^(j+1) ≤ 4^J := pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : (J:ℝ)/T*4^(j+1) ≤ 1 := by
          rw [div_mul_eq_mul_div, div_le_one T0]
          exact (mul_le_mul_of_nonneg_left h1 J0.le).trans JT
        linarith
      exact le_of_sq_le_sq this (by norm_num)
    have few : 144 * a^2 * ∑ i, min 1 ((l i * (ρ:ℝ)^2)^2) ≤ 1/4 := by
      rw [ρ2, a2]
      simp only [mul_one_div]
      have : 1/T * (J * ((4:ℝ)^(j+1) * ∑ i, min 1 (((l i:ℝ)/4^(j+1))^2))) ≤ 1/T*(10/3*T) :=
        mul_le_mul_of_nonneg_left bad (by positivity)
      have e : 1/T*(10/3*(T:ℝ)) = 10/3 := by field_simp
      rw [e] at this
      calc _ = 144/2304 * (1/T * (J * ((4:ℝ)^(j+1) * ∑ i, min 1 (((l i:ℝ)/4^(j+1))^2)))) := by ring
        _ ≤ 144/2304*(10/3) := mul_le_mul_of_nonneg_left this (by norm_num)
        _ ≤ _ := by norm_num
    have ρs : (ρ:ℝ) ≤ 1/2 := by
      rw [ρe, pow_succ]
      have : (1/2:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (tilted_risk F Mh W hb he hδ ρs a0 a1 l few)
    have s : √(Real.log (2*T)/T) ≤ 3*q := by
      have : Real.log (2*T)/T ≤ 9*(J/T) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (log_scales big) T0.le
      calc _ ≤ √(9*(J/T)) := Real.sqrt_le_sqrt this
        _ = 3*q := by
          rw [Real.sqrt_mul (by norm_num), show (9:ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]
    have half : (2:ℝ)^(j+1) * (1/2)^(j+1) = 1 := by rw [← mul_pow]; norm_num
    calc _ ≤ δ/576*(3*q) := mul_le_mul (min_le_right _ _) s (Real.sqrt_nonneg _) (by positivity)
      _ = 2*a*(ρ*δ)/8 := by rw [ha, ρe]; linear_combination (-(q*δ/192)) * half

theorem lower_one (m h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h) : ∃ a : ℝ, 0 < a ∧ ∀ (c : Fin m → Fin m)
    (T : ℕ), 1 ≤ T → ENNReal.ofReal (a * (T:ℝ)^(-(1/2:ℝ))) ≤ riskAny (LostLabels.renamings c) h T := by
  have H : ∀ b, ∃ a : ℝ, 0 < b → 0 < a ∧ ∀ (m : ℕ) (_ : 2 ≤ m) (c : Fin m → Fin m),
      LostLabels.largest c = b → ∀ (T : ℕ), 1 ≤ T →
      ENNReal.ofReal (a * (T:ℝ)^(-(1/2:ℝ))) ≤ riskAny (LostLabels.renamings c) h T := fun b => by
    by_cases hb : 0 < b
    · obtain ⟨a, h⟩ := list_one b h hb hh
      exact ⟨a, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose f hf using H
  obtain ⟨a, a0, ha⟩ := least_of m f fun b hb => (hf b hb).1
  refine ⟨a, a0, fun c T hT => ?_⟩
  have hb := largest_pos c ⟨0, by omega⟩
  refine (ENNReal.ofReal_le_ofReal ?_).trans ((hf _ hb).2 m hm c rfl T hT)
  exact mul_le_mul_of_nonneg_right (ha _ hb (largest_le c)) (by positivity)

theorem lower_log (m h : ℕ) (hm : 2 ≤ m) (hh : 2 ≤ h) : ∃ a : ℝ, 0 < a ∧ ∀ (c : Fin m → Fin m)
    (T : ℕ), 1 ≤ T → ¬ (LostLabels.largest c = 1 ∧ h = 2) →
      ENNReal.ofReal (a * √(Real.log (2*T)/T)) ≤ riskAny (LostLabels.renamings c) h T := by
  have H : ∀ b, ∃ a : ℝ, 0 < b → 0 < a ∧ (¬ (b = 1 ∧ h = 2) → ∀ (m : ℕ) (_ : 2 ≤ m) (c : Fin m → Fin m),
      LostLabels.largest c = b → ∀ (T : ℕ), 1 ≤ T →
      ENNReal.ofReal (a * √(Real.log (2*T)/T)) ≤ riskAny (LostLabels.renamings c) h T) := fun b => by
    by_cases hb : 0 < b
    · by_cases ex : b = 1 ∧ h = 2
      · exact ⟨1, fun _ => ⟨one_pos, fun k => absurd ex k⟩⟩
      · obtain ⟨a, a0, h⟩ := list_log b h hb hh ex
        exact ⟨a, fun _ => ⟨a0, fun _ => h⟩⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose f hf using H
  obtain ⟨a, a0, ha⟩ := least_of m f fun b hb => (hf b hb).1
  refine ⟨a, a0, fun c T hT ex => ?_⟩
  have hb := largest_pos c ⟨0, by omega⟩
  refine (ENNReal.ofReal_le_ofReal ?_).trans ((hf _ hb).2 ex m hm c rfl T hT)
  exact mul_le_mul_of_nonneg_right (ha _ hb (largest_le c)) (Real.sqrt_nonneg _)

/-- One type: a single group is best up to constants. -/
theorem upper_one (m : ℕ) (hm : 2 ≤ m) : ∃ C : ℝ, ∀ (c : Fin m → Fin m) (T : ℕ), 1 ≤ T →
    riskAny (LostLabels.renamings c) 1 T ≤ ENNReal.ofReal (C * (T:ℝ)^(-(1/2:ℝ))) := by
  obtain ⟨_, C, _, H⟩ := equal_sizes m 1 hm le_rfl
  exact ⟨C, fun c T hT => (any_le_equal 1 T).trans (H c T hT).2⟩

end LostBudget
