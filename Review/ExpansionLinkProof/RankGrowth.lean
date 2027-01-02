module

public import Review.ExpansionLinkProof.RankBridge
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! # Growth of the number of signed partitions and of a fixed sector -/

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkRank

open Filter Finset Topology
open FiniteMath.Boundary.Links

/-- Maps that miss a label, counted through the expansion of a power in falling factorials. -/
theorem miss_nat (t a : ℕ) (ha : 1 ≤ a) :
    a^t ≤ a.factorial * Nat.stirlingSecond t a + a * (a-1)^t := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' ha
  rw [Nat.add_sub_cancel]
  have h1 : (c+1)^t = ∑ j ∈ range (c+2), Nat.stirlingSecond t j * (c+1).descFactorial j := by
    rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial]
    rcases le_total (t+1) (c+2) with h | h
    · refine sum_subset (range_mono h) fun j _ hj => ?_
      rw [Nat.stirlingSecond_eq_zero_of_lt (by simpa using hj), zero_mul]
    · symm
      refine sum_subset (range_mono h) fun j _ hj => ?_
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by have : ¬ j < c + 2 := fun h => hj (mem_range.mpr h); omega), mul_zero]
  have h2 : ∑ j ∈ range (c+1), Nat.stirlingSecond t j * c.descFactorial j ≤ c^t := by
    rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial c t]
    rcases le_total (t+1) (c+1) with h | h
    · refine (sum_subset (range_mono h) fun j _ hj => ?_).ge
      rw [Nat.stirlingSecond_eq_zero_of_lt (by simpa using hj), zero_mul]
    · exact sum_le_sum_of_subset (range_mono h)
  rw [h1, sum_range_succ, Nat.descFactorial_self, add_comm, mul_comm (Nat.stirlingSecond t (c+1))]
  refine Nat.add_le_add_left (le_trans ?_ (Nat.mul_le_mul_left _ h2)) _
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [mul_left_comm]
  refine Nat.mul_le_mul_left _ ?_
  cases j with
  | zero => simp
  | succ i =>
    rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
    have hi : 1 ≤ c - i := by have := mem_range.mp hj; omega
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hi)

theorem onto_le (t a : ℕ) : a.factorial * Nat.stirlingSecond t a ≤ a^t := by
  rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial]
  by_cases h : a ≤ t
  · have := single_le_sum (f := fun j => Nat.stirlingSecond t j * a.descFactorial j)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le h))
    simpa [Nat.descFactorial_self, mul_comm] using this
  · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega)]
    simp

variable {a b : ℕ}

theorem miss_real (ha : 1 ≤ a) (t : ℕ) :
    1 - (a.factorial * Nat.stirlingSecond t a : ℝ) / a^t ≤ a * (1 - 1/a)^t := by
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  have h : ((a:ℝ))^t ≤ a.factorial * Nat.stirlingSecond t a + a * ((a:ℝ)-1)^t := by
    have := miss_nat t a ha
    have h' : ((a^t : ℕ) : ℝ) ≤ ((a.factorial * Nat.stirlingSecond t a + a * (a-1)^t : ℕ) : ℝ) := by
      exact_mod_cast this
    simpa [Nat.cast_sub ha] using h'
  have he : (a:ℝ) * (1 - 1/a)^t = a * ((a:ℝ)-1)^t / a^t := by
    rw [one_sub_div hp.ne', div_pow, mul_div_assoc]
  rw [he, sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity), one_mul]
  linarith

theorem onto_tendsto (ha : 1 ≤ a) :
    Tendsto (fun t : ℕ => (a.factorial * Nat.stirlingSecond t a : ℝ) / a^t) atTop (𝓝 1) := by
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hq : Tendsto (fun t : ℕ => (a:ℝ) * (1 - 1/a)^t) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (sub_nonneg.mpr ((div_le_one hp).mpr h1)) (sub_lt_self 1 (by positivity : (0:ℝ) < 1/a))
    simpa using h.const_mul (a:ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hq.const_sub 1)
    tendsto_const_nhds (fun t => ?_) (fun t => ?_)
  · have := miss_real ha t
    rw [one_div] at this
    dsimp only
    linarith
  · dsimp only
    rw [div_le_one (by positivity)]
    exact_mod_cast onto_le t a

theorem blocks_real (t : ℕ) (h : a ≤ t) (ha : 1 ≤ a) :
    (blocks t a : ℝ) / ((2*a)^t / (2^a * a.factorial)) =
      (a.factorial * Nat.stirlingSecond t a : ℝ) / a^t := by
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [blocks, ite_eq_left h, Nat.add_sub_cancel_left, mul_pow, pow_add 2]
  push_cast
  field_simp

theorem blocks_tendsto (ha : 1 ≤ a) :
    Tendsto (fun t : ℕ => (blocks t a : ℝ) / ((2*a)^t / (2^a * a.factorial))) atTop (𝓝 1) := by
  refine (onto_tendsto ha).congr' ?_
  filter_upwards [eventually_ge_atTop a] with t ht
  exact (blocks_real t ht ha).symm

theorem sector_split (m n d : ℕ) (hd : 1 ≤ d) :
    sector m n d a b = blocks m a * blocks n b * sector a b d a b := by
  rw [sector_eq, sector_eq, blocks_eq, blocks_eq, Fiber.compress m n d a b hd]

theorem sector_tendsto (d : ℕ) (hd : 1 ≤ d) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Tendsto (fun z : ℕ × ℕ => (sector z.1 z.2 d a b : ℝ) / ((2*a)^z.1 * (2*b)^z.2))
      (atTop ×ˢ atTop) (𝓝 (sector a b d a b / (2^a * a.factorial * (2^b * b.factorial)))) := by
  have hpa : (0:ℝ) < a := by exact_mod_cast ha
  have hpb : (0:ℝ) < b := by exact_mod_cast hb
  have h := (((blocks_tendsto ha).comp tendsto_fst).mul
    ((blocks_tendsto hb).comp (tendsto_snd (f := (atTop : Filter ℕ))))).mul_const
      ((sector a b d a b : ℝ) / (2^a * a.factorial * (2^b * b.factorial)))
  rw [one_mul, one_mul] at h
  refine h.congr fun z => ?_
  dsimp only [Function.comp]
  rw [sector_split z.1 z.2 d hd]
  push_cast
  field_simp

theorem root_tendsto (d : ℕ) (hd : 1 ≤ d) (ha : 1 ≤ a) (hb : 1 ≤ b) (h : 0 < sector a b d a b) :
    Tendsto (fun n : ℕ => (sector n n d a b : ℝ)^(1/(n:ℝ))) atTop (𝓝 (4*a*b)) := by
  have hpa : (0:ℝ) < a := by exact_mod_cast ha
  have hpb : (0:ℝ) < b := by exact_mod_cast hb
  have hs := (sector_tendsto d hd ha hb).comp
    ((tendsto_id (α := ℕ)).prodMk (tendsto_id (α := ℕ)))
  have hc : (sector a b d a b : ℝ) / (2^a * a.factorial * (2^b * b.factorial)) ≠ 0 := by
    have : (0:ℝ) < sector a b d a b := by exact_mod_cast h
    positivity
  have hr := (hs.rpow (tendsto_one_div_atTop_nhds_zero_nat) (Or.inl hc)).const_mul (4*a*b : ℝ)
  rw [Real.rpow_zero, mul_one] at hr
  refine hr.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  dsimp only [Function.comp, id]
  have he : ((2*a:ℝ)^n * (2*b)^n) = (4*a*b)^n := by
    rw [← mul_pow]
    ring
  rw [he, Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast (4*a*b : ℝ) n,
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hn', Real.rpow_one]
  field_simp

end FiniteMath.Verification.ExpansionLinkRank
end
