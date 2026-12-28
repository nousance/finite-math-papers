module

public import Review.MarginPolyExtra.Step

@[expose] public section

/-! # A pointwise tail estimate gives few exceptions for the integral

Within a fiber the smaller power at the lower precision is fixed. This is where
the exponent r, as opposed to n, enters the cost of the exceptional region. -/

noncomputable section
namespace MarginPoly
open Finset MarginGood MarginCost MeasureTheory
open scoped Classical

variable {n d s h r k : ℕ} {ε τ f B : ℝ}

def cell (X : Finset (Point n (s + 1))) (d : ℕ) (v : Point n h) : Finset (Point n (s + 1)) :=
  {u ∈ plane n d (s + 1) \ X | cut h u = v}

def largeOdd (A : Finset (Point n (s + 1))) (d : ℕ) (τ : ℝ) (y : Fin n → T) :=
  A.filter fun u => τ < oddHeight d u y

/-- The fixed-phase tail hypothesis, allowing a small exceptional set of lifts.
The normalization is Q^n lifts per point, Q = 2^k. -/
def FixedPhase (n d s h k : ℕ) (τ f : ℝ) : Prop :=
  ∃ X : Finset (Point n (s + 1)), (#X : ℝ) ≤ Real.exp (-(5 * n)) * ((2 : ℝ) ^ (s + 1)) ^ n ∧
    ∀ v ∈ plane n d h, height d v 0 ≤ 2 → ∀ y : Fin n → T,
      (#(largeOdd (cell X d v) d τ y) : ℝ) ≤ f * ((2 : ℝ) ^ k) ^ n

def charge (d h k r : ℕ) (τ : ℝ) (u : Point n (s + 1)) : ℝ :=
  (2 : ℝ) ^ n * (2 ^ k) ^ r * 2 ^ k * ∫ y, penalty d h r τ u y

lemma charge_nonneg (d h k r : ℕ) (τ : ℝ) (u : Point n (s + 1)) : 0 ≤ charge d h k r τ u :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => penalty_nonneg _ _ _ _ _ _)

lemma fiber_integral (r : ℕ) (v : Point n h) (X : Finset (Point n (s + 1)))
    (tail : ∀ y : Fin n → T, (#(largeOdd (cell X d v) d τ y) : ℝ) ≤ f * ((2 : ℝ) ^ k) ^ n) :
    ∑ u ∈ cell X d v, (∫ y, penalty d h r τ u y) ≤ f * ((2 : ℝ) ^ k) ^ n * power d r v := by
  have integ (u : Point n (s + 1)) : Integrable (penalty d h r τ u) := by
    simpa only [add_zero] using (penalty_int d h r τ u 0)
  rw [← integral_finsetSum _ (fun u _ => integ u), power, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ (fun u _ => integ u))
    (integrable_of_continuous (by fun_prop)) ?_
  intro y
  calc _ = (#(largeOdd (cell X d v) d τ y) : ℝ) * height d v y ^ r := by
        rw [← nsmul_eq_mul, ← sum_const, largeOdd, sum_filter]
        apply sum_congr rfl
        intro u hu
        have hu' := (mem_filter.1 hu).2
        unfold penalty
        simp only [Set.indicator, Set.mem_ofPred_eq, hu']
    _ ≤ _ := mul_le_mul_of_nonneg_right (tail y) (pow_nonneg (height_nonneg _ _ _) _)

lemma markov {ι : Type*} (A : Finset ι) (q : ι → ℝ) (q0 : ∀ i, 0 ≤ q i)
    {x M : ℝ} (x0 : 0 < x) (h : ∑ i ∈ A, q i ≤ M * x) :
    (#{i ∈ A | x < q i} : ℝ) ≤ M := by
  rw [← mul_le_mul_iff_left₀ x0, ← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum fun i hi => (mem_filter.1 hi).2.le).trans ?_
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => q0 i)).trans h

def eligible (n d h r : ℕ) (B : ℝ) : Finset (Point n h) :=
  {v ∈ plane n d h | height d v 0 ≤ 2 ∧ power d r v ≤ B * (2 : ℝ) ^ h * denom n d}

def markedIn (X : Finset (Point n (s + 1))) (d k r : ℕ) (τ ε : ℝ) (v : Point n h) :=
  largeOdd (cell X d v) d τ 0 ∪
    {u ∈ cell X d v | ε * (2 : ℝ) ^ (s + 1) * denom n d < charge d h k r τ u}

lemma markedIn_count (hk : h + k = s + 1) (hε : 0 < ε) (p0 : 0 < denom n d) (f0 : 0 ≤ f)
    (f1 : f ≤ Real.exp (-(5 * n)))
    (f2 : (2 : ℝ) ^ n * (2 ^ k) ^ r * f * B ≤ Real.exp (-(5 * n)) * ε)
    (X : Finset (Point n (s + 1))) (v : Point n h)
    (pow : power d r v ≤ B * (2 : ℝ) ^ h * denom n d)
    (tail : ∀ y : Fin n → T, (#(largeOdd (cell X d v) d τ y) : ℝ) ≤ f * ((2 : ℝ) ^ k) ^ n) :
    (#(markedIn X d k r τ ε v) : ℝ) ≤ 2 * (Real.exp (-(5 * n)) * ((2 : ℝ) ^ k) ^ n) := by
  unfold markedIn
  refine (Nat.cast_le.2 (card_union_le _ _)).trans ?_
  rw [Nat.cast_add, two_mul]
  apply add_le_add ((tail 0).trans (mul_le_mul_of_nonneg_right f1 (by positivity)))
  apply markov _ _ (charge_nonneg _ _ _ _ _) (by positivity)
  unfold charge
  rw [← mul_sum]
  have m := (fiber_integral r v X tail).trans (mul_le_mul_of_nonneg_left pow (by positivity))
  refine (mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ (2 : ℝ) ^ n * (2 ^ k) ^ r * 2 ^ k)).trans ?_
  calc _ = (2 ^ n * (2 ^ k) ^ r * f * B : ℝ) * (((2 : ℝ) ^ k) ^ n * 2 ^ (s + 1) * denom n d) := by
            rw [← hk, pow_add]; ring
    _ ≤ Real.exp (-(5 * n)) * ε * (((2 : ℝ) ^ k) ^ n * 2 ^ (s + 1) * denom n d) :=
        mul_le_mul_of_nonneg_right f2 (by positivity)
    _ = _ := by ring

/-- The marks enforce both the mass and integrated error bounds. -/
def StepOK (n d s h k r : ℕ) (B ε τ : ℝ) (M : Finset (Point n (s + 1))) : Prop :=
  ∀ w : Lift n, Balanced d w → reduce (s + 1) w ∉ M →
    height d (reduce h w) 0 ≤ 2 →
    power d r (reduce h w) ≤ B * 2 ^ h * denom n d →
    oddHeight d (reduce (s + 1) w) 0 ≤ τ ∧
      charge d h k r τ (reduce (s + 1) w) ≤ ε * 2 ^ (s + 1) * denom n d

theorem make_marks (hn : 2 ≤ n) (hk : h + k = s + 1) (hε : 0 < ε) (p0 : 0 < denom n d)
    (f0 : 0 ≤ f) (f1 : f ≤ Real.exp (-(5 * n)))
    (f2 : (2 : ℝ) ^ n * (2 ^ k) ^ r * f * B ≤ Real.exp (-(5 * n)) * ε)
    (hyp : FixedPhase n d s h k τ f) :
    ∃ M : Finset (Point n (s + 1)),
      (#M : ℝ) ≤ Real.exp (-(4 * n)) * ((2 : ℝ) ^ (s + 1)) ^ n ∧ StepOK n d s h k r B ε τ M := by
  obtain ⟨X, hx, tail⟩ := hyp
  let V := eligible n d h r B
  let A := V.biUnion (markedIn X d k r τ ε)
  refine ⟨X ∪ A, ?_, ?_⟩
  · have count : (#V : ℝ) ≤ ((2 : ℝ) ^ h) ^ n := by
      exact_mod_cast (show #V ≤ (2 ^ h) ^ n from
        (card_filter_le _ _).trans (plane_card (by omega : 0 < n) d h))
    have est : (#A : ℝ) ≤ 2 * (Real.exp (-(5 * n)) * ((2 : ℝ) ^ (s + 1)) ^ n) := by
      calc _ ≤ ∑ v ∈ V, (#(markedIn X d k r τ ε v) : ℝ) := by unfold A; exact_mod_cast card_biUnion_le
        _ ≤ ∑ _ ∈ V, 2 * (Real.exp (-(5 * n)) * ((2 : ℝ) ^ k) ^ n) := by
          refine sum_le_sum fun v hv => ?_
          obtain ⟨pv, mass, pow⟩ := mem_filter.1 hv
          exact markedIn_count hk hε p0 f0 f1 f2 X v pow (tail v pv mass)
        _ ≤ ((2 : ℝ) ^ h) ^ n * (2 * (Real.exp (-(5 * n)) * ((2 : ℝ) ^ k) ^ n)) := by
          rw [sum_const, nsmul_eq_mul]; gcongr
        _ = _ := by rw [← hk, pow_add, mul_pow]; ring
    have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have three : (3 : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp n]
    refine (Nat.cast_le.2 (card_union_le _ _)).trans ?_
    rw [Nat.cast_add]
    calc _ ≤ 3 * (Real.exp (-(5 * n)) * ((2 : ℝ) ^ (s + 1)) ^ n) := by linarith
      _ ≤ Real.exp n * (Real.exp (-(5 * n)) * ((2 : ℝ) ^ (s + 1)) ^ n) := by gcongr
      _ = _ := by rw [← mul_assoc, ← Real.exp_add, show (n : ℝ) + -(5 * n) = -(4 * n) by ring]
  · intro w bal ok mass pow
    have mem : reduce (s + 1) w ∈ cell X d (reduce h w) := mem_filter.2
      ⟨mem_sdiff.2 ⟨in_plane bal _, fun h => ok (mem_union_left _ h)⟩, cut_reduce (by omega) w⟩
    have good : reduce h w ∈ V := mem_filter.2 ⟨in_plane bal _, mass, pow⟩
    have no : reduce (s + 1) w ∉ markedIn X d k r τ ε (reduce h w) :=
      fun hm => ok (mem_union_right _ (mem_biUnion.2 ⟨_, good, hm⟩))
    exact ⟨le_of_not_gt fun h => no (mem_union_left _ (mem_filter.2 ⟨mem, h⟩)),
      le_of_not_gt fun h => no (mem_union_right _ (mem_filter.2 ⟨mem, h⟩))⟩

end MarginPoly
