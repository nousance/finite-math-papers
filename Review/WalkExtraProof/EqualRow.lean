module

public import FiniteMath.ExactWalk.Equality
public import Review.WalkExtraProof.Inversion

@[expose] public section

/-!
# Rows with nonzero entries of one size

After division by the common size such a row has entries 0, 1 and −1. The two
probabilities are then averages of the two factors.
-/

noncomputable section
namespace FiniteMath.WalkExtra

open Real Finset
open scoped Classical
open LazyWalk (Bit Step sign jump weight signMass lazyMass)

variable {I : Type} [Fintype I] {p : ℝ}

def pairMass (p : ℝ) : ℝ := 1 - 4*p + 6*p^2

def EqualSteps (A : Matrix Unit I ℚ) : Prop :=
  ∀ i j, A () i ≠ 0 → A () j ≠ 0 → |A () i| = |A () j|

def length (A : Matrix Unit I ℚ) : ℕ := (univ.filter fun i => A () i ≠ 0).card

theorem pairMass_pos (p : ℝ) : 0 < pairMass p := by
  unfold pairMass; nlinarith [sq_nonneg (3*p-1)]

/-- The normalized row. -/
theorem normalize {A : Matrix Unit I ℚ} (h : EqualSteps A) :
    ∃ (c : ℚ) (a : I → ℤ), c ≠ 0 ∧ Units a ∧ (∀ i, A () i = c * a i) ∧ support a = length A := by
  by_cases hz : ∀ i, A () i = 0
  · refine ⟨1, fun _ => 0, one_ne_zero, fun _ => .inl rfl, by simpa using hz, ?_⟩
    simp [support, length, hz]
  · push Not at hz
    obtain ⟨k, hk⟩ := hz
    have hc : |A () k| ≠ 0 := abs_ne_zero.mpr hk
    let a : I → ℤ := fun i => if A () i = 0 then 0 else if 0 < A () i then 1 else -1
    have ha : Units a := fun i => by
      simp only [a]; split
      · exact .inl rfl
      · split
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
    have he : ∀ i, A () i = |A () k| * a i := fun i => by
      simp only [a]; split
      · next h0 => simp [h0]
      · next h0 =>
        rw [← h i k h0 hk]
        split
        · next hp => simp [abs_of_pos hp]
        · next hp => simp [abs_of_nonpos (not_lt.mp hp)]
    refine ⟨|A () k|, a, hc, ha, he, ?_⟩
    unfold support length
    congr 1
    refine filter_congr fun i _ => ?_
    rw [he i]
    simp [hc]

private theorem row_event {A : Matrix Unit I ℚ} {c : ℚ} {a : I → ℤ} (hc : c ≠ 0)
    (he : ∀ i, A () i = c * a i) (z : I → ℤ) (s : ℤ) :
    A.mulVec (fun i => (z i : ℚ)) = (fun _ => c * s) ↔ ∑ i, a i * z i = s := by
  rw [funext_iff]
  simp only [Matrix.mulVec, dotProduct, he, forall_const, mul_assoc, ← mul_sum]
  rw [mul_right_inj' hc]
  exact_mod_cast Iff.rfl

private theorem fair_weight :
    (∏ _i : I, (1/2:ℝ)) = 1 / 2 ^ Fintype.card I := by
  rw [prod_const, card_univ, one_div_pow]

theorem signMass_event {A : Matrix Unit I ℚ} {c : ℚ} {a : I → ℤ} (hc : c ≠ 0)
    (he : ∀ i, A () i = c * a i) (s : ℤ) :
    signMass A (fun _ => c * s) = eventMass (fun _ : Bit => (1/2:ℝ)) sign a s := by
  rw [signMass, eventMass, sum_div]
  refine sum_congr rfl fun x _ => ?_
  simp only [row_event hc he (fun i => sign (x i)) s, fair_weight]
  split <;> simp

theorem lazyMass_event (p : ℝ) {A : Matrix Unit I ℚ} {c : ℚ} {a : I → ℤ} (hc : c ≠ 0)
    (he : ∀ i, A () i = c * a i) :
    lazyMass p A = eventMass (weight p) jump a 0 := by
  rw [lazyMass, eventMass]
  refine sum_congr rfl fun x _ => ?_
  have h := row_event hc he (fun i => jump (x i)) 0
  rw [show (fun _ : Unit => c * ((0:ℤ):ℚ)) = 0 by ext; simp] at h
  simp only [h]

/-- Fourier bound at every target. -/
theorem signMass_le {A : Matrix Unit I ℚ} (h : EqualSteps A) (b : Unit → ℚ) :
    π/2 * signMass A b ≤ fairInt (length A) := by
  obtain ⟨c, a, hc, ha, he, hs⟩ := normalize h
  by_cases hb : ∃ s : ℤ, b () = c * s
  · obtain ⟨s, hb⟩ := hb
    have : b = fun _ => c * s := by ext; exact hb
    rw [this, signMass_event hc he, ← hs]
    exact fair_event_le ha s
  · have hzero : signMass A b = 0 := by
      rw [signMass, sum_eq_zero, zero_div]
      intro x _
      split
      · next hx =>
        refine absurd ⟨∑ i, a i * sign (x i), ?_⟩ hb
        rw [← hx]
        simp only [Matrix.mulVec, dotProduct, he, mul_assoc, ← mul_sum]
        push_cast; rfl
      · rfl
    rw [hzero, mul_zero]
    unfold fairInt
    refine intervalIntegral.integral_nonneg (by positivity) fun x hx => pow_nonneg ?_ _
    exact cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos], hx.2⟩

theorem signMass_even {A : Matrix Unit I ℚ} (h : EqualSteps A) (even : Even (length A)) :
    π/2 * signMass A 0 = fairInt (length A) := by
  obtain ⟨c, a, hc, ha, he, hs⟩ := normalize h
  have : (0 : Unit → ℚ) = fun _ => c * ((0:ℤ):ℚ) := by ext; simp
  rw [this, signMass_event hc he, ← hs]
  exact fair_event_even ha (hs ▸ even)

theorem lazyMass_eq (p : ℝ) {A : Matrix Unit I ℚ} (h : EqualSteps A) :
    π/2 * lazyMass p A = lazyInt p (length A) := by
  obtain ⟨c, a, hc, ha, he, hs⟩ := normalize h
  rw [lazyMass_event p hc he, ← hs]
  exact lazy_event p ha

theorem lazyMass_pos (hp : 0 < p) (hle : p ≤ 1/4) {A : Matrix Unit I ℚ} (h : EqualSteps A) :
    0 < lazyMass p A := by
  have h1 := lazyMass_eq p h
  have h2 := lazyInt_pos hp hle (length A)
  rw [← h1] at h2
  exact (mul_pos_iff_of_pos_left (by positivity)).mp h2

theorem rank_row {A : Matrix Unit I ℚ} (h : 0 < length A) : A.rank = 1 := by
  obtain ⟨i, hi⟩ := card_pos.mp h
  have hi := (mem_filter.mp hi).2
  refine le_antisymm ((Matrix.rank_le_card_height A).trans (by simp)) ?_
  have hs := Matrix.rank_submatrix_le A id (fun _ : Unit => i)
  rw [Matrix.rank_of_det_ne_zero (by simpa [Matrix.det_unique] using hi)] at hs
  simpa using hs

theorem rank_zero_row {A : Matrix Unit I ℚ} (h : length A = 0) : A = 0 := by
  ext i j
  by_contra hne
  have := card_eq_zero.mp h
  exact absurd (this ▸ mem_filter.mpr ⟨mem_univ j, hne⟩ : j ∈ (∅ : Finset I)) (by simp)

/-- A row with a nonzero step hits each target with probability at most one half. -/
theorem signMass_half {A : Matrix Unit I ℚ} (h : EqualSteps A) (hn : 0 < length A)
    (b : Unit → ℚ) : signMass A b ≤ 1/2 := by
  have h1 := LazyWalk.Exact.comparison (p := 0) le_rfl (by norm_num) A b
  have h2 := lazyMass_eq 0 h
  have h3 : lazyInt 0 (length A) = π/2 := by simp [lazyInt, lazy]
  rw [h3] at h2
  have h4 : lazyMass 0 A = 1 := by
    have : π/2 ≠ 0 := by positivity
    exact mul_left_cancel₀ this (by linarith)
  rw [rank_row hn, h4] at h1
  norm_num at h1
  linarith

/-- The bound for all lengths, strict except at length two. -/
theorem equal_bound (hp : 0 < p) (hle : p ≤ 1/4) {A : Matrix Unit I ℚ} (h : EqualSteps A)
    (hn : 0 < length A) (b : Unit → ℚ) :
    signMass A b ≤ max (1 / (2 * pairMass p)) (√(8*p)) * lazyMass p A ∧
    (length A ≠ 2 →
      signMass A b < max (1 / (2 * pairMass p)) (√(8*p)) * lazyMass p A) := by
  have hf := signMass_le h b
  have hz := lazyMass_eq p h
  have hzpos := lazyMass_pos hp hle h
  have hα := pairMass_pos p
  have hpi : 0 < π/2 := by positivity
  set R := max (1 / (2 * pairMass p)) (√(8*p)) with hR
  have hR1 : 1 / (2 * pairMass p) ≤ R := le_max_left _ _
  rcases (by omega : length A = 1 ∨ length A = 2 ∨ 2 < length A) with h1 | h2 | h3
  · have hlt : signMass A b < R * lazyMass p A := by
      have hhalf := signMass_half h hn b
      have hq : lazyMass p A = 1 - 2*p := by
        have h4 : lazyInt p 1 = π/2*(1 - 2*p) := by
          have hs : ∫ ψ in (0:ℝ)..π/2, sin ψ^2 = π/4 := by
            rw [integral_sin_sq]; simp; ring
          simp only [lazyInt, lazy, pow_one]
          rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, hs]
          · simp; ring
          all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
        rw [h1, h4] at hz
        exact mul_left_cancel₀ hpi.ne' hz
      refine hhalf.trans_lt (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hR1 hzpos.le))
      rw [hq, one_div_mul_eq_div, lt_div_iff₀ (by positivity)]
      unfold pairMass
      nlinarith
    exact ⟨hlt.le, fun _ => hlt⟩
  · refine ⟨?_, fun h => absurd h2 h⟩
    rw [h2, (second_moments p).1] at hf
    rw [h2, (second_moments p).2] at hz
    have h5 : lazyMass p A = pairMass p := mul_left_cancel₀ hpi.ne' hz
    have h6 : signMass A b ≤ 1/2 := le_of_mul_le_mul_left hf hpi
    refine h6.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hR1 hzpos.le))
    rw [h5]
    exact le_of_eq (by field_simp)
  · have hlt : signMass A b < R * lazyMass p A := by
      refine lt_of_mul_lt_mul_left (hf.trans_lt ?_) hpi.le
      rw [mul_left_comm, hz]
      exact fair_lt hp hle h3
    exact ⟨hlt.le, fun _ => hlt⟩

/-- The row of n ones. -/
def ones (n : ℕ) : Matrix Unit (Fin n) ℚ := Matrix.of fun _ _ => 1

theorem ones_equal (n : ℕ) : EqualSteps (ones n) := fun _ _ _ _ => rfl

theorem ones_length (n : ℕ) : length (ones n) = n := by simp [length, ones]

theorem ones_even (m : ℕ) : signMass (ones (2*m)) 0 = 2/π * fairInt (2*m) := by
  have h := signMass_even (ones_equal (2*m)) (by rw [ones_length]; exact even_two_mul m)
  rw [ones_length] at h
  rw [← h]; field_simp

theorem ones_lazy (p : ℝ) (n : ℕ) : lazyMass p (ones n) = 2/π * lazyInt p n := by
  have h := lazyMass_eq p (ones_equal n)
  rw [ones_length] at h
  rw [← h]; field_simp

theorem ones_two (p : ℝ) :
    signMass (ones 2) 0 = 1/2 ∧ lazyMass p (ones 2) = pairMass p := by
  have h := second_moments p
  have h1 := ones_even 1
  rw [mul_one] at h1
  constructor
  · rw [h1, h.1]; field_simp
  · rw [ones_lazy, h.2]; unfold pairMass; field_simp

theorem ones_limit (hp : 0 < p) (hle : p ≤ 1/4) :
    Filter.Tendsto (fun m : ℕ => signMass (ones (2*m)) 0 / lazyMass p (ones (2*m)))
      Filter.atTop (nhds √(8*p)) := by
  have h := (ratio_limit hp hle).comp
    (Filter.tendsto_id.const_mul_atTop' (r := 2) two_pos)
  refine h.congr fun m => ?_
  simp only [Function.comp_apply, id]
  rw [ones_even, ones_lazy, mul_div_mul_left _ _ (by positivity)]

end FiniteMath.WalkExtra
