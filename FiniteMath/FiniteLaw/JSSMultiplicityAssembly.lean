module

public import FiniteMath.FiniteLaw.JSSMultiplicityUnion
public import FiniteMath.FiniteLaw.JSSAbsorb
public import FiniteMath.FiniteLaw.JSSExact

@[expose] public section

/-!
# Conditional multiplicative assembly and exact-corank transfer

The off-mechanism complement estimate remains an explicit hypothesis.
These results absorb polynomial pair counts into a strict exponential
margin and use the already proved next-tail estimate for exact corank.
-/

namespace JSS.Multiplicity

open Filter Finset
open scoped Classical
noncomputable section

/-- The common pair-intersection base is strictly smaller than the main base. -/
theorem overlap_base_lt {M N : ℝ} (hM : 0 < M) (hM' : M < 1) (hN : N < M) :
    max N (M ^ 2) < M := by
  apply max_lt hN
  rw [pow_two]
  exact mul_lt_of_lt_one_right hM hM'

/-- A polynomial prefactor can be absorbed while preserving a strict gap
below the proposed main exponential base. -/
theorem absorb_error {f L : ℕ → ℝ} {β M C : ℝ} (hβ : 0 < β) (hβM : β < M)
    (hC : 0 ≤ C) (D : ℕ)
    (hbound : ∀ᶠ n : ℕ in atTop, |f n - L n| ≤ C * ((n : ℝ) + 1) ^ D * β ^ n) :
    ∃ T : ℝ, 0 < T ∧ T < M ∧ ∀ᶠ n : ℕ in atTop, |f n - L n| ≤ T ^ n := by
  obtain ⟨T, hβT, hTM⟩ := exists_between hβM
  have hx : 1 < T / β := (one_lt_div hβ).mpr hβT
  refine ⟨T, hβ.trans hβT, hTM, ?_⟩
  filter_upwards [hbound, JSS.eventually_poly_le_pow hx hC D] with n hn hp
  calc
    |f n - L n| ≤ C * ((n : ℝ) + 1) ^ D * β ^ n := hn
    _ ≤ (T / β) ^ n * β ^ n := mul_le_mul_of_nonneg_right hp (pow_nonneg hβ.le n)
    _ = T ^ n := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hβ.ne')]

/-- Bonferroni plus an independently supplied complement bound gives the
tail expansion. No rank or dense-kernel assertion is hidden in this theorem. -/
theorem tail_expansion_from_complement
    {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (w : ∀ n, Ω n → ℝ) (events : ∀ n, List (Ω n → Prop))
    (tail L : ℕ → ℝ) (hw : ∀ n x, 0 ≤ w n x)
    {β M C : ℝ} (hβ : 0 < β) (hβM : β < M) (hC : 0 ≤ C) (D : ℕ)
    (hfirst : ∀ᶠ n : ℕ in atTop, firstMoment (w n) (events n) = L n)
    (hcontain : ∀ᶠ n : ℕ in atTop, eventMass (w n) (eventUnion (events n)) ≤ tail n)
    (hpairs : ∀ᶠ n : ℕ in atTop,
      pairCharge (w n) (events n) ≤ C * ((n : ℝ) + 1) ^ D * β ^ n)
    (hcomplement : ∀ᶠ n : ℕ in atTop,
      tail n - eventMass (w n) (eventUnion (events n)) ≤
        C * ((n : ℝ) + 1) ^ D * β ^ n) :
    ∃ T : ℝ, 0 < T ∧ T < M ∧ ∀ᶠ n : ℕ in atTop, |tail n - L n| ≤ T ^ n := by
  apply absorb_error hβ hβM hC D
  filter_upwards [hfirst, hcontain, hpairs, hcomplement] with n hf hc hp hr
  obtain ⟨hl, hu⟩ := tail_from_dominant_union (hw n) (events n) (tail n)
    (C * ((n : ℝ) + 1) ^ D * β ^ n) hc hr
  rw [hf] at hl hu
  exact abs_le.mpr ⟨by linarith, hu⟩

variable {F : Type*} [Field F] [Algebra ℚ F]
variable {ι : Type} [Fintype ι] [Nontrivial ι]

/-- Any multiplicative expansion of the actual corank tail transfers to
the exact mass. Only the already proved exponential estimate at k+1 is used;
a second multiplicative theorem at k+1 is not required. -/
theorem exact_expansion_of_tail
    (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ)
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) (k : ℕ) (L : ℕ → ℝ)
    {B C : ℝ} (hB : 0 ≤ B) (hBM : B < Exact.base a w k) (hC : 0 ≤ C)
    (hbound : ∀ᶠ n : ℕ in atTop, |Exact.tail a w k n - L n| ≤ C * B ^ n) :
    ∃ T : ℝ, 0 < T ∧ T < Exact.base a w k ∧
      ∀ᶠ n : ℕ in atTop, |Exact.mass a w k n - L n| ≤ T ^ n := by
  obtain ⟨U, hU, hUM, hnext⟩ := Exact.smaller_tail a ha w hpos hsum k
  let β := max B U
  have hβ : 0 < β := hU.trans_le (le_max_right _ _)
  have hβM : β < Exact.base a w k := max_lt hBM hUM
  apply absorb_error hβ hβM (show 0 ≤ C + 1 by linarith) 0
  filter_upwards [hbound, hnext] with n hn hu
  have hsplit := Exact.split_tail a w k n
  have hnonneg := Exact.tail_nonneg a hpos (k + 1) n
  have hid : Exact.mass a w k n - L n =
      (Exact.tail a w k n - L n) - Exact.tail a w (k + 1) n := by linarith
  calc
    |Exact.mass a w k n - L n| =
        |(Exact.tail a w k n - L n) - Exact.tail a w (k + 1) n| := congrArg abs hid
    _ ≤ |Exact.tail a w k n - L n| + |Exact.tail a w (k + 1) n| := abs_sub _ _
    _ ≤ C * B ^ n + U ^ n := by rw [abs_of_nonneg hnonneg]; exact add_le_add hn hu
    _ ≤ C * β ^ n + β ^ n := add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB (le_max_left _ _) n) hC)
      (pow_le_pow_left₀ hU.le (le_max_right _ _) n)
    _ = (C + 1) * ((n : ℝ) + 1) ^ 0 * β ^ n := by ring

end
end JSS.Multiplicity
