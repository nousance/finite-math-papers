module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Binary Fourier coefficients and shifted dyadic grids

The ambient cyclic group can have any nonzero modulus.  Only the
order bound on the grid enters the uniform estimates.  Distances here
are Euclidean chord lengths on the unit circle in ℂ.
-/

noncomputable section
namespace Grid
open Filter Finset

variable {m : ℕ} [NeZero m]

/-- Modulus of the Fourier coefficient of a fair binary summand. -/
def b (z : ZMod m) : ℝ := ‖(1 + ZMod.stdAddChar z) / 2‖

/-- Upper bound for the fourth power of the coefficient before doubling. -/
def u (z : ZMod m) : ℝ := (3 + (ZMod.stdAddChar z).re) / 4

/-- Chord length from the phase of z to 1. -/
def chord (z : ZMod m) : ℝ := ‖ZMod.stdAddChar z - 1‖

private lemma unit (z : ZMod m) : ‖ZMod.stdAddChar z‖ = 1 := Circle.norm_coe _

lemma b_nonneg (z : ZMod m) : 0 ≤ b z := norm_nonneg _

lemma b_sq (z : ZMod m) : b z ^ 2 = (1 + (ZMod.stdAddChar z).re) / 2 := by
  unfold b
  rw [norm_div, div_pow, Complex.sq_norm, Complex.normSq_add,
    Complex.normSq_one, Complex.normSq_eq_norm_sq, unit, one_mul, Complex.conj_re]
  norm_num
  ring

lemma u_nonneg (z : ZMod m) : 0 ≤ u z := by
  unfold u
  linarith [b_sq z, sq_nonneg (b z)]

lemma u_le_one (z : ZMod m) : u z ≤ 1 := by
  unfold u
  linarith [(Complex.re_le_norm (ZMod.stdAddChar z)).trans_eq (unit z)]

lemma b_le_u (z : ZMod m) : b z ≤ u z := by
  unfold u
  nlinarith only [b_sq z, sq_nonneg (1 - b z)]

lemma b_le_one (z : ZMod m) : b z ≤ 1 := (b_le_u z).trans (u_le_one z)

@[simp] lemma b_zero : b (0 : ZMod m) = 1 := by
  unfold b
  rw [AddChar.map_zero_eq_one, one_add_one_eq_two, div_self (by norm_num), norm_one]

@[simp] lemma u_zero : u (0 : ZMod m) = 1 := by
  norm_num [u, AddChar.map_zero_eq_one]

lemma u_chord (z : ZMod m) : u z = 1 - chord z ^ 2 / 8 := by
  unfold u chord
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, Complex.normSq_eq_norm_sq,
    unit, map_one, mul_one]
  ring

lemma b_pow_four_le (z : ZMod m) : b z ^ 4 ≤ u ((2:ℕ) • z) := by
  have h : (ZMod.stdAddChar z).re * (ZMod.stdAddChar z).re +
      (ZMod.stdAddChar z).im * (ZMod.stdAddChar z).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, unit, one_pow]
  unfold u
  rw [show 4 = 2 * 2 by rfl, pow_mul, b_sq, two_nsmul, AddChar.map_add_eq_mul, Complex.mul_re]
  nlinarith only [h, sq_nonneg (1 - (ZMod.stdAddChar z).re)]

private lemma power_chord {z : ℂ} (hz : ‖z‖ = 1) (i : ℕ) :
    ‖z ^ i - 1‖ ≤ (i : ℝ) * ‖z - 1‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, show z^i*z - 1 = z^i*(z-1) + (z^i-1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, hz, one_pow, Nat.cast_succ]
    linarith

/-- An elementary separation bound for a nontrivial root of unity. -/
private lemma root_chord {z : ℂ} {N : ℕ} (hN : 0 < N) (hz : ‖z‖ = 1)
    (hne : z ≠ 1) (hpow : z ^ N = 1) :
    1 / (N : ℝ) ≤ ‖z - 1‖ := by
  have hsum : ∑ i ∈ range N, z^i = 0 := by
    have h := geom_sum_mul z N
    rw [hpow, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_iff₀ hN', mul_comm ‖z-1‖]
  apply le_of_mul_le_mul_left _ hN'
  rw [mul_one]
  calc
    (N : ℝ) = ‖∑ i ∈ range N, (z^i - 1)‖ := by
      simp [Finset.sum_sub_distrib, hsum]
    _ ≤ ∑ i ∈ range N, ‖z^i - 1‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range N, (N:ℝ) * ‖z-1‖ := by
      apply sum_le_sum
      intro i hi
      refine (power_chord hz i).trans ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hi).le) (norm_nonneg _)
    _ = _ := by simp

/-- The same contraction parameter works for every ambient modulus. -/
def q (L : ℕ) : ℝ := 1 - (1 / (2:ℝ)^L / 2)^2 / 8

lemma q_pos (L : ℕ) : 0 < q L := by
  have h : 1 / (2:ℝ)^L ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have h' := pow_le_pow_left₀ (by positivity) h 2
  unfold q
  linarith

lemma q_nonneg (L : ℕ) : 0 ≤ q L := (q_pos L).le

lemma q_lt_one (L : ℕ) : q L < 1 := by
  unfold q
  exact sub_lt_self _ (by positivity)

lemma u_le_q {L : ℕ} {x : ZMod m} (hx : 1 / (2:ℝ)^L / 2 ≤ chord x) :
    u x ≤ q L := by
  rw [u_chord, q]
  gcongr

lemma chord_lower {L : ℕ} {x : ZMod m} (hx : x ≠ 0) (hL : (2^L : ℕ) • x = 0) :
    1 / (2:ℝ)^L ≤ chord x := by
  have hne : ZMod.stdAddChar x ≠ 1 := by
    rw [← (ZMod.stdAddChar (N := m)).map_zero_eq_one]
    exact ZMod.injective_stdAddChar.ne hx
  have hpow : ZMod.stdAddChar x ^ (2^L:ℕ) = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, hL, AddChar.map_zero_eq_one]
  simpa [chord] using root_chord (by positivity) (unit x) hne hpow

/-- A nonzero coordinate killed by 2^L loses a fixed factor. -/
lemma b_le_q {L : ℕ} {x : ZMod m} (hx : x ≠ 0) (hL : (2^L : ℕ) • x = 0) :
    b x ≤ q L := by
  refine (b_le_u x).trans (u_le_q ?_)
  exact (half_le_self (by positivity)).trans (chord_lower hx hL)

private lemma chord_sub (x y : ZMod m) : chord (x-y) ≤ chord x + chord y := by
  unfold chord
  calc
    _ = ‖(ZMod.stdAddChar (x-y) - 1) * ZMod.stdAddChar y‖ := by rw [norm_mul, unit, mul_one]
    _ = ‖(ZMod.stdAddChar x - 1) - (ZMod.stdAddChar y - 1)‖ := by
      rw [sub_mul, ← AddChar.map_add_eq_mul, sub_add_cancel, one_mul, sub_sub_sub_cancel_right]
    _ ≤ _ := norm_sub_le _ _

private lemma grid_separated {L : ℕ} (ι : ZMod (2^L) →+ ZMod m)
    (hinj : Function.Injective ι) (y : ZMod m) {x x' : ZMod (2^L)} (hne : x ≠ x') :
    1 / (2:ℝ)^L ≤ chord (y + ι x) + chord (y + ι x') := by
  have h : (2^L:ℕ) • (ι x - ι x') = 0 := by
    rw [← map_sub, ← map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, map_zero]
  have hsub := chord_sub (y + ι x) (y + ι x')
  rw [add_sub_add_left_eq_sub] at hsub
  exact (chord_lower (sub_ne_zero.mpr (hinj.ne hne)) h).trans hsub

/-- A shifted injective dyadic grid has at most one exceptional point.
The remaining summands decay at a rate depending only on L. -/
theorem sum_le {L : ℕ} (ι : ZMod (2^L) →+ ZMod m)
    (hinj : Function.Injective ι) (y : ZMod m) (T : ℕ) :
    ∑ x, u (y + ι x)^T ≤ 1 + (2:ℝ)^L * q L ^ T := by
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun x => chord (y + ι x)) Finset.univ_nonempty
  have hrest : ∑ x ∈ univ.erase j, u (y + ι x)^T ≤ (2:ℝ)^L * q L ^ T := by
    calc
      _ ≤ ∑ _x ∈ univ.erase j, q L ^ T := by
        apply sum_le_sum
        intro x hx
        apply pow_le_pow_left₀ (u_nonneg _) (u_le_q _)
        linarith only [grid_separated ι hinj y (mem_erase.mp hx).1, hmin x (mem_univ _)]
      _ ≤ ∑ _x : ZMod (2^L), q L ^ T :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => pow_nonneg (q_nonneg L) T)
      _ = _ := by simp [ZMod.card]
  rw [← sum_erase_add _ _ hj, add_comm]
  exact add_le_add (pow_le_one₀ (u_nonneg _) (u_le_one _)) hrest

lemma eventually_q_pow (L : ℕ) :
    ∀ᶠ T : ℕ in atTop, (2:ℝ)^L * q L ^ T ≤ 1/2 ∧ q L ^ T ≤ 1/2 := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (q_nonneg L) (q_lt_one L)
  exact ((h.const_mul ((2:ℝ)^L)).eventually_le_const (by norm_num)).and
    (h.eventually_le_const (by norm_num))

/-- The 3/2 bound for shifted grids holds for every sufficiently large order. -/
theorem eventually_sum_le_three_halves (L : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ {m : ℕ} [NeZero m] (ι : ZMod (2^L) →+ ZMod m),
      Function.Injective ι → ∀ y : ZMod m, ∑ x, u (y + ι x)^T ≤ 3/2 := by
  filter_upwards [eventually_q_pow L] with T hT
  intro m hm ι hinj y
  exact (sum_le ι hinj y T).trans (by linarith only [hT.1])

/-- A single moment order suffices uniformly over the modulus, shift and embedding. -/
theorem eventually_sum_le (L : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ {m : ℕ} [NeZero m] (ι : ZMod (2^L) →+ ZMod m),
      Function.Injective ι → ∀ y : ZMod m, ∑ x, u (y + ι x)^T ≤ 2 := by
  filter_upwards [eventually_sum_le_three_halves L] with T hT
  intro m hm ι hinj y
  exact (hT ι hinj y).trans (by norm_num)

theorem eventually_b_pow_le (L : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ {m : ℕ} [NeZero m] {x : ZMod m},
      x ≠ 0 → (2^L:ℕ) • x = 0 → b x ^ T ≤ 1/2 := by
  filter_upwards [eventually_q_pow L] with T hT
  intro m hm x hx hL
  exact (pow_le_pow_left₀ (b_nonneg x) (b_le_q hx hL) T).trans hT.2

/-- One positive integer simultaneously handles the low-order coefficients
and the averages over all translated grids. -/
theorem exists_T (L : ℕ) :
    ∃ T : ℕ, 0 < T ∧
      (∀ {m : ℕ} [NeZero m] (ι : ZMod (2^L) →+ ZMod m),
        Function.Injective ι → ∀ y : ZMod m, ∑ x, u (y + ι x)^T ≤ 2) ∧
      (∀ {m : ℕ} [NeZero m] {x : ZMod m},
        x ≠ 0 → (2^L:ℕ) • x = 0 → b x ^ T ≤ 1/2) :=
  ((eventually_gt_atTop 0).and ((eventually_sum_le L).and (eventually_b_pow_le L))).exists

end Grid
