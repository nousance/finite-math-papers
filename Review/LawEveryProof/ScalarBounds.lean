module

public import FiniteMath.Corank.ScalarNear
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

@[expose] public section

/-!
# Three bounds for the scalar estimate (Lemma 17.1)

`S b c ζ` is the sum of the numbers `c x` times the characters `ζ ↦ e(ζ b x / q)`. The file has Hölder's inequality in the
form that the section uses, the loss at every frequency `ζ ≠ 0`, the display (42), and the estimate for the case in which one
coefficient carries almost all of the mass. The last one is Paper 1's `Scalar.small_mass` with arbitrary perturbations of
mean zero, so the paper's cases with `s ≤ c / l` need no separate treatment.
-/

noncomputable section
namespace FiniteMath.LawEvery
open Finset
open scoped Classical ComplexConjugate

/-! ## Hölder's inequality -/

theorem holder_sum {T : Type*} (s : Finset T) (f g : T → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) (h : ℝ)
    (h0 : 0 < h) (h1 : h < 1) :
    ∑ i ∈ s, f i ^ (1 - h) * g i ^ h ≤ (∑ i ∈ s, f i) ^ (1 - h) * (∑ i ∈ s, g i) ^ h := by
  have h2 : 0 < 1 - h := by linarith
  have hc : ((1 - h)⁻¹).HolderConjugate h⁻¹ := Real.HolderConjugate.inv_inv h2 h0 (by ring)
  have h3 := Real.inner_le_Lp_mul_Lq_of_nonneg s hc (f := fun i => f i ^ (1 - h)) (g := fun i => g i ^ h)
    (fun i hi => Real.rpow_nonneg (hf i hi) _) fun i hi => Real.rpow_nonneg (hg i hi) _
  simp only [one_div, inv_inv] at h3
  refine h3.trans_eq ?_
  rw [sum_congr rfl fun i hi => Real.rpow_rpow_inv (hf i hi) h2.ne',
    sum_congr rfl fun i hi => Real.rpow_rpow_inv (hg i hi) h0.ne']

/-! ## One large term and a perturbation of mean zero -/

theorem exp_quadratic {x : ℝ} (hx : x ≤ 1 / 2) : Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
  have h : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [Real.exp_neg, ← one_div] at h
  have h' := (le_div_iff₀ (Real.exp_pos x)).mp h
  apply le_of_mul_le_mul_left _ (show 0 < 1 - x by linarith)
  have hq := mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * x by linarith)
  exact h'.trans (by nlinarith only [hq])

theorem small_term {s D : ℝ} {k : ℕ} {a B : ℂ} (hk : 1 ≤ (k : ℝ)) (hks : k * s ≤ 1 / 1024) (hs : 0 ≤ s)
    (ha : ‖a‖ ^ 2 ≤ 1 - s) (hB : ‖B‖ ≤ D) (hD : k * D ^ 2 ≤ s / 16) :
    Real.exp (k * s / 2) * ‖a + B‖ ^ (2 * k) ≤ Real.exp (k * s / 2) + 2 * k * (B * conj a).re := by
  have hka : (0 : ℝ) ≤ k := by positivity
  have hb : (k : ℝ) * ‖B‖ ^ 2 ≤ s / 16 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hB 2) hka).trans hD
  have ha' : ‖a‖ ≤ 1 := by nlinarith
  have hb' : ‖B‖ ^ 2 ≤ s / 2 := by nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg ‖B‖)]
  have hcross : |(B * conj a).re| ≤ ‖B‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg B) ha'
  have hx : (k : ℝ) * (B * conj a).re ^ 2 ≤ s / 16 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hka) hb
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcross 2
  have hsq : (2 * k * (B * conj a).re) ^ 2 ≤ k * s / 4 := by
    nlinarith only [mul_le_mul_of_nonneg_left hx hka]
  have hle : 2 * k * (B * conj a).re ≤ 1 / 2 := by
    nlinarith only [hsq, hks, sq_nonneg (2 * k * (B * conj a).re - 1 / 2)]
  have hn : ‖a + B‖ ^ 2 = ‖a‖ ^ 2 + ‖B‖ ^ 2 + 2 * (B * conj a).re := by
    simpa using Scalar.norm_square (z := 1) (by simp) a B
  rw [pow_mul]
  calc
    _ ≤ Real.exp (k * s / 2) * Real.exp (‖a + B‖ ^ 2 - 1) ^ k := by
      gcongr
      linarith [Real.add_one_le_exp (‖a + B‖ ^ 2 - 1)]
    _ ≤ Real.exp (2 * k * (B * conj a).re) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp, hn]
      linarith only [mul_le_mul_of_nonneg_left ha hka, mul_le_mul_of_nonneg_left hb' hka]
    _ ≤ _ := (exp_quadratic hle).trans (by linarith [Real.add_one_le_exp (k * s / 2)])

/-- If `a` has almost all of the mass and the perturbations have sum zero, the average is at most one. -/
theorem small_mass {Z : Type*} [Fintype Z] (B : Z → ℂ) (hsum : ∑ i, B i = 0) {s D : ℝ} {k : ℕ} {a : ℂ}
    (hk : 1 ≤ (k : ℝ)) (hks : k * s ≤ 1 / 1024) (hs : 0 ≤ s) (ha : ‖a‖ ^ 2 ≤ 1 - s) (hB : ∀ i, ‖B i‖ ≤ D)
    (hD : k * D ^ 2 ≤ s / 16) : ∑ i, ‖a + B i‖ ^ (2 * k) ≤ (Fintype.card Z : ℝ) := by
  apply le_of_mul_le_mul_left _ (Real.exp_pos (k * s / 2))
  rw [mul_sum]
  refine (sum_le_sum fun i _ => small_term hk hks hs ha (hB i) hD).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← Complex.re_sum, ← sum_mul, hsum]
  simp [mul_comm]

/-! ## The sum over the letters -/

variable {ι : Type} [Fintype ι] {q : ℕ} [NeZero q]

/-- The sum of `c x` times the character at `ζ b x`. -/
def S (b : ι → ZMod q) (c : ι → ℝ) (ζ : ZMod q) : ℂ := ∑ x, (c x : ℂ) * ZMod.stdAddChar (ζ * b x)

theorem norm_char (z : ZMod q) : ‖(ZMod.stdAddChar z : ℂ)‖ = 1 := AddChar.norm_apply _ _

/-- The real part of a nontrivial root of unity is below one by at least `δ`. -/
theorem exists_gap (q : ℕ) [NeZero q] : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ z : ZMod q, z ≠ 0 →
    (ZMod.stdAddChar z : ℂ).re ≤ 1 - δ := by
  have h : ∀ z : ZMod q, ∃ δ : ℝ, 0 < δ ∧ (z ≠ 0 → (ZMod.stdAddChar z : ℂ).re ≤ 1 - δ) := by
    intro z
    by_cases hz : z = 0
    · exact ⟨1, one_pos, fun h => absurd hz h⟩
    · have h1 : (ZMod.stdAddChar z : ℂ).re < 1 := by
        refine lt_of_le_of_ne ((Complex.re_le_norm _).trans_eq (norm_char z)) fun h2 => hz ?_
        have h3 : (ZMod.stdAddChar z : ℂ) = 1 := by
          have h4 := norm_char z
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply, h2] at h4
          have h5 : (ZMod.stdAddChar z : ℂ).im = 0 := by nlinarith
          exact Complex.ext h2 h5
        exact ZMod.injective_stdAddChar (h3.trans (AddChar.map_zero_eq_one _).symm)
      exact ⟨1 - (ZMod.stdAddChar z : ℂ).re, by linarith, fun _ => by linarith⟩
  choose δ h1 h2 using h
  refine ⟨min 1 (univ.inf' univ_nonempty δ), lt_min one_pos ((lt_inf'_iff _).2 fun z _ => h1 z), min_le_left _ _,
    fun z hz => (h2 z hz).trans ?_⟩
  linarith [(min_le_right 1 (univ.inf' univ_nonempty δ)).trans (inf'_le δ (mem_univ z))]

theorem norm_S_le (b : ι → ZMod q) (c : ι → ℝ) (hc : ∀ x, 0 ≤ c x) (ζ : ZMod q) : ‖S b c ζ‖ ≤ ∑ x, c x := by
  refine (norm_sum_le _ _).trans_eq (Fintype.sum_congr _ _ fun x => ?_)
  rw [norm_mul, norm_char, mul_one, Complex.norm_real, Real.norm_of_nonneg (hc x)]

/-- Turn the phases so that the letter `y` has none. -/
theorem norm_S_eq (b : ι → ZMod q) (c : ι → ℝ) (y : ι) (ζ : ZMod q) :
    ‖S b c ζ‖ = ‖(c y : ℂ) + ∑ x ∈ univ.erase y, (c x : ℂ) * ZMod.stdAddChar (ζ * (b x - b y))‖ := by
  have h : S b c ζ = ZMod.stdAddChar (ζ * b y) *
      ((c y : ℂ) + ∑ x ∈ univ.erase y, (c x : ℂ) * ZMod.stdAddChar (ζ * (b x - b y))) := by
    unfold S
    rw [← add_sum_erase _ _ (mem_univ y), mul_add, mul_sum, mul_comm]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [h, norm_mul, norm_char, one_mul]

theorem norm_rest_le (b : ι → ZMod q) (c : ι → ℝ) (hc : ∀ x, 0 ≤ c x) (y : ι) (ζ : ZMod q) :
    ‖∑ x ∈ univ.erase y, (c x : ℂ) * ZMod.stdAddChar (ζ * (b x - b y))‖ ≤ ∑ x ∈ univ.erase y, c x := by
  refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun x _ => ?_)
  rw [norm_mul, norm_char, mul_one, Complex.norm_real, Real.norm_of_nonneg (hc x)]

variable [Fact q.Prime]

/-- The third bound of the paper, before it is simplified. -/
theorem norm_S_sq_le (b : ι → ZMod q) (hb : Function.Injective b) (c : ι → ℝ) (hc : ∀ x, 0 ≤ c x) (y : ι) (δ : ℝ)
    (hδ : ∀ z : ZMod q, z ≠ 0 → (ZMod.stdAddChar z : ℂ).re ≤ 1 - δ) (ζ : ZMod q) (hζ : ζ ≠ 0) :
    ‖S b c ζ‖ ^ 2 ≤ (∑ x, c x) ^ 2 - 2 * δ * c y * ∑ x ∈ univ.erase y, c x := by
  set B : ℂ := ∑ x ∈ univ.erase y, (c x : ℂ) * ZMod.stdAddChar (ζ * (b x - b y))
  have h1 : ‖B‖ ≤ ∑ x ∈ univ.erase y, c x := norm_rest_le b c hc y ζ
  have h2 : B.re ≤ (1 - δ) * ∑ x ∈ univ.erase y, c x := by
    rw [Complex.re_sum, mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [Complex.re_ofReal_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hδ _ (mul_ne_zero hζ (sub_ne_zero.2 fun h => ne_of_mem_erase hx (hb h)))) (hc x)
  have h3 : ‖(c y : ℂ) + B‖ ^ 2 = c y ^ 2 + ‖B‖ ^ 2 + 2 * (c y * B.re) := by
    have h := Scalar.norm_square (z := 1) (by simp) (c y : ℂ) B
    rw [one_mul, Complex.conj_ofReal, mul_comm B, Complex.re_ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (hc y)] at h
    exact h
  rw [norm_S_eq b c y, h3, ← add_sum_erase _ _ (mem_univ y)]
  have h4 : ‖B‖ ^ 2 ≤ (∑ x ∈ univ.erase y, c x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [mul_le_mul_of_nonneg_left h2 (hc y)]

/-- The display (42). Here `y` is a letter with the largest coefficient. -/
theorem decay (b : ι → ZMod q) (hb : Function.Injective b) (c : ι → ℝ) (hc : ∀ x, 0 ≤ c x) (y : ι)
    (hy : ∀ x, c x ≤ c y) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ : ∀ z : ZMod q, z ≠ 0 → (ZMod.stdAddChar z : ℂ).re ≤ 1 - δ) (hA : 0 < ∑ x, c x) (hA' : ∑ x, c x ≤ 2) (s : ℝ)
    (hs0 : 0 ≤ s) (hs : s ≤ ∑ x ∈ univ.erase y, c x) (l : ℕ) :
    ∑ ζ, ‖S b c ζ‖ ^ (2 * l) ≤
      (∑ x, c x) ^ (2 * l) * (1 + (q - 1) * Real.exp (-(δ / Fintype.card ι * s * l))) := by
  set A := ∑ x, c x
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨y⟩
  have h1 : A / Fintype.card ι ≤ c y := by
    rw [div_le_iff₀ hN]
    refine (sum_le_sum fun x _ => hy x).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  have h2 (ζ : ZMod q) (hζ : ζ ≠ 0) : ‖S b c ζ‖ ^ (2 * l) ≤
      A ^ (2 * l) * Real.exp (-(δ / Fintype.card ι * s * l)) := by
    have h3 : ‖S b c ζ‖ ^ 2 ≤ A ^ 2 * Real.exp (-(δ / Fintype.card ι * s)) := by
      refine (norm_S_sq_le b hb c hc y δ hδ ζ hζ).trans ?_
      have h4 : A / Fintype.card ι * s ≤ c y * ∑ x ∈ univ.erase y, c x :=
        mul_le_mul h1 hs hs0 (hc y)
      have h5 : A ^ 2 * (1 - δ / Fintype.card ι * s) ≤ A ^ 2 * Real.exp (-(δ / Fintype.card ι * s)) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg A)
        linarith [Real.add_one_le_exp (-(δ / Fintype.card ι * s))]
      refine le_trans ?_ h5
      have h6 : A ^ 2 * (δ / Fintype.card ι * s) ≤ 2 * δ * (A / Fintype.card ι * s) := by
        have h7 : A ^ 2 * (δ / Fintype.card ι * s) = A * (δ * (A / Fintype.card ι * s)) := by ring
        have h8 : 0 ≤ δ * (A / Fintype.card ι * s) := by positivity
        rw [h7]
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h4 hδ0]
    rw [pow_mul, pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) h3 l).trans_eq ?_
    rw [mul_pow, ← Real.exp_natCast_mul]
    congr 2
    ring
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod q)), mul_add, mul_one]
  refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_S_le b c hc 0) _) ?_
  refine (sum_le_sum fun ζ hζ => h2 ζ (ne_of_mem_erase hζ)).trans_eq ?_
  rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul,
    Nat.cast_sub (Fact.out : q.Prime).one_lt.le, Nat.cast_one]
  ring

/-- The perturbation has sum zero over all frequencies. -/
theorem sum_rest (b : ι → ZMod q) (hb : Function.Injective b) (c : ι → ℝ) (y : ι) :
    ∑ ζ : ZMod q, ∑ x ∈ univ.erase y, (c x : ℂ) * ZMod.stdAddChar (ζ * (b x - b y)) = 0 := by
  rw [sum_comm]
  refine sum_eq_zero fun x hx => ?_
  rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),
    ite_eq_right (sub_ne_zero.2 fun h => ne_of_mem_erase hx (hb h)), Nat.cast_zero, mul_zero]

end FiniteMath.LawEvery
