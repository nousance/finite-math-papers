module

public import Mathlib.Tactic
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! # The standard character of a finite cyclic group and its distance from one

For t modulo q the function `sn t` is the square of the sine of pi t/q. Its square root is
subadditive and it is at least four times the squared distance of t/q from the integers. -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset
open ZMod (stdAddChar)

variable {q : ℕ} [NeZero q]

def sn (t : ZMod q) : ℝ := (1 - (stdAddChar t : ℂ).re) / 2

theorem char_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod q) :
    (stdAddChar (∑ i ∈ s, f i) : ℂ) = ∏ i ∈ s, stdAddChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem norm_char (t : ZMod q) : ‖(stdAddChar t : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem char_re_le (t : ZMod q) : (stdAddChar t : ℂ).re ≤ 1 :=
  (Complex.re_le_norm _).trans_eq (norm_char t)

theorem sn_nonneg (t : ZMod q) : 0 ≤ sn t := by
  unfold sn
  linarith [char_re_le t]

theorem sn_le_one (t : ZMod q) : sn t ≤ 1 := by
  have := (abs_le.mp ((Complex.abs_re_le_norm (stdAddChar t : ℂ)).trans_eq (norm_char t))).1
  unfold sn
  linarith

@[simp] theorem sn_zero : sn (0 : ZMod q) = 0 := by simp [sn]

theorem char_neg_re (t : ZMod q) : (stdAddChar (-t) : ℂ).re = (stdAddChar t : ℂ).re := by
  have h : (stdAddChar (-t) : ℂ) = starRingEnd ℂ (stdAddChar t) := by
    rw [AddChar.map_neg_eq_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, norm_char]
    simp
  rw [h, Complex.conj_re]

@[simp] theorem sn_neg (t : ZMod q) : sn (-t) = sn t := by
  simp only [sn, char_neg_re]

theorem norm_one_sub_sq (z : ℂ) (hz : ‖z‖ = 1) : ‖1 - z‖ ^ 2 = 2 * (1 - z.re) := by
  have h : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    nlinarith
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  nlinarith

theorem sn_eq_norm (t : ZMod q) : sn t = (‖1 - (stdAddChar t : ℂ)‖ / 2) ^ 2 := by
  rw [div_pow, norm_one_sub_sq _ (norm_char t)]
  unfold sn
  ring

theorem sqrt_sn (t : ZMod q) : Real.sqrt (sn t) = ‖1 - (stdAddChar t : ℂ)‖ / 2 := by
  rw [sn_eq_norm, Real.sqrt_sq (by positivity)]

theorem sqrt_sn_add_le (a b : ZMod q) :
    Real.sqrt (sn (a + b)) ≤ Real.sqrt (sn a) + Real.sqrt (sn b) := by
  simp only [sqrt_sn]
  have h : 1 - (stdAddChar (a + b) : ℂ) =
      (1 - stdAddChar a) + stdAddChar a * (1 - stdAddChar b) := by
    rw [AddChar.map_add_eq_mul]
    ring
  have := norm_add_le (1 - (stdAddChar a : ℂ)) (stdAddChar a * (1 - stdAddChar b))
  rw [← h, norm_mul, norm_char, one_mul] at this
  linarith

/-- Subadditivity of the square root of a sum over coordinates. -/
theorem sqrt_sum_sn_add_le {ι : Type*} (s : Finset ι) (f g : ι → ZMod q) :
    Real.sqrt (∑ i ∈ s, sn (f i + g i)) ≤
      Real.sqrt (∑ i ∈ s, sn (f i)) + Real.sqrt (∑ i ∈ s, sn (g i)) := by
  have hs (h : ι → ZMod q) : ∑ i ∈ s, sn (h i) = ∑ i ∈ s, Real.sqrt (sn (h i)) ^ 2 :=
    sum_congr rfl fun i _ => (Real.sq_sqrt (sn_nonneg _)).symm
  have h₁ : ∑ i ∈ s, sn (f i + g i) ≤
      ∑ i ∈ s, (Real.sqrt (sn (f i)) + Real.sqrt (sn (g i))) ^ 2 := by
    rw [hs fun i => f i + g i]
    exact sum_le_sum fun i _ => pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_sn_add_le _ _) 2
  apply (Real.sqrt_le_sqrt h₁).trans
  rw [hs f, hs g]
  -- Minkowski from Cauchy–Schwarz
  set a := fun i => Real.sqrt (sn (f i))
  set b := fun i => Real.sqrt (sn (g i))
  have ha : 0 ≤ ∑ i ∈ s, a i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ ∑ i ∈ s, b i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hcs : ∑ i ∈ s, a i * b i ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
    rw [← Real.sqrt_mul ha]
    exact Real.le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq s a b)
  have : ∑ i ∈ s, (a i + b i) ^ 2 =
      ∑ i ∈ s, a i ^ 2 + 2 * ∑ i ∈ s, a i * b i + ∑ i ∈ s, b i ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [this]
  linarith

/-- The Jordan bound. -/
theorem sn_ge (t : ZMod q) : 4 * ((t.valMinAbs : ℝ) / q) ^ 2 ≤ sn t := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  set k : ℤ := t.valMinAbs with hk
  have hc : (stdAddChar t : ℂ).re = Real.cos (2 * Real.pi * k / q) := by
    rw [← ZMod.coe_valMinAbs t, ← hk, ZMod.stdAddChar_coe,
      show (2 * Real.pi * Complex.I * k / q : ℂ) =
        ((2 * Real.pi * k / q : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  have hs : sn t = Real.sin (Real.pi * |(k : ℝ)| / q) ^ 2 := by
    unfold sn
    rw [hc, show 2 * Real.pi * k / q = 2 * (Real.pi * k / q) by ring, Real.cos_two_mul,
      Real.sin_sq]
    have : Real.cos (Real.pi * |(k : ℝ)| / q) = Real.cos (Real.pi * k / q) := by
      rcases abs_cases (k : ℝ) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
      · rw [h, show Real.pi * -(k : ℝ) / q = -(Real.pi * k / q) by ring, Real.cos_neg]
    rw [this]
    ring
  have hb : |(k : ℝ)| / q ≤ 1 / 2 := by
    have h := ZMod.valMinAbs_mem_Ioc t
    rw [← hk] at h
    have h₁ : -(q : ℝ) < k * 2 := by exact_mod_cast h.1
    have h₂ : (k : ℝ) * 2 ≤ q := by exact_mod_cast h.2
    rw [div_le_iff₀ hq]
    rcases abs_cases (k : ℝ) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have hj := Real.mul_le_sin (x := Real.pi * |(k : ℝ)| / q)
    (by positivity) (by rw [mul_div_assoc]; nlinarith [Real.pi_pos])
  have he : 2 / Real.pi * (Real.pi * |(k : ℝ)| / q) = 2 * (|(k : ℝ)| / q) := by
    field_simp
  rw [he] at hj
  rw [hs]
  calc 4 * ((k : ℝ) / q) ^ 2 = (2 * (|(k : ℝ)| / q)) ^ 2 := by
        rw [mul_pow, div_pow, div_pow, sq_abs]; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hj 2

/-- An elementary Gaussian sum. -/
theorem gauss_sum_le {T : ℝ} (hT : 0 < T) (K : ℕ) :
    ∑ k ∈ range K, Real.exp (-(((k : ℝ) + 1) / T) ^ 2) ≤ 2 * T := by
  have h (k : ℕ) : Real.exp (-(((k : ℝ) + 1) / T) ^ 2) ≤
      2 * T ^ 2 * (1 / (T + k) - 1 / (T + (k + 1 : ℕ))) := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h₁ : Real.exp (-(((k : ℝ) + 1) / T) ^ 2) ≤ 1 / (1 + (((k : ℝ) + 1) / T) ^ 2) := by
      rw [Real.exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      linarith [Real.add_one_le_exp ((((k : ℝ) + 1) / T) ^ 2)]
    refine h₁.trans ?_
    push_cast
    rw [div_sub_div _ _ (by positivity) (by positivity), mul_div_assoc', div_le_div_iff₀
      (by positivity) (by positivity)]
    have e : (1 + (((k : ℝ) + 1) / T) ^ 2) * T ^ 2 = T ^ 2 + (k + 1) ^ 2 := by
      field_simp
    have : 2 * T ^ 2 * (1 * (T + (k + 1)) - (T + k) * 1) * (1 + (((k : ℝ) + 1) / T) ^ 2) =
        2 * (T ^ 2 + (k + 1) ^ 2) := by
      rw [← e]; ring
    rw [this]
    nlinarith [sq_nonneg (T - (k + 1))]
  refine (sum_le_sum fun k _ => h k).trans ?_
  rw [← mul_sum, sum_range_sub' (fun k : ℕ => 1 / (T + (k : ℝ)))]
  simp only [Nat.cast_zero, add_zero]
  have : 0 ≤ 1 / (T + (K : ℝ)) := by positivity
  calc 2 * T ^ 2 * (1 / T - 1 / (T + K)) ≤ 2 * T ^ 2 * (1 / T) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * T := by field_simp

/-- The sum of the Gaussian weights over all residues. -/
theorem theta_le {c : ℝ} (hc : 0 < c) :
    ∑ x : ZMod q, Real.exp (-(c * sn x)) ≤ 1 + 2 * q / Real.sqrt c := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  let T : ℝ := q / (2 * Real.sqrt c)
  have hT : 0 < T := by positivity
  let f (k : ℤ) : ℝ := Real.exp (-((k : ℝ) / T) ^ 2)
  have h₁ (x : ZMod q) : Real.exp (-(c * sn x)) ≤ f x.valMinAbs := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    calc ((x.valMinAbs : ℝ) / T) ^ 2 = c * (4 * ((x.valMinAbs : ℝ) / q) ^ 2) := by
          simp only [T, div_pow, mul_pow, Real.sq_sqrt hc.le]
          field_simp
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sn_ge x) hc.le
  have h₂ : ∑ x : ZMod q, f x.valMinAbs ≤ ∑ k ∈ Icc (-(q : ℤ)) q, f k := by
    rw [← sum_image (s := (univ : Finset (ZMod q))) (g := ZMod.valMinAbs) (f := f)
      (fun a _ b _ h => ZMod.injective_valMinAbs h)]
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      obtain ⟨x, _, rfl⟩ := mem_image.mp hk
      have h := ZMod.valMinAbs_mem_Ioc x
      have hq' : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
      rw [mem_Icc]
      constructor <;> [have := h.1; have := h.2] <;> omega
    · exact fun _ _ _ => (Real.exp_pos _).le
  have h₃ : ∑ k ∈ Icc (-(q : ℤ)) q, f k = 1 + 2 * ∑ k ∈ range q, f ((k : ℤ) + 1) := by
    have hev (k : ℤ) : f (-k) = f k := by simp only [f]; push_cast; ring_nf
    have hsplit : Icc (-(q : ℤ)) q =
        ((range q).image fun k : ℕ => -((k : ℤ) + 1)) ∪
          ({0} ∪ (range q).image fun k : ℕ => (k : ℤ) + 1) := by
      ext k
      simp only [mem_Icc, mem_union, mem_image, mem_range, mem_singleton]
      constructor
      · rintro ⟨h, h'⟩
        rcases lt_trichotomy k 0 with hk | hk | hk
        · exact Or.inl ⟨(-k - 1).toNat, by omega, by omega⟩
        · exact Or.inr (Or.inl hk)
        · exact Or.inr (Or.inr ⟨(k - 1).toNat, by omega, by omega⟩)
      · rintro (⟨a, ha, rfl⟩ | rfl | ⟨a, ha, rfl⟩) <;> constructor <;> omega
    rw [hsplit, sum_union, sum_union, sum_image, sum_image, sum_singleton]
    · simp only [hev]
      have : f 0 = 1 := by simp [f]
      rw [this]; ring
    · intro a _ b _ h; simpa using h
    · intro a _ b _ h; simpa using h
    · rw [disjoint_left]
      intro k hk hk'
      obtain ⟨a, _, ha⟩ := mem_image.mp hk'
      rw [mem_singleton] at hk
      omega
    · rw [disjoint_left]
      intro k hk hk'
      obtain ⟨a, _, ha⟩ := mem_image.mp hk
      rcases mem_union.mp hk' with h | h
      · rw [mem_singleton] at h; omega
      · obtain ⟨b, _, hb⟩ := mem_image.mp h; omega
  have h₄ := gauss_sum_le hT q
  have h₅ : ∑ k ∈ range q, f ((k : ℤ) + 1) ≤ 2 * T := by
    refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) h₄
    simp only [f]
    push_cast
    rfl
  calc _ ≤ ∑ x : ZMod q, f x.valMinAbs := sum_le_sum fun x _ => h₁ x
    _ ≤ _ := h₂
    _ = _ := h₃
    _ ≤ 1 + 2 * (2 * T) := by linarith
    _ = 1 + 2 * q / Real.sqrt c := by simp only [T]; field_simp

/-- Orthogonality over the multiples of a fixed element. -/
theorem sum_char_multiples {x t : ZMod q} {n : ℕ} (hn : n • x = 0) (h : x * t ≠ 0) :
    ∑ k ∈ range n, (stdAddChar ((k : ZMod q) * x * t) : ℂ) = 0 := by
  have hz : (stdAddChar (x * t) : ℂ) ≠ 1 := by
    intro e
    apply h
    apply ZMod.injective_stdAddChar
    rw [e, AddChar.map_zero_eq_one]
  have hp (k : ℕ) : (stdAddChar ((k : ZMod q) * x * t) : ℂ) = stdAddChar (x * t) ^ k := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_assoc]
  simp only [hp]
  rw [geom_sum_eq hz, ← AddChar.map_nsmul_eq_pow, ← smul_mul_assoc, hn, zero_mul,
    AddChar.map_zero_eq_one, sub_self, zero_div]

/-- A coordinate on which a cyclic subgroup acts nontrivially averages to one half. -/
theorem sum_sn_multiples {x t a : ZMod q} {n : ℕ} (hn : n • x = 0) (h : x * t ≠ 0) :
    ∑ k ∈ range n, sn (a + (k : ZMod q) * x * t) = n / 2 := by
  have : ∑ k ∈ range n, (stdAddChar (a + (k : ZMod q) * x * t) : ℂ) = 0 := by
    simp only [AddChar.map_add_eq_mul, ← mul_sum, sum_char_multiples hn h, mul_zero]
  have hr := congrArg Complex.re this
  rw [Complex.re_sum, Complex.zero_re] at hr
  simp only [sn, ← sum_div, sum_sub_distrib, hr, sum_const, card_range, nsmul_eq_mul, mul_one,
    sub_zero]

end FiniteMath.SecondTerm
end
