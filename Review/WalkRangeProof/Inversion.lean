module

public import FiniteMath.LazyWalk.LazyRational
public import Review.WalkRangeProof.Cap

@[expose] public section

/-!
# Fourier inversion on the torus

The probability of a fair hit is less than the integral of the upper factors when some
column is nonzero. The lazy return probability equals the integral of the factors
1 − 4p t. Its Fourier coefficients are nonnegative, so omitting a column costs at most
one factor 1 − 2p.
-/

noncomputable section
namespace LazyWalk.Range

open MeasureTheory Finset
open scoped Classical

variable {n : ℕ} {ι : Type} [Fintype ι]

/-- The cosine of twice the angle. -/
def co (c : Fin n → ℤ) (θ : T n) : ℝ := (AddCircle.toCircle (ang c θ) : ℂ).re

lemma co_eq (c : Fin n → ℤ) (θ : T n) : co c θ = 1 - 2 * tt c θ := by
  unfold co tt; ring

@[fun_prop] lemma continuous_co (c : Fin n → ℤ) : Continuous (co c) :=
  Complex.continuous_re.comp (continuous_circ c)

lemma ang_index_add (c e : Fin n → ℤ) (θ : T n) : ang (c + e) θ = ang c θ + ang e θ := by
  simp only [ang, Pi.add_apply, add_smul, sum_add_distrib]

lemma ang_index_neg (c : Fin n → ℤ) (θ : T n) : ang (-c) θ = -ang c θ := by
  simp only [ang, Pi.neg_apply, neg_smul, sum_neg_distrib]

lemma ang_index_zero (θ : T n) : ang 0 θ = 0 := by simp [ang]

omit [Fintype ι] in
lemma ang_index_sum (s : Finset ι) (f : ι → Fin n → ℤ) (θ : T n) :
    ang (∑ i ∈ s, f i) θ = ∑ i ∈ s, ang (f i) θ := by
  induction s using Finset.induction_on with
  | empty => simp [ang_index_zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, ang_index_add, ih]

lemma co_mul (c e : Fin n → ℤ) (θ : T n) :
    co c θ * co e θ = (co (c + e) θ + co (c + -e) θ) / 2 := by
  unfold co
  rw [ang_index_add, ang_index_add, ang_index_neg, AddCircle.toCircle_add,
    AddCircle.toCircle_add, AddCircle.toCircle_neg, Circle.coe_mul, Circle.coe_mul,
    Circle.coe_inv_eq_conj, Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma exists_unit_direction {c : Fin n → ℤ} (hc : c ≠ 0) : ∃ u : Fin n → ℝ, pair c u = 1 := by
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hc
  refine ⟨Pi.single l (1 / (c l : ℝ)), ?_⟩
  have hl' : (c l : ℝ) ≠ 0 := by exact_mod_cast hl
  unfold pair
  rw [Fintype.sum_eq_single l]
  · simp [hl']
  · intro j hj
    simp [hj]

/-- Orthogonality of characters. -/
lemma integral_co (c : Fin n → ℤ) : ∫ θ, co c θ = if c = 0 then 1 else 0 := by
  split
  · next h =>
    subst h
    have he (θ : T n) : co 0 θ = 1 := by simp [co, ang_index_zero]
    simp [he]
  · next h =>
    obtain ⟨u, hu⟩ := exists_unit_direction h
    refine ibp (continuous_yy c) (continuous_co c) u fun θ => ?_
    refine (yy_deriv c θ u).congr_deriv ?_
    rw [hu, co_eq, one_mul]

/-- The factor of a lazy step. -/
def lz (p t : ℝ) : ℝ := 1 - 4 * p * t

lemma lz_eq (p : ℝ) (c : Fin n → ℤ) (θ : T n) :
    lz p (tt c θ) = (1 - 2 * p) + 2 * p * co c θ := by
  rw [co_eq]; unfold lz; ring

lemma continuous_lz (p : ℝ) (c : Fin n → ℤ) : Continuous fun θ => lz p (tt c θ) := by
  unfold lz; fun_prop

/-- The Fourier coefficients of a product of lazy factors are nonnegative. -/
lemma coefficient_nonneg {κ : Type} {p : ℝ} (hp : 0 ≤ p) (hle : p ≤ 1 / 2) (a : κ → Fin n → ℤ)
    (s : Finset κ) (e : Fin n → ℤ) : 0 ≤ ∫ θ, co e θ * ∏ i ∈ s, lz p (tt (a i) θ) := by
  induction s using Finset.induction_on generalizing e with
  | empty =>
    simp only [prod_empty, mul_one, integral_co]
    split <;> norm_num
  | insert i s hi ih =>
    have c₁ : Continuous fun θ => ∏ i ∈ s, lz p (tt (a i) θ) :=
      continuous_finsetProd _ fun i _ => continuous_lz p (a i)
    have he (θ) : co e θ * ∏ j ∈ insert i s, lz p (tt (a j) θ) =
        (1 - 2 * p) * (co e θ * ∏ j ∈ s, lz p (tt (a j) θ)) +
        (p * (co (e + a i) θ * ∏ j ∈ s, lz p (tt (a j) θ)) +
          p * (co (e + -a i) θ * ∏ j ∈ s, lz p (tt (a j) θ))) := by
      rw [prod_insert hi, lz_eq]
      linear_combination (2 * p * ∏ j ∈ s, lz p (tt (a j) θ)) * co_mul e (a i) θ
    simp only [he]
    have hi' (e : Fin n → ℤ) (r : ℝ) :
        Continuous fun θ => r * (co e θ * ∏ j ∈ s, lz p (tt (a j) θ)) :=
      continuous_const.mul ((continuous_co e).mul c₁)
    have hi₂ : Continuous fun θ => p * (co (e + a i) θ * ∏ j ∈ s, lz p (tt (a j) θ)) +
        p * (co (e + -a i) θ * ∏ j ∈ s, lz p (tt (a j) θ)) := (hi' _ _).add (hi' _ _)
    rw [integral_plus (hi' e _) hi₂, integral_plus (hi' _ _) (hi' _ _),
      integral_const_mul, integral_const_mul, integral_const_mul]
    have h1 := ih e
    have h2 := ih (e + a i)
    have h3 := ih (e + -a i)
    have hq : 0 ≤ 1 - 2 * p := by linarith
    positivity

/-- The integral of the lazy factors over a set of columns. -/
def lazyInt {κ : Type} (p : ℝ) (a : κ → Fin n → ℤ) (s : Finset κ) : ℝ :=
  ∫ θ : T n, ∏ i ∈ s, lz p (tt (a i) θ)

/-- The integral of the upper factors over a set of columns. -/
def topInt {κ : Type} (a : κ → Fin n → ℤ) (s : Finset κ) : ℝ :=
  ∫ θ : T n, ∏ i ∈ s, top (tt (a i) θ)

lemma continuous_top (c : Fin n → ℤ) : Continuous fun θ => top (tt c θ) := by
  unfold top fac; fun_prop

lemma top_tt_pos (c : Fin n → ℤ) (θ : T n) : 0 < top (tt c θ) :=
  top_pos (tt_nonneg _ _) (tt_le_one _ _)

lemma lazyInt_nonneg {κ : Type} {p : ℝ} (hp : 0 ≤ p) (hle : p ≤ 1 / 4) (a : κ → Fin n → ℤ)
    (s : Finset κ) : 0 ≤ lazyInt p a s :=
  integral_nonneg fun θ => prod_nonneg fun i _ => by
    have h := tt_nonneg (a i) θ
    have h' := tt_le_one (a i) θ
    change 0 ≤ lz p (tt (a i) θ)
    unfold lz; nlinarith

lemma lazyInt_insert {κ : Type} {p : ℝ} (hp : 0 ≤ p) (hle : p ≤ 1 / 4) (a : κ → Fin n → ℤ)
    {s : Finset κ} {i : κ} (hi : i ∉ s) :
    (1 - 2 * p) * lazyInt p a s ≤ lazyInt p a (insert i s) := by
  have c₁ : Continuous fun θ => ∏ i ∈ s, lz p (tt (a i) θ) :=
    continuous_finsetProd _ fun i _ => continuous_lz p (a i)
  have he (θ) : ∏ j ∈ insert i s, lz p (tt (a j) θ) =
      (1 - 2 * p) * (∏ j ∈ s, lz p (tt (a j) θ)) +
        2 * p * (co (a i) θ * ∏ j ∈ s, lz p (tt (a j) θ)) := by
    rw [prod_insert hi, lz_eq]; ring
  unfold lazyInt
  simp only [he]
  have c₂ : Continuous fun θ => (1 - 2 * p) * ∏ j ∈ s, lz p (tt (a j) θ) := continuous_const.mul c₁
  have c₃ : Continuous fun θ => 2 * p * (co (a i) θ * ∏ j ∈ s, lz p (tt (a j) θ)) :=
    continuous_const.mul ((continuous_co _).mul c₁)
  rw [integral_plus c₂ c₃, integral_const_mul, integral_const_mul]
  have h := coefficient_nonneg hp (by linarith : p ≤ 1 / 2) a s (a i)
  have : 0 ≤ 2 * p * ∫ θ, co (a i) θ * ∏ j ∈ s, lz p (tt (a j) θ) := by positivity
  linarith

lemma lazyInt_subset {κ : Type} {p : ℝ} (hp : 0 ≤ p) (hle : p ≤ 1 / 4) (a : κ → Fin n → ℤ)
    {s t : Finset κ} (h : s ⊆ t) :
    (1 - 2 * p) ^ (t \ s).card * lazyInt p a s ≤ lazyInt p a t := by
  have hq : 0 ≤ 1 - 2 * p := by linarith
  have gen (r : Finset κ) (hr : Disjoint s r) :
      (1 - 2 * p) ^ r.card * lazyInt p a s ≤ lazyInt p a (s ∪ r) := by
    induction r using Finset.induction_on with
    | empty => simp
    | insert i r hi ih =>
      rw [disjoint_insert_right] at hr
      have hn : i ∉ s ∪ r := by simp [hr.1, hi]
      rw [card_insert_of_notMem hi, union_insert, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih hr.2) hq).trans (lazyInt_insert hp hle a hn)
  have h' := gen (t \ s) disjoint_sdiff
  rwa [union_sdiff_of_subset h] at h'

private lemma circ_zsmul (c : Fin n → ℤ) (m : ℤ) (θ : T n) :
    ang (m • c) θ = m • ang c θ := by
  simp only [ang, Pi.smul_apply, smul_sum, smul_smul, smul_eq_mul]

/-- The lazy return probability is the integral of the lazy factors. -/
theorem returnMass_eq (p : ℝ) (a : ι → Fin n → ℤ) :
    returnMass p a = lazyInt p a univ := by
  have he (θ : T n) : ∏ i, lz p (tt (a i) θ) =
      ∑ y : ι → Step, (∏ i, weight p (y i)) * co (stepSum a y) θ := by
    have h₁ (i : ι) : ((lz p (tt (a i) θ) : ℝ) : ℂ) =
        ∑ s : Step, (weight p s : ℂ) * (AddCircle.toCircle (jump s • ang (a i) θ) : ℂ) := by
      have hb (f : Bit → ℂ) : ∑ b, f b = f 0 + f 1 := Fin.sum_univ_two f
      have j0 : jump (some 0) = -1 := by decide
      have j1 : jump (some 1) = 1 := by decide
      have j2 : jump none = 0 := rfl
      rw [show (∑ s : Step, (weight p s : ℂ) *
        (AddCircle.toCircle (jump s • ang (a i) θ) : ℂ)) = _ from Fintype.sum_option _, hb,
        j0, j1, j2, zero_smul, one_smul, neg_one_smul, AddCircle.toCircle_zero,
        AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, lz_eq]
      simp only [weight, Circle.coe_one, mul_one]
      apply Complex.ext
      · simp only [co, Complex.ofReal_re, Complex.add_re, Complex.re_ofReal_mul, Complex.conj_re]
        ring
      · simp only [Complex.ofReal_im, Complex.add_im, Complex.im_ofReal_mul, Complex.conj_im]
        ring
    have h₂ : ((∏ i, lz p (tt (a i) θ) : ℝ) : ℂ) =
        ∑ y : ι → Step, ((∏ i, weight p (y i) : ℝ) : ℂ) *
          (AddCircle.toCircle (ang (stepSum a y) θ) : ℂ) := by
      rw [Complex.ofReal_prod]
      simp only [h₁]
      rw [Fintype.prod_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [prod_mul_distrib, Complex.ofReal_prod]
      congr 1
      rw [stepSum, ang_index_sum]
      simp only [circ_zsmul]
      have hs (s : Finset ι) : ∏ i ∈ s, (AddCircle.toCircle (jump (y i) • ang (a i) θ) : ℂ) =
          (AddCircle.toCircle (∑ i ∈ s, jump (y i) • ang (a i) θ) : ℂ) := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [prod_insert hi, sum_insert hi, AddCircle.toCircle_add, Circle.coe_mul, ih]
      exact hs univ
    have h₃ := congrArg Complex.re h₂
    rw [Complex.ofReal_re, Complex.re_sum] at h₃
    rw [h₃]
    exact sum_congr rfl fun y _ => by rw [Complex.re_ofReal_mul]; rfl
  unfold lazyInt
  simp only [he]
  have hc (y : ι → Step) : Continuous fun θ : T n => (∏ i, weight p (y i)) * co (stepSum a y) θ :=
    continuous_const.mul (continuous_co _)
  rw [integral_finsetSum _ fun y _ => integrable_cont (hc y)]
  unfold returnMass
  refine sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, integral_co]
  congr

private lemma half_norm (c : Fin n → ℤ) (θ : T n) :
    ‖(1 + (AddCircle.toCircle (ang c θ) : ℂ)) / 2‖ ^ 2 = 1 - tt c θ := by
  have h := circ_sq c θ
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, zero_add]
  unfold tt
  linarith

private lemma half_le (c : Fin n → ℤ) (θ : T n) :
    ‖(1 + (AddCircle.toCircle (ang c θ) : ℂ)) / 2‖ ≤ top (tt c θ) := by
  have h₀ := tt_nonneg c θ
  refine le_of_sq_le_sq ?_ (top_tt_pos c θ).le
  rw [half_norm, top_eq]
  have : 0 ≤ tt c θ ^ 3 := by positivity
  have : 0 ≤ tt c θ ^ 4 := by positivity
  nlinarith

private lemma half_lt (c : Fin n → ℤ) (θ : T n) (h : 0 < tt c θ) :
    ‖(1 + (AddCircle.toCircle (ang c θ) : ℂ)) / 2‖ < top (tt c θ) := by
  refine lt_of_pow_lt_pow_left₀ 2 (top_tt_pos c θ).le ?_
  rw [half_norm, top_eq]
  have : 0 < tt c θ ^ 3 := by positivity
  have : 0 < tt c θ ^ 4 := by positivity
  nlinarith

/-- The fair atom written with the real part of a product of half-angle factors. -/
private lemma bit_expand (a : ι → Fin n → ℤ) (s : Fin n → ℤ) (θ : T n) :
    ((AddCircle.toCircle (ang (-s) θ) : ℂ) *
      ∏ i, (1 + (AddCircle.toCircle (ang (a i) θ) : ℂ)) / 2).re =
      (∑ x : ι → Bit, co (bitSum a x + -s) θ) / 2 ^ Fintype.card ι := by
  have hb (f : Bit → ℂ) : ∑ b, f b = f 0 + f 1 := Fin.sum_univ_two f
  have h₁ : ∏ i, (1 + (AddCircle.toCircle (ang (a i) θ) : ℂ)) =
      ∑ x : ι → Bit, (AddCircle.toCircle (ang (bitSum a x) θ) : ℂ) := by
    have hf (i : ι) : 1 + (AddCircle.toCircle (ang (a i) θ) : ℂ) =
        ∑ b : Bit, (AddCircle.toCircle (b.val • ang (a i) θ) : ℂ) := by
      rw [hb, show (0 : Bit).val = 0 from rfl, show (1 : Bit).val = 1 from rfl, zero_smul, one_smul,
        AddCircle.toCircle_zero, Circle.coe_one]
    simp only [hf]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [bitSum, ang_index_sum]
    have hn (i : ι) : ang ((x i).val • a i) θ = (x i).val • ang (a i) θ := by
      rw [← natCast_zsmul, circ_zsmul, natCast_zsmul]
    simp only [hn]
    have hs (s : Finset ι) : ∏ i ∈ s, (AddCircle.toCircle ((x i).val • ang (a i) θ) : ℂ) =
        (AddCircle.toCircle (∑ i ∈ s, (x i).val • ang (a i) θ) : ℂ) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [prod_insert hi, sum_insert hi, AddCircle.toCircle_add, Circle.coe_mul, ih]
    exact hs univ
  rw [prod_div_distrib, prod_const, card_univ, h₁, ← mul_div_assoc, mul_sum]
  have h2 : ((2 : ℂ) ^ Fintype.card ι) = ((2 ^ Fintype.card ι : ℝ) : ℂ) := by push_cast; rfl
  rw [h2, Complex.div_ofReal_re, Complex.re_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [co, ang_index_add, add_comm, AddCircle.toCircle_add, Circle.coe_mul]

/-- The product of half-angle factors whose integral is an atom of the fair bit sum. -/
private def atom (a : ι → Fin n → ℤ) (s : Fin n → ℤ) (θ : T n) : ℝ :=
  ((AddCircle.toCircle (ang (-s) θ) : ℂ) *
    ∏ i, (1 + (AddCircle.toCircle (ang (a i) θ) : ℂ)) / 2).re

private lemma continuous_atom (a : ι → Fin n → ℤ) (s : Fin n → ℤ) : Continuous (atom a s) := by
  refine Complex.continuous_re.comp ((continuous_circ _).mul
    (continuous_finsetProd _ fun i _ => ?_))
  exact (continuous_const.add (continuous_circ _)).div_const 2

private lemma continuous_tops (a : ι → Fin n → ℤ) :
    Continuous fun θ : T n => ∏ i, top (tt (a i) θ) :=
  continuous_finsetProd _ fun i _ => continuous_top (a i)

private lemma integral_atom (a : ι → Fin n → ℤ) (s : Fin n → ℤ) :
    ∫ θ, atom a s θ = bitCount a s / 2 ^ Fintype.card ι := by
  unfold atom
  simp only [bit_expand]
  rw [integral_div, integral_finsetSum _ fun y _ => integrable_cont (continuous_co _)]
  congr 1
  unfold bitCount
  refine sum_congr rfl fun x _ => ?_
  rw [integral_co]
  simp only [← sub_eq_add_neg, sub_eq_zero]
  split <;> simp_all

private lemma atom_le_norm (a : ι → Fin n → ℤ) (s : Fin n → ℤ) (θ : T n) :
    atom a s θ ≤ ∏ i, ‖(1 + (AddCircle.toCircle (ang (a i) θ) : ℂ)) / 2‖ := by
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, Circle.norm_coe, one_mul, norm_prod]

private lemma atom_le (a : ι → Fin n → ℤ) (s : Fin n → ℤ) (θ : T n) :
    atom a s θ ≤ ∏ i, top (tt (a i) θ) :=
  (atom_le_norm a s θ).trans (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => half_le (a i) θ)

/-- Every atom of the fair bit sum is at most the integral of the upper factors. -/
theorem bitCount_le (a : ι → Fin n → ℤ) (s : Fin n → ℤ) :
    bitCount a s / 2 ^ Fintype.card ι ≤ topInt a univ := by
  rw [← integral_atom]
  exact integral_mono (integrable_cont (continuous_atom a s)) (integrable_cont (continuous_tops a))
    (atom_le a s)

/-- The bound is strict unless all columns vanish. -/
theorem bitCount_lt (a : ι → Fin n → ℤ) (s : Fin n → ℤ) (i₀ : ι) (h₀ : a i₀ ≠ 0) :
    bitCount a s / 2 ^ Fintype.card ι < topInt a univ := by
  obtain ⟨u, hu⟩ := exists_unit_direction h₀
  let θ₁ : T n := 0 + sh u (Real.pi / 2)
  have ht : 0 < tt (a i₀) θ₁ := by
    have hz : tt (a i₀) (0 : T n) = 0 ∧ yy (a i₀) (0 : T n) = 0 := by simp [tt, yy, ang]
    rw [show tt (a i₀) θ₁ = _ from tt_sh _ _ _ _, hu, hz.1, hz.2]
    have : (2 * 1 * (Real.pi / 2) : ℝ) = Real.pi := by ring
    rw [this, Real.cos_pi, Real.sin_pi]
    norm_num
  have hlt : atom a s θ₁ < ∏ i, top (tt (a i) θ₁) := by
    refine (atom_le_norm a s θ₁).trans_lt ?_
    rw [← mul_prod_erase univ _ (mem_univ i₀), ← mul_prod_erase univ (fun i => top (tt (a i) θ₁))
      (mem_univ i₀)]
    have hr : 0 < ∏ i ∈ univ.erase i₀, top (tt (a i) θ₁) := prod_pos fun i _ => top_tt_pos _ _
    exact (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => norm_nonneg _)
      fun i _ => half_le (a i) θ₁) (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_right (half_lt _ _ ht) hr)
  have hpos : 0 < ∫ θ, ((∏ i, top (tt (a i) θ)) - atom a s θ) :=
    ((continuous_tops a).sub (continuous_atom a s)).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) (fun θ => sub_nonneg.mpr (atom_le a s θ))
      (x := θ₁) (sub_pos.mpr hlt).ne'
  rw [integral_minus (continuous_tops a) (continuous_atom a s), integral_atom] at hpos
  exact sub_pos.mp hpos

end LazyWalk.Range
