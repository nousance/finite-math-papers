module

public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Restriction on a binary cube

We first remove the phases of the two scalar coefficients by character
orthogonality. Minkowski's inequality then tensorizes the scalar estimate
for arbitrary complex weights. Taking indicator weights gives the moment
estimate for the uniform distribution on a nonempty subset of the cube.
-/

noncomputable section
namespace BinaryCube
open Finset
open scoped BigOperators ComplexConjugate

section Phases

variable {G : Type*} [AddCommGroup G] [Fintype G]

private def coeff (k : ℕ) (a b : ℂ) (i : ℕ) : ℂ :=
  b ^ i * a ^ (k - i) * (k.choose i : ℂ)

omit [Fintype G] in
private lemma expand (ψ : AddChar G ℂ) (k : ℕ) (a b : ℂ) (ζ : G) :
    (a + ψ ζ * b) ^ k =
      ∑ i ∈ range (k + 1), coeff k a b i * (i • ψ) ζ := by
  rw [add_comm, add_pow]
  apply sum_congr rfl
  intro i _
  rw [mul_pow, AddChar.nsmul_apply, coeff]
  ring

private lemma moment (ψ : AddChar G ℂ) (k : ℕ) (a b : ℂ) :
    ∑ ζ, ‖a + ψ ζ * b‖ ^ (2 * k) =
      ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1),
        (coeff k a b i * conj (coeff k a b j) * ∑ ζ, (i • ψ - j • ψ) ζ).re := by
  have h (ζ : G) :
      ‖a + ψ ζ * b‖ ^ (2 * k) =
        ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1),
          (coeff k a b i * conj (coeff k a b j) * (i • ψ - j • ψ) ζ).re := by
    rw [Nat.mul_comm 2 k, pow_mul, ← norm_pow, Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj, expand, map_sum, sum_mul, Complex.re_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum, Complex.re_sum]
    apply sum_congr rfl
    intro j _
    rw [map_mul, AddChar.sub_apply, AddChar.map_neg_eq_conj]
    congr 1
    ring
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp_rw [mul_sum, Complex.re_sum]

/-- At an even integral moment the scalar character average is maximized by
putting both coefficients on the positive real axis. -/
theorem remove_phases (ψ : AddChar G ℂ) (k : ℕ) (a b : ℂ) :
    ∑ ζ, ‖a + ψ ζ * b‖ ^ (2 * k) ≤
      ∑ ζ, ‖(‖a‖ : ℂ) + ψ ζ * (‖b‖ : ℂ)‖ ^ (2 * k) := by
  classical
  have hc (i : ℕ) : coeff k (‖a‖ : ℂ) (‖b‖ : ℂ) i = (‖coeff k a b i‖ : ℂ) := by
    simp [coeff, norm_pow]
  rw [moment, moment]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [hc, hc, AddChar.sum_eq_ite]
  split
  · refine (Complex.re_le_norm _).trans ?_
    simp
  · simp

end Phases

variable {q k t : ℕ} [NeZero q] {h : ℝ} {ψ : AddChar (ZMod q) ℂ}

/-- The scalar restriction estimate at exponent `h`. -/
def ScalarBound (ψ : AddChar (ZMod q) ℂ) (k : ℕ) (h : ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
    ∑ ζ : ZMod q, ‖(((1 - s) ^ h : ℝ) : ℂ) + ψ ζ * ((s ^ h : ℝ) : ℂ)‖ ^ (2 * k) ≤ (q : ℝ)

/-- At equal amplitudes just the two extreme diagonal terms already
force the exponent required by Minkowski. -/
theorem ScalarBound.exponent (H : ScalarBound ψ k h) (hk : 0 < k) :
    1 ≤ h * (↑(2 * k) : ℝ) := by
  classical
  let A := (1 / 2 : ℝ) ^ h
  have ha : 0 < A := by unfold A; positivity
  let term (i j : ℕ) := (coeff k A A i * conj (coeff k A A j) * ∑ ζ, (i • ψ - j • ψ) ζ).re
  have hp (i j : ℕ) : 0 ≤ term i j := by
    unfold term coeff
    rw [AddChar.sum_eq_ite]
    split
    · simp only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.conj_ofReal, Complex.ofReal_re]
      positivity
    · simp
  have hub : ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1), term i j ≤ (q : ℝ) := by
    have H' := H (1 / 2) (by norm_num) (by norm_num)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, moment] at H'
    exact H'
  have h0 : 0 ∈ range (k + 1) := by simp
  have h1 : k ∈ range (k + 1) := by simp
  have hterms : term 0 0 + term k k ≤ (q : ℝ) := by
    refine le_trans ?_ (le_trans (add_le_sum (fun i _ ↦ sum_nonneg fun j _ ↦ hp i j)
      h0 h1 hk.ne) hub)
    exact add_le_add (single_le_sum (fun j _ ↦ hp 0 j) h0) (single_le_sum (fun j _ ↦ hp k j) h1)
  simp [term, coeff, ZMod.card, ← Complex.ofReal_pow, ← Complex.ofReal_mul] at hterms
  apply (Real.rpow_le_rpow_left_iff_of_base_lt_one (by norm_num : (0 : ℝ) < 1/2)
    (by norm_num)).mp
  rw [Real.rpow_mul_natCast (by norm_num), Real.rpow_one, two_mul, pow_add]
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  apply le_of_mul_le_mul_right _ hq
  change A ^ k * A ^ k * (q : ℝ) ≤ _
  linarith

private lemma homogeneous (hh : 0 < h) (hk : 0 < k) (H : ScalarBound ψ k h) (a b : ℂ) :
    ∑ ζ, ‖a + ψ ζ * b‖ ^ (2 * k) ≤
      (q : ℝ) * (‖a‖ ^ h⁻¹ + ‖b‖ ^ h⁻¹) ^ (h * (↑(2 * k) : ℝ)) := by
  let A := ‖a‖ ^ h⁻¹
  let B := ‖b‖ ^ h⁻¹
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  rcases (add_nonneg ha hb).eq_or_lt with hz | hpos
  · have ha' : A = 0 := by linarith
    have hb' : B = 0 := by linarith
    have h₀ (x : ℂ) (hzero : ‖x‖ ^ h⁻¹ = 0) : x = 0 :=
      norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) (inv_ne_zero hh.ne')).mp hzero)
    rw [h₀ a ha', h₀ b hb']
    simp [zero_pow (show 2 * k ≠ 0 by positivity)]
    positivity
  let s := B / (A + B)
  have hs : 0 ≤ s := div_nonneg hb hpos.le
  have hs' : s ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have hA : (1 - s) ^ h * (A + B) ^ h = ‖a‖ := by
    rw [← Real.mul_rpow (sub_nonneg.mpr hs') hpos.le, sub_mul, one_mul,
      show s * (A + B) = B from div_mul_cancel₀ _ hpos.ne', add_sub_cancel_right]
    exact Real.rpow_inv_rpow (norm_nonneg a) hh.ne'
  have hB : s ^ h * (A + B) ^ h = ‖b‖ := by
    rw [← Real.mul_rpow hs hpos.le, show s * (A + B) = B from div_mul_cancel₀ _ hpos.ne']
    exact Real.rpow_inv_rpow (norm_nonneg b) hh.ne'
  refine (remove_phases ψ k a b).trans ?_
  change _ ≤ (q : ℝ) * (A + B) ^ (h * (↑(2 * k) : ℝ))
  rw [Real.rpow_mul_natCast hpos.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (H s hs hs') (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro ζ _
  rw [← mul_pow, ← Complex.norm_of_nonneg (Real.rpow_nonneg hpos.le h),
    ← norm_mul, add_mul, mul_assoc (ψ ζ), ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    hA, hB]

/-- Minkowski after taking the inverse power in the scalar estimate.
The factor `C` is the number of frequencies in the remaining coordinates. -/
private lemma combine {I : Type*} [Fintype I] {n : ℕ} {r C A B : ℝ}
    (hh : 0 < h) (hr : 1 ≤ r) (hr' : r = h * (↑n : ℝ))
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (f g : I → ℂ) (hf : ∑ i, ‖f i‖ ^ n ≤ C * A ^ r) (hg : ∑ i, ‖g i‖ ^ n ≤ C * B ^ r) :
    ∑ i, (‖f i‖ ^ h⁻¹ + ‖g i‖ ^ h⁻¹) ^ r ≤ C * (A + B) ^ r := by
  have hr₀ : 0 < r := by linarith
  have hnorm (x : ℂ) : (‖x‖ ^ h⁻¹) ^ r = ‖x‖ ^ n := by
    rw [hr', Real.rpow_mul_natCast (by positivity), Real.rpow_inv_rpow (norm_nonneg _) hh.ne']
  have hbound (u : I → ℂ) {D : ℝ} (hD : 0 ≤ D) (hu : ∑ i, ‖u i‖ ^ n ≤ C * D ^ r) :
      (∑ i, (‖u i‖ ^ h⁻¹) ^ r) ^ (1 / r) ≤ C ^ r⁻¹ * D := by
    simp_rw [hnorm, one_div]
    refine (Real.rpow_le_rpow (sum_nonneg fun i _ ↦ by positivity) hu
      (by positivity : 0 ≤ r⁻¹)).trans_eq ?_
    rw [Real.mul_rpow hC (by positivity), Real.rpow_rpow_inv hD hr₀.ne']
  have hsum := Real.Lp_add_le_of_nonneg univ
    (f := fun i ↦ ‖f i‖ ^ h⁻¹) (g := fun i ↦ ‖g i‖ ^ h⁻¹) hr
    (by intros; positivity) (by intros; positivity)
  have hroot := hsum.trans (add_le_add (hbound f hA hf) (hbound g hB hg))
  rw [one_div, ← mul_add] at hroot
  replace hroot := Real.rpow_le_rpow
    (Real.rpow_nonneg (sum_nonneg fun i _ ↦ by positivity) _) hroot hr₀.le
  rw [Real.rpow_inv_rpow (sum_nonneg fun i _ ↦ by positivity) hr₀.ne',
    Real.mul_rpow (by positivity) (by positivity), Real.rpow_inv_rpow hC hr₀.ne'] at hroot
  exact hroot

private def prepend {α : Type*} (a : α) (x : Fin t → α) : Fin (t + 1) → α :=
  Fin.cons a x

private lemma sum_prepend {α M : Type*} [Fintype α] [AddCommMonoid M]
    (f : (Fin (t + 1) → α) → M) :
    ∑ x, f x = ∑ a, ∑ x, f (prepend a x) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t + 1) ↦ α)) f, Fintype.sum_prod_type]
  rfl

/-- The unnormalized Fourier transform of a weight supported on the binary cube. -/
def transform (ψ : AddChar (ZMod q) ℂ) (w : (Fin t → Bool) → ℂ) (ξ : Fin t → ZMod q) : ℂ :=
  ∑ x, ψ (∑ i, ξ i * (if x i then 1 else 0)) * w x

omit [NeZero q] in
private lemma transform_prepend (w : (Fin (t + 1) → Bool) → ℂ) (ζ : ZMod q) (ξ : Fin t → ZMod q) :
    transform ψ w (prepend ζ ξ) =
      transform ψ (fun x ↦ w (prepend false x)) ξ +
        ψ ζ * transform ψ (fun x ↦ w (prepend true x)) ξ := by
  unfold transform
  rw [sum_prepend, Fintype.sum_bool, add_comm, mul_sum]
  simp [prepend, Fin.sum_univ_succ, AddChar.map_add_eq_mul, mul_assoc]

/-- Tensorization of the scalar restriction estimate for arbitrary complex weights.
The scalar bound itself forces the exponent required by Minkowski. -/
theorem restriction_weighted (hk : 0 < k)
    (H : ScalarBound ψ k h) (w : (Fin t → Bool) → ℂ) :
    ∑ ξ, ‖transform ψ w ξ‖ ^ (2 * k) ≤
      (q : ℝ) ^ t * (∑ x, ‖w x‖ ^ h⁻¹) ^ (h * (↑(2 * k) : ℝ)) := by
  have hr := H.exponent hk
  have hh : 0 < h := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one hr) (by positivity)
  induction t with
  | zero =>
    simp only [transform, Fintype.sum_unique, Finset.univ_eq_empty, sum_empty,
      AddChar.map_zero_eq_one, one_mul, pow_zero]
    rw [Real.rpow_mul_natCast (by positivity), Real.rpow_inv_rpow (norm_nonneg _) hh.ne']
  | succ t ih =>
    rw [sum_prepend, sum_comm]
    simp_rw [transform_prepend]
    refine (sum_le_sum fun ξ _ ↦ homogeneous hh hk H _ _).trans ?_
    rw [← mul_sum, pow_succ', mul_assoc, sum_prepend (fun x ↦ ‖w x‖ ^ h⁻¹),
      Fintype.sum_bool, add_comm]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
    exact combine hh hr rfl (by positivity)
      (sum_nonneg fun _ _ ↦ by positivity) (sum_nonneg fun _ _ ↦ by positivity)
      _ _ (ih _) (ih _)

/-- The unnormalized restriction inequality, including the empty set. -/
theorem restriction_sum {α : ℝ} (hk : 0 < k)
    (H : ScalarBound ψ k (1 - α / (2 * k : ℝ))) (X : Finset (Fin t → Bool)) :
    ∑ ξ : Fin t → ZMod q, ‖∑ x ∈ X, ψ (∑ i, ξ i * (if x i then 1 else 0))‖ ^ (2 * k) ≤
      (q : ℝ) ^ t * (X.card : ℝ) ^ ((2 * k : ℝ) - α) := by
  let h := 1 - α / (2 * k : ℝ)
  have hexp : h * (↑(2 * k) : ℝ) = (2 * k : ℝ) - α := by
    unfold h
    push_cast
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)]
  have hh : 0 < h :=
    pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one (H.exponent hk)) (by positivity)
  let w (x : Fin t → Bool) : ℂ := if x ∈ X then 1 else 0
  have hwt : ∑ x, ‖w x‖ ^ h⁻¹ = (X.card : ℝ) := by
    simp [w, apply_ite (fun x : ℂ ↦ ‖x‖ ^ h⁻¹), Real.zero_rpow (inv_ne_zero hh.ne')]
  have he (ξ : Fin t → ZMod q) : transform ψ w ξ =
      ∑ x ∈ X, ψ (∑ i, ξ i * (if x i then 1 else 0)) := by
    simp [transform, w, mul_ite, ← sum_filter]
  have hbound := restriction_weighted (h := h) hk H w
  simp_rw [he, hwt, hexp] at hbound
  exact hbound

/-- The Fourier moment of a uniform random member of a binary subset. -/
theorem restriction {α : ℝ} (hk : 0 < k)
    (H : ScalarBound ψ k (1 - α / (2 * k : ℝ))) (X : Finset (Fin t → Bool)) (hX : X.Nonempty) :
    ∑ ξ : Fin t → ZMod q, ‖𝔼 x ∈ X, ψ (∑ i, ξ i * (if x i then 1 else 0))‖ ^ (2 * k) ≤
      (q : ℝ) ^ t * (X.card : ℝ) ^ (-α) := by
  have hx : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  simp_rw [expect_eq_sum_div_card, norm_div, Complex.norm_natCast, div_pow]
  rw [← sum_div, div_le_iff₀ (by positivity), mul_assoc, ← Real.rpow_natCast (X.card : ℝ),
    ← Real.rpow_add hx, add_comm, ← sub_eq_add_neg, Nat.cast_mul, Nat.cast_ofNat]
  exact restriction_sum hk H X

open Filter in
/-- The same moment order works in all dimensions and for all nonempty subsets. -/
theorem eventually_restriction {α : ℝ}
    (H : ∀ᶠ k : ℕ in atTop, ScalarBound ψ k (1 - α / (2 * k : ℝ))) :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℕ, ∀ X : Finset (Fin t → Bool), X.Nonempty →
      ∑ ξ : Fin t → ZMod q, ‖𝔼 x ∈ X, ψ (∑ i, ξ i * (if x i then 1 else 0))‖ ^ (2 * k) ≤
        (q : ℝ) ^ t * (X.card : ℝ) ^ (-α) := by
  filter_upwards [H, eventually_gt_atTop 0] with k hH hk
  exact fun _ ↦ restriction hk hH

end BinaryCube
