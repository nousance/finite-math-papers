module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From one-set Fourier restriction to a two-sided incidence estimate

The only analytic estimate assumed by `bilinear` is `Restriction` for a
single nontrivial character and the current dimension. The proof of
`two_sided` works over arbitrary finite abelian groups with a perfect pairing.
The finite-field specialization constructs the pairing and derives the bias
from the number of pairs at which the bilinear form is zero or one.
-/

open Finset Matrix
open scoped BigOperators ComplexConjugate

noncomputable section
namespace BinaryBilinear

variable {A B G : Type*} [Fintype A] [Fintype B] [AddCommGroup G] [Fintype G]

private lemma ofReal_expect (f : A → ℝ) :
    ((𝔼 i, f i : ℝ) : ℂ) = 𝔼 i, (f i : ℂ) := by
  simp [Fintype.expect_eq_sum_div_card]

private lemma norm_expect_pow [Nonempty A] (f : A → ℂ) (n : ℕ) :
    ‖𝔼 i, f i‖ ^ n ≤ 𝔼 i, ‖f i‖ ^ n := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℂ)) n).trans ?_
  have hw : ∑ _ : A, (Fintype.card A : ℝ)⁻¹ = 1 := by
    simp [Fintype.card_ne_zero]
  simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_sum]
  simpa only [smul_eq_mul] using
    (convexOn_pow n).map_sum_le (fun _ _ => by positivity) hw
      (p := fun i => ‖f i‖) (fun i _ => norm_nonneg _)

omit [Fintype G] in
private lemma char_sum (ψ : AddChar G ℂ) {ι : Type*} (s : Finset ι) (f : ι → G) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, ψ.map_add_eq_mul, ih]

/-- Two independent uniform k-tuples from A. -/
abbrev Samples (A : Type*) (k : ℕ) := (Fin k → A) × (Fin k → A)

/-- The difference of the two k-fold sums. -/
def difference (x : A → G) (k : ℕ) (s : Samples A k) : G :=
  (∑ i, x (s.1 i)) - ∑ i, x (s.2 i)

omit [Fintype G] in
private lemma char_power (x : A → G) (k : ℕ) (ψ : AddChar G ℂ) :
    𝔼 s : Fin k → A, ψ (∑ i, x (s i)) = (𝔼 a, ψ (x a)) ^ k := by
  rw [Finset.expect_pow, Fintype.piFinset_univ]
  exact expect_congr rfl fun _ _ => char_sum _ _ _

/-- The characteristic function of the difference is a nonnegative even moment. -/
lemma char_difference (x : A → G) (k : ℕ) (ψ : AddChar G ℂ) :
    𝔼 s, ψ (difference x k s) = ((‖𝔼 a, ψ (x a)‖ ^ (2 * k) : ℝ) : ℂ) := by
  rw [← univ_product_univ, expect_product]
  simp only [difference, sub_eq_add_neg, ψ.map_add_eq_mul, ψ.map_neg_eq_conj]
  rw [← Fintype.expect_mul_expect, char_power]
  have hconj (f : (Fin k → A) → ℂ) : (𝔼 s, conj (f s)) = conj (𝔼 s, f s) := by
    simp [Fintype.expect_eq_sum_div_card]
  rw [hconj, char_power, map_pow, ← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    pow_mul]
  push_cast
  rfl

/-- Fourier inversion and the triangle inequality bound every point mass.
    No independence hypothesis is needed here. -/
lemma atom_le [DecidableEq G] (f : A → G) (z : G) :
    (𝔼 a, if f a = z then (1 : ℝ) else 0) ≤
      𝔼 ψ : AddChar G ℂ, ‖𝔼 a, ψ (f a)‖ := by
  calc
    _ = ‖𝔼 a, (((if f a = z then 1 else 0) : ℝ) : ℂ)‖ := by
      rw [← ofReal_expect, Complex.norm_of_nonneg]
      exact expect_nonneg fun i _ => by split <;> simp
    _ = ‖𝔼 a, 𝔼 ψ : AddChar G ℂ, ψ (f a - z)‖ := by
      simp [AddChar.expect_apply_eq_ite, sub_eq_zero, apply_ite Complex.ofReal]
    _ = ‖𝔼 ψ : AddChar G ℂ, (𝔼 a, ψ (f a)) * ψ (-z)‖ := by
      rw [expect_comm]
      simp only [sub_eq_add_neg, AddChar.map_add_eq_mul, expect_mul]
    _ ≤ 𝔼 ψ : AddChar G ℂ, ‖(𝔼 a, ψ (f a)) * ψ (-z)‖ :=
      RCLike.norm_expect_le (K := ℂ)
    _ = _ := by simp [AddChar.norm_apply]

lemma difference_mass [DecidableEq G] (x : A → G) (k : ℕ) (z : G) :
    (𝔼 s, if difference x k s = z then (1 : ℝ) else 0) ≤
      𝔼 ψ : AddChar G ℂ, ‖𝔼 a, ψ (x a)‖ ^ (2 * k) := by
  simpa only [char_difference, Complex.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    using atom_le (difference x k) z

omit [AddCommGroup G] in
private lemma expect_le_mass_sum (f : A → G) (g : G → ℝ)
    (hg : ∀ z, 0 ≤ g z) (m : ℝ) [DecidableEq G]
    (hm : ∀ z, (𝔼 a, if f a = z then (1 : ℝ) else 0) ≤ m) :
    (𝔼 a, g (f a)) ≤ m * ∑ z, g z := by
  calc
    _ = 𝔼 a, ∑ z, (if f a = z then (1 : ℝ) else 0) * g z := by simp [ite_mul]
    _ = ∑ z, (𝔼 a, if f a = z then (1 : ℝ) else 0) * g z := by
      simp only [expect_sum_comm, expect_mul]
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hm z) (hg z)

/-- Unnormalised sum of the even moments of the normalised Fourier coefficients. -/
def moment (x : A → G) (k : ℕ) : ℝ :=
  ∑ ψ : AddChar G ℂ, ‖𝔼 a, ψ (x a)‖ ^ (2 * k)

/-- Two applications of Jensen, valid for every perfect pairing of a finite
abelian group. The two samples are uniform and independent, and can have repeats. -/
theorem two_sided [Nonempty A] [Nonempty B] (x : A → G) (y : B → G)
    (T : G ≃+ AddChar G ℂ) (k : ℕ) :
    ‖𝔼 a, 𝔼 b, T (y b) (x a)‖ ^ (4 * k ^ 2) ≤
      (moment y k / Fintype.card G) * moment x k := by
  classical
  let φ (z : G) := 𝔼 a, T z (x a)
  let v (a : A) := 𝔼 b, T (y b) (x a)
  have heq : (𝔼 s, φ (difference y k s)) = ((𝔼 a, ‖v a‖ ^ (2 * k) : ℝ) : ℂ) := by
    unfold φ
    rw [expect_comm, ofReal_expect]
    refine expect_congr rfl fun a _ => ?_
    exact char_difference y k ((AddChar.doubleDualEmb (x a)).compAddMonoidHom T.toAddMonoidHom)
  have hlow : ‖𝔼 a, v a‖ ^ (2 * k) ≤ ‖𝔼 s, φ (difference y k s)‖ := by
    rw [heq, Complex.norm_of_nonneg (expect_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _)]
    exact norm_expect_pow v _
  have hmass (z : G) :
      (𝔼 s, if difference y k s = z then (1 : ℝ) else 0) ≤
        moment y k / Fintype.card G := by
    simpa only [Fintype.expect_eq_sum_div_card, AddChar.card_eq, moment]
      using difference_mass y k z
  have hsum : (∑ z, ‖φ z‖ ^ (2 * k)) = moment x k :=
    Fintype.sum_equiv T.toEquiv _ _ fun _ => rfl
  rw [show 4 * k ^ 2 = (2 * k) * (2 * k) by ring, pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hlow _).trans ?_
  refine (norm_expect_pow (fun s => φ (difference y k s)) _).trans ?_
  rw [← hsum]
  exact expect_le_mass_sum (difference y k) (fun z => ‖φ z‖ ^ (2 * k))
    (fun _ => pow_nonneg (norm_nonneg _) _) _ hmass

/-- If two specified values together occur unusually often, a nontrivial
character witnesses a bias of at least half the excess. -/
lemma exists_biased [Nonempty A] [DecidableEq G] (f : A → G) (u v : G) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (h : 2 / (Fintype.card G : ℝ) + 2 * ρ <
      𝔼 a, if f a = u ∨ f a = v then (1 : ℝ) else 0) :
    ∃ ψ : AddChar G ℂ, ψ ≠ 0 ∧ ρ ≤ ‖𝔼 a, ψ (f a)‖ := by
  classical
  by_contra! hneg
  have havg : (𝔼 ψ : AddChar G ℂ, ‖𝔼 a, ψ (f a)‖) ≤ 1 / (Fintype.card G : ℝ) + ρ := by
    calc
      _ ≤ 𝔼 ψ : AddChar G ℂ, ((if ψ = 0 then (1 : ℝ) else 0) + ρ) := by
        refine expect_le_expect fun ψ _ => ?_
        by_cases hp : ψ = 0
        · rw [hp, ite_eq_left rfl]
          simp [hρ]
        · rw [ite_eq_right hp, zero_add]
          exact (hneg ψ hp).le
      _ = _ := by
        rw [expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card]
        simp
  apply h.not_ge
  calc
    _ ≤ 𝔼 a, ((if f a = u then (1 : ℝ) else 0) + (if f a = v then (1 : ℝ) else 0)) := by
      refine expect_le_expect fun a _ => ?_
      by_cases hu : f a = u <;> by_cases hv : f a = v <;> norm_num [hu, hv] <;> split <;> norm_num
    _ ≤ (1 / (Fintype.card G : ℝ) + ρ) + (1 / (Fintype.card G : ℝ) + ρ) := by
      rw [expect_add_distrib]
      exact add_le_add ((atom_le f u).trans havg) ((atom_le f v).trans havg)
    _ = _ := by ring

section Matrix
variable {F : Type*} [Field F] [Fintype F] {t : ℕ}

private def dotChar (ψ : AddChar F ℂ) :
    (Fin t → F) →+ AddChar (Fin t → F) ℂ where
  toFun u :=
    { toFun := fun v => ψ (u ⬝ᵥ v)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun v w => by rw [dotProduct_add, ψ.map_add_eq_mul] }
  map_zero' := by ext v; simp
  map_add' u v := by ext w; simp [add_dotProduct, AddChar.map_add_eq_mul]

private lemma dotChar_bijective (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) :
    Function.Bijective (dotChar (t := t) ψ) := by
  rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq]
  refine ⟨(injective_iff_map_eq_zero _).2 ?_, rfl⟩
  intro u hu
  funext i
  change u i = 0
  by_contra hi
  apply hψ
  ext a
  have hz := DFunLike.congr_fun hu (Pi.single i (a / u i))
  change ψ (u ⬝ᵥ Pi.single i (a / u i)) = (0 : AddChar (Fin t → F) ℂ) _ at hz
  rwa [dotProduct_single, mul_div_cancel₀ _ hi, AddChar.zero_apply] at hz

/-- A nontrivial scalar character and an invertible matrix give a perfect pairing. -/
private def matrixPairing (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (V : Matrix (Fin t) (Fin t) F) (hV : IsUnit V.det) :
    (Fin t → F) ≃+ AddChar (Fin t → F) ℂ :=
  let T : (Fin t → F) →+ (Fin t → F) :=
    { toFun := fun y => y ᵥ* V
      map_zero' := by simp
      map_add' := add_vecMul V }
  let hT : Function.Bijective T :=
    (Fintype.bijective_iff_injective_and_card T).2
      ⟨vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 hV), rfl⟩
  AddEquiv.ofBijective ((dotChar ψ).comp T) ((dotChar_bijective ψ hψ).comp hT)

end Matrix

/-- Solving the two-sided bound for the cardinality product. -/
private lemma solve_bound (q p ρ α γ : ℝ) (t n : ℕ)
    (hp : 0 < p) (hρ : 0 < ρ) (hα : 0 < α)
    (hq : (2 : ℝ) ^ ((1 + γ) * α) = q)
    (h : ρ ^ n ≤ q ^ t * p ^ (-α)) :
    p ≤ ρ ^ (-(n : ℝ) / α) * (2 : ℝ) ^ ((1 + γ) * t) := by
  rw [Real.rpow_neg hp.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hp α)] at h
  apply (Real.rpow_le_rpow_iff hp.le (by positivity) hα).mp
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hρ.le,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), div_mul_cancel₀ _ hα.ne',
    Real.rpow_neg hρ.le, Real.rpow_natCast,
    show (1 + γ) * (t : ℝ) * α = (1 + γ) * α * t by ring,
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), hq,
    le_inv_mul_iff₀ (pow_pos hρ n)]
  exact h

section Binary
variable {q t : ℕ} [Fact q.Prime]

/-- Binary vectors interpreted in the prime field. -/
def bits (x : Fin t → Bool) : Fin t → ZMod q :=
  fun i => if x i then 1 else 0

/-- Scalar matrix entry y V x, written in row-first order. -/
def pair (V : Matrix (Fin t) (Fin t) (ZMod q)) (y x : Fin t → Bool) : ZMod q :=
  ∑ j, (∑ i, (if y i then 1 else 0) * V i j) * (if x j then 1 else 0)

/-- One-set hypothesis, in the normalization of the Fourier restriction bound. -/
def Restriction (ψ : AddChar (ZMod q) ℂ) (t k : ℕ) (α : ℝ) : Prop :=
  ∀ X : Finset (Fin t → Bool), X.Nonempty →
    (∑ ξ : Fin t → ZMod q, ‖𝔼 x ∈ X, ψ (∑ i, ξ i * (if x i then 1 else 0))‖ ^ (2 * k))
      ≤ (q : ℝ) ^ t * (X.card : ℝ) ^ (-α)

private lemma moment_le {ψ : AddChar (ZMod q) ℂ} (hψ : ψ ≠ 0)
    {k : ℕ} {α : ℝ} (hR : Restriction ψ t k α)
    (X : Finset (Fin t → Bool)) (hX : X.Nonempty) :
    moment (fun x : X => bits (q := q) x.val) k ≤ (q : ℝ) ^ t * (X.card : ℝ) ^ (-α) := by
  refine Eq.trans_le ?_ (hR X hX)
  symm
  refine Fintype.sum_bijective (dotChar ψ) (dotChar_bijective ψ hψ) _ _ fun ξ => ?_
  change _ = ‖𝔼 x : X, ψ (∑ i, ξ i * (if x.val i then 1 else 0))‖ ^ (2 * k)
  have heq (f : (Fin t → Bool) → ℂ) :
      (𝔼 x : X, f x.val) = 𝔼 x ∈ X, f x := by
    rw [Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, sum_coe_sort,
      Fintype.card_coe]
  rw [heq (fun x => ψ (∑ i, ξ i * (if x i then 1 else 0)))]

/-- The scalar entry is still binary. -/
def binary (V : Matrix (Fin t) (Fin t) (ZMod q)) (y x : Fin t → Bool) : Prop :=
  pair V y x = 0 ∨ pair V y x = 1

open scoped Classical

private lemma good_fraction (V : Matrix (Fin t) (Fin t) (ZMod q))
    (X Y : Finset (Fin t → Bool)) :
    (𝔼 a : Y × X, if pair V a.1.val a.2.val = 0 ∨ pair V a.1.val a.2.val = 1 then
      (1 : ℝ) else 0) =
      (∑ y ∈ Y, ((X.filter (binary V y)).card : ℝ)) /
        ((X.card : ℝ) * Y.card) := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Nat.cast_mul, mul_comm]
  congr 1
  have heq (f : (Fin t → Bool) → (Fin t → Bool) → ℝ) :
      ∑ y : Y, ∑ x : X, f y.val x.val = ∑ y ∈ Y, ∑ x ∈ X, f y x := by
    simp_rw [sum_coe_sort]
    exact sum_coe_sort Y (fun y => ∑ x ∈ X, f y x)
  rw [heq (fun y x => if pair V y x = 0 ∨ pair V y x = 1 then (1 : ℝ) else 0)]
  simp only [sum_boole]
  refine sum_congr rfl fun y _ => ?_
  congr 2
  ext x
  simp [binary]

/-- The dimension-independent factor in the product bound. -/
def constant (q k : ℕ) (η α : ℝ) : ℝ :=
  ((η - 2 / q) / 2) ^ (-((4 * k ^ 2 : ℕ) : ℝ) / α)

omit [Fact q.Prime] in
lemma constant_pos {η : ℝ} (hη : 2 / (q : ℝ) < η) (k : ℕ) (α : ℝ) :
    0 < constant q k η α :=
  Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hη) (by norm_num)) _

/-- The product bound from a single one-set restriction estimate. The hypothesis
on the powers of two means α = log₂(q)/(1+γ). The scalar character in the
restriction hypothesis need not coincide with the one extracted from the bias. -/
theorem bilinear {ψ : AddChar (ZMod q) ℂ} (hψ : ψ ≠ 0) {k : ℕ} {α γ η : ℝ}
    (hR : Restriction ψ t k α) (hα : 0 < α)
    (hq : (2 : ℝ) ^ ((1 + γ) * α) = q) (hη : 2 / (q : ℝ) < η)
    (V : Matrix (Fin t) (Fin t) (ZMod q)) (hV : IsUnit V.det)
    (X Y : Finset (Fin t → Bool)) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hc : η * X.card * Y.card < ∑ y ∈ Y, ((X.filter (binary V y)).card : ℝ)) :
    (X.card : ℝ) * Y.card ≤ constant q k η α * (2 : ℝ) ^ ((1 + γ) * t) := by
  let ρ : ℝ := (η - 2 / q) / 2
  have hρ : 0 < ρ := div_pos (sub_pos.mpr hη) (by norm_num)
  have hx : 0 < (X.card : ℝ) := by exact_mod_cast hX.card_pos
  have hy : 0 < (Y.card : ℝ) := by exact_mod_cast hY.card_pos
  let _ : Nonempty X := nonempty_coe_sort.mpr hX
  let _ : Nonempty Y := nonempty_coe_sort.mpr hY
  let f (a : Y × X) := pair V a.1.val a.2.val
  have hf : 2 / (Fintype.card (ZMod q) : ℝ) + 2 * ρ <
      𝔼 a, if f a = 0 ∨ f a = 1 then (1 : ℝ) else 0 := by
    unfold f
    rw [good_fraction, ZMod.card, show 2 / q + 2 * ρ = η by unfold ρ; ring,
      lt_div_iff₀ (mul_pos hx hy), ← mul_assoc]
    exact hc
  obtain ⟨χ, hχ, hb⟩ := exists_biased f 0 1 ρ hρ.le hf
  rw [← univ_product_univ, expect_product, expect_comm] at hb
  let x (a : X) := bits (q := q) a.val
  let y (b : Y) := bits (q := q) b.val
  let T := matrixPairing χ hχ V hV
  have hbias : ρ ≤ ‖𝔼 a, 𝔼 b, T (y b) (x a)‖ := hb
  refine solve_bound q _ ρ α γ t (4 * k ^ 2) (mul_pos hx hy) hρ hα hq ?_
  have hmain := (pow_le_pow_left₀ hρ.le hbias (4 * k ^ 2)).trans (two_sided x y T k)
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow] at hmain
  have hqpos : 0 < (q : ℝ) ^ t := pow_pos (by exact_mod_cast (Fact.out : Nat.Prime q).pos) t
  have hymom : moment y k / (q : ℝ) ^ t ≤ (Y.card : ℝ) ^ (-α) := by
    rw [div_le_iff₀ hqpos, mul_comm]
    exact moment_le hψ hR Y hY
  refine hmain.trans ?_
  calc
    _ ≤ (Y.card : ℝ) ^ (-α) * ((q : ℝ) ^ t * (X.card : ℝ) ^ (-α)) :=
      mul_le_mul hymom (moment_le hψ hR X hX)
        (sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg hy.le _)
    _ = _ := by rw [Real.mul_rpow hx.le hy.le]; ring

/-- Restriction exponent selected for any prescribed positive slack γ. -/
def exponent (q : ℕ) (γ : ℝ) : ℝ :=
  Real.log q / Real.log 2 / (1 + γ)

lemma exponent_spec {γ : ℝ} (hγ : 0 < γ) :
    0 < exponent q γ ∧ (2 : ℝ) ^ exponent q γ < q ∧
      (2 : ℝ) ^ ((1 + γ) * exponent q γ) = q := by
  have hq : (1 : ℝ) < q := by exact_mod_cast (Fact.out : Nat.Prime q).one_lt
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα : 0 < exponent q γ :=
    div_pos (div_pos (Real.log_pos hq) hlog) (by positivity)
  have heq : (2 : ℝ) ^ ((1 + γ) * exponent q γ) = q := by
    unfold exponent
    rw [mul_div_cancel₀ _ (by positivity), Real.rpow_def_of_pos (by norm_num),
      mul_div_cancel₀ _ hlog.ne', Real.exp_log (by linarith)]
  refine ⟨hα, ?_, heq⟩
  exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
    (lt_mul_of_one_lt_left hα (by simpa using hγ))).trans_eq heq

lemma standard_nontrivial : (ZMod.stdAddChar : AddChar (ZMod q) ℂ) ≠ 0 := by
  intro hz
  apply one_ne_zero (α := ZMod q)
  apply ZMod.injective_stdAddChar
  rw [hz]
  rfl


end Binary
end BinaryBilinear
