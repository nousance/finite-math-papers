module

public import Review.LawEveryProof.Restriction
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# Two sides of a pairing (first half of Lemma 17.3)

This is the general part of Paper 1's `Bilinear`, with weights of sum one in place of uniform laws: a bound on every point mass by
Fourier inversion, two applications of Jensen's inequality, and a character that sees that a value falls into a small set too
often.
-/

noncomputable section
namespace FiniteMath.LawEvery
open Finset Matrix
open scoped Classical ComplexConjugate

section Weighted
variable {A B : Type*} [Fintype A] [Fintype B] {G : Type*} [AddCommGroup G] [Fintype G]

theorem norm_mean_pow (u : A → ℝ) (hu : ∀ a, 0 ≤ u a) (h1 : ∑ a, u a = 1) (f : A → ℂ) (n : ℕ) :
    ‖∑ a, (u a : ℂ) * f a‖ ^ n ≤ ∑ a, u a * ‖f a‖ ^ n := by
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq ?_) n).trans
    (Real.pow_arith_mean_le_arith_mean_pow univ u (fun a => ‖f a‖) (fun a _ => hu a) h1 (fun a _ => norm_nonneg _) n)
  refine Fintype.sum_congr _ _ fun a => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hu a)]

/-- The sum of the even moments of the Fourier coefficients of a weighted family of points. -/
def moment (u : A → ℝ) (x : A → G) (k : ℕ) : ℝ := ∑ ψ : AddChar G ℂ, ‖∑ a, (u a : ℂ) * ψ (x a)‖ ^ (2 * k)

/-- Fourier inversion bounds every point mass. -/
theorem atom_le (m : A → ℝ) (hm : ∀ s, 0 ≤ m s) (f : A → G) (z : G) :
    ∑ s, (if f s = z then m s else 0) ≤ (∑ ψ : AddChar G ℂ, ‖∑ s, (m s : ℂ) * ψ (f s)‖) / Fintype.card G := by
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h1 : ∑ ψ : AddChar G ℂ, (∑ s, (m s : ℂ) * ψ (f s)) * ψ (-z) =
      (((∑ s, if f s = z then m s else 0) * Fintype.card G : ℝ) : ℂ) := by
    simp_rw [sum_mul]
    rw [sum_comm]
    push_cast
    refine Fintype.sum_congr _ _ fun s => ?_
    simp_rw [mul_assoc, ← AddChar.map_add_eq_mul]
    rw [← mul_sum, AddChar.sum_apply_eq_ite]
    by_cases h : f s = z
    · simp [h]
    · simp [h, ← sub_eq_add_neg, sub_eq_zero]
  have h2 : 0 ≤ (∑ s, if f s = z then m s else 0) * (Fintype.card G : ℝ) :=
    mul_nonneg (sum_nonneg fun s _ => by split_ifs; exacts [hm s, le_rfl]) hG.le
  rw [le_div_iff₀ hG, ← Complex.norm_of_nonneg h2, ← h1]
  refine (norm_sum_le _ _).trans_eq (Fintype.sum_congr _ _ fun ψ => ?_)
  rw [norm_mul, AddChar.norm_apply, mul_one]

/-- Two applications of Jensen's inequality, for any perfect pairing `T`. -/
theorem two_sided (u : A → ℝ) (hu : ∀ a, 0 ≤ u a) (hu1 : ∑ a, u a = 1) (v : B → ℝ) (hv : ∀ a, 0 ≤ v a)
    (hv1 : ∑ a, v a = 1) (x : A → G) (y : B → G) (T : G ≃+ AddChar G ℂ) (k : ℕ) :
    ‖∑ a, (u a : ℂ) * ∑ b, (v b : ℂ) * T (y b) (x a)‖ ^ (4 * k ^ 2) ≤
      moment v y k / Fintype.card G * moment u x k := by
  set μ : (Fin k → B) × (Fin k → B) → ℝ := fun s => (∏ i, v (s.1 i)) * ∏ i, v (s.2 i) with hμ
  set D : (Fin k → B) × (Fin k → B) → G := fun s => ∑ i, y (s.1 i) - ∑ i, y (s.2 i) with hD
  have hμ0 (s) : 0 ≤ μ s := mul_nonneg (prod_nonneg fun _ _ => hv _) (prod_nonneg fun _ _ => hv _)
  have hμ1 : ∑ s, μ s = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [hμ]
    rw [← sum_mul_sum, ← Fintype.sum_pow, hv1, one_pow, one_mul]
  have hexp (χ : AddChar G ℂ) : ((‖∑ b, (v b : ℂ) * χ (y b)‖ ^ (2 * k) : ℝ) : ℂ) = ∑ s, (μ s : ℂ) * χ (D s) := by
    rw [norm_power_expand, Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun s => Fintype.sum_congr _ _ fun s' => ?_
    simp only [hμ, hD, map_prod, Complex.conj_ofReal]
    push_cast
    rfl
  set V : A → ℂ := fun a => ∑ b, (v b : ℂ) * T (y b) (x a)
  set φ : G → ℂ := fun z => ∑ a, (u a : ℂ) * T z (x a) with hφ
  have heq : ((∑ a, u a * ‖V a‖ ^ (2 * k) : ℝ) : ℂ) = ∑ s, (μ s : ℂ) * φ (D s) := by
    rw [Complex.ofReal_sum]
    simp_rw [hφ, mul_sum]
    rw [sum_comm]
    refine Fintype.sum_congr _ _ fun a => ?_
    have h := hexp ((AddChar.doubleDualEmb (x a)).compAddMonoidHom T.toAddMonoidHom)
    rw [Complex.ofReal_mul]
    refine (congrArg ((u a : ℂ) * ·) h).trans ?_
    simp only [mul_sum]
    refine Fintype.sum_congr _ _ fun s => ?_
    exact mul_left_comm _ _ _
  have h1 : ‖∑ a, (u a : ℂ) * V a‖ ^ (2 * k) ≤ ‖∑ s, (μ s : ℂ) * φ (D s)‖ := by
    rw [← heq, Complex.norm_of_nonneg (sum_nonneg fun a _ => mul_nonneg (hu a) (by positivity))]
    exact norm_mean_pow u hu hu1 V _
  have hatom (z : G) : ∑ s, (if D s = z then μ s else 0) ≤ moment v y k / Fintype.card G := by
    refine (atom_le μ hμ0 D z).trans_eq ?_
    congr 1
    refine Fintype.sum_congr _ _ fun ψ => ?_
    rw [← hexp, Complex.norm_of_nonneg (by positivity)]
  have h2 : ∑ z, ‖φ z‖ ^ (2 * k) = moment u x k := Fintype.sum_equiv T.toEquiv _ _ fun _ => rfl
  rw [show 4 * k ^ 2 = 2 * k * (2 * k) by ring, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) h1 _).trans ((norm_mean_pow μ hμ0 hμ1 (fun s => φ (D s)) _).trans ?_)
  rw [← h2, mul_sum]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hatom z) (by positivity))
  simp_rw [sum_mul]
  rw [sum_comm]
  refine Fintype.sum_congr _ _ fun s => ?_
  simp [ite_mul]

/-- If the values fall into a set of few points too often, a nontrivial character sees it. -/
theorem exists_biased {I : Type*} [Fintype I] (m : A → ℝ) (hm : ∀ s, 0 ≤ m s) (hm1 : ∑ s, m s = 1) (f : A → G)
    (c : I → G) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (h : (Fintype.card I : ℝ) / Fintype.card G + Fintype.card I * ρ < ∑ s, if ∃ i, f s = c i then m s else 0) :
    ∃ ψ : AddChar G ℂ, ψ ≠ 0 ∧ ρ ≤ ‖∑ s, (m s : ℂ) * ψ (f s)‖ := by
  by_contra! hneg
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h1 : ∑ ψ : AddChar G ℂ, ‖∑ s, (m s : ℂ) * ψ (f s)‖ ≤ 1 + Fintype.card G * ρ := by
    calc _ ≤ ∑ ψ : AddChar G ℂ, ((if ψ = 0 then (1 : ℝ) else 0) + ρ) := by
          refine sum_le_sum fun ψ _ => ?_
          by_cases hp : ψ = 0
          · have h2 : ∑ s, (m s : ℂ) = 1 := by exact_mod_cast hm1
            simp [hp, h2, hρ]
          · rw [ite_eq_right hp, zero_add]
            exact (hneg ψ hp).le
      _ = _ := by simp [sum_add_distrib, AddChar.card_eq]
  have h2 (i : I) : ∑ s, (if f s = c i then m s else 0) ≤ 1 / Fintype.card G + ρ := by
    refine (atom_le m hm f (c i)).trans ((div_le_div_of_nonneg_right h1 hG.le).trans_eq ?_)
    field_simp
  refine h.not_ge ?_
  calc _ ≤ ∑ s, ∑ i, (if f s = c i then m s else 0) := by
        refine sum_le_sum fun s _ => ?_
        have h3 (i : I) : 0 ≤ if f s = c i then m s else 0 := by split_ifs; exacts [hm s, le_rfl]
        split_ifs with h4
        · obtain ⟨i, hi⟩ := h4
          refine le_trans (le_of_eq ?_) (single_le_sum (fun i _ => h3 i) (mem_univ i))
          rw [ite_eq_left hi]
        · exact sum_nonneg fun i _ => h3 i
    _ = ∑ i, ∑ s, (if f s = c i then m s else 0) := sum_comm
    _ ≤ ∑ _i : I, (1 / (Fintype.card G : ℝ) + ρ) := sum_le_sum fun i _ => h2 i
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

end Weighted

/-! ## The pairing of an invertible matrix -/

section Pairing
variable {q t : ℕ} [NeZero q] [Fact q.Prime]

/-- The character `x ↦ ψ (u · x)`. -/
def dotChar (ψ : AddChar (ZMod q) ℂ) : (Fin t → ZMod q) →+ AddChar (Fin t → ZMod q) ℂ where
  toFun u :=
    { toFun := fun v => ψ (u ⬝ᵥ v)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun v w => by rw [dotProduct_add, ψ.map_add_eq_mul] }
  map_zero' := by ext v; simp
  map_add' u v := by ext w; simp [add_dotProduct, AddChar.map_add_eq_mul]

omit [NeZero q] in
theorem dotChar_apply (ψ : AddChar (ZMod q) ℂ) (u v : Fin t → ZMod q) : dotChar ψ u v = ψ (u ⬝ᵥ v) := rfl

theorem dotChar_bijective (ψ : AddChar (ZMod q) ℂ) (hψ : ψ ≠ 0) : Function.Bijective (dotChar (t := t) ψ) := by
  rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq]
  refine ⟨(injective_iff_map_eq_zero _).2 fun u hu => ?_, rfl⟩
  funext i
  change u i = 0
  by_contra hi
  apply hψ
  ext a
  have hz := DFunLike.congr_fun hu (Pi.single i (a / u i))
  rw [dotChar_apply] at hz
  rwa [dotProduct_single, mul_div_cancel₀ _ hi, AddChar.zero_apply] at hz

/-- The pairing `(y, x) ↦ ψ (y V x)`. -/
def matrixPairing (ψ : AddChar (ZMod q) ℂ) (hψ : ψ ≠ 0) (V : Matrix (Fin t) (Fin t) (ZMod q)) (hV : IsUnit V.det) :
    (Fin t → ZMod q) ≃+ AddChar (Fin t → ZMod q) ℂ :=
  let T : (Fin t → ZMod q) →+ (Fin t → ZMod q) :=
    { toFun := fun y => y ᵥ* V
      map_zero' := by simp
      map_add' := add_vecMul V }
  let hT : Function.Bijective T :=
    (Fintype.bijective_iff_injective_and_card T).2
      ⟨vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 hV), rfl⟩
  AddEquiv.ofBijective ((dotChar ψ).comp T) ((dotChar_bijective ψ hψ).comp hT)

theorem matrixPairing_apply (ψ : AddChar (ZMod q) ℂ) (hψ : ψ ≠ 0) (V : Matrix (Fin t) (Fin t) (ZMod q))
    (hV : IsUnit V.det) (y x : Fin t → ZMod q) : matrixPairing ψ hψ V hV y x = ψ ((y ᵥ* V) ⬝ᵥ x) := rfl

omit [Fact q.Prime] in
theorem stdAddChar_ne_zero [Fact (1 < q)] : (ZMod.stdAddChar : AddChar (ZMod q) ℂ) ≠ 0 := fun hz =>
  one_ne_zero (α := ZMod q) (ZMod.injective_stdAddChar (by rw [hz]; rfl))

end Pairing

end FiniteMath.LawEvery
