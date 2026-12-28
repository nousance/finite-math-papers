module

public import Review.SymmSharpProof.Law

@[expose] public section

/-! # Weighted atom bound modulo a large prime

We adapt the character-sum proof of `SymmNameCoreProof.Cosine`.
The inputs to each of the 2h invertible maps now have Bernoulli law p.
-/

noncomputable section
namespace FiniteMath.SymmWeight.Sharp
open Finset Matrix FiniteMath.SymmName
open scoped Classical

variable {P : ℕ} [Fact P.Prime] {p μ : ℝ}

theorem vector_moment (h e : ℕ) (hP : 2*h < P) (mom : SmallMoment p μ h)
    (M : Matrix (Fin e) (Fin e) (ZMod P)) (hM : IsUnit M) :
    ∑ ξ : Fin e → ZMod P, (∏ j, ‖factor p (ZMod.stdAddChar (M j ⬝ᵥ ξ))‖)^(2*h) ≤
      ((P:ℝ)*μ)^e := by
  have h₁ : Function.Bijective M.mulVec := by
    rw [Function.Bijective, Matrix.mulVec_injective_iff_isUnit]
    exact ⟨hM, Matrix.mulVec_surjective_iff_isUnit.2 hM⟩
  have h₂ := Function.Bijective.sum_comp h₁ fun η : Fin e → ZMod P =>
    (∏ j, ‖factor p (ZMod.stdAddChar (η j))‖)^(2*h)
  refine le_trans h₂.le ?_
  simp_rw [← prod_pow]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ)
    (fun _ (z : ZMod P) => ‖factor p (ZMod.stdAddChar z)‖^(2*h)),
    prod_const,card_univ,Fintype.card_fin]
  exact pow_le_pow_left₀ (by positivity) (mom P hP) _

theorem atom_mod (p0 : 0 < p) (p1 : p < 1) (h e : ℕ) (hh : 0 < h)
    (hP : 2*h < P) (mom : SmallMoment p μ h)
    (M : Fin (2*h) → Matrix (Fin e) (Fin e) (ZMod P))
    (hM : ∀ a, IsUnit (M a)) (c : Fin e → ZMod P) :
    mass (prob p) (univ.filter fun x : Fin (2*h) × Fin e → Bool =>
      ∑ i, (if x i then M i.1 i.2 else 0) = c) ≤ μ^e := by
  have hP0 : (0:ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  set S := univ.filter fun x : Fin (2*h) × Fin e → Bool =>
      ∑ p, (if x p then M p.1 p.2 else 0) = c with hS
  have orth : ∀ y : Fin e → ZMod P, ∑ ξ : Fin e → ZMod P, (ZMod.stdAddChar (y ⬝ᵥ ξ) : ℂ) =
      if y = 0 then (P:ℂ)^e else 0 := by
    intro y
    have : ∀ ξ : Fin e → ZMod P, (ZMod.stdAddChar (y ⬝ᵥ ξ) : ℂ) =
        ∏ j, ZMod.stdAddChar (y j * ξ j) := fun ξ => char_sum _ _ _
    simp_rw [this]
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ)
      (fun j (z : ZMod P) => (ZMod.stdAddChar (y j * z) : ℂ))]
    have h1 : ∀ j, ∑ z : ZMod P, (ZMod.stdAddChar (y j * z) : ℂ) = if y j = 0 then (P:ℂ) else 0 := by
      intro j
      have h4 := AddChar.sum_mulShift (y j) (ZMod.isPrimitive_stdAddChar P)
      rw [ZMod.card] at h4
      push_cast at h4
      rw [← h4]
      exact sum_congr rfl fun x _ => by rw [mul_comm]
    simp_rw [h1]
    split_ifs with h0
    · subst h0; simp
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
      exact prod_eq_zero (mem_univ j) (ite_eq_right hj)
  have h1 : ((mass (prob p) S : ℂ) * (P:ℂ)^e) = ∑ ξ : Fin e → ZMod P, ZMod.stdAddChar (-(c ⬝ᵥ ξ)) *
      ∏ i : Fin (2*h) × Fin e, factor p (ZMod.stdAddChar (M i.1 i.2 ⬝ᵥ ξ)) := by
    have h2 : ∀ ξ : Fin e → ZMod P, (ZMod.stdAddChar (-(c ⬝ᵥ ξ)) : ℂ) *
        ∏ i : Fin (2*h) × Fin e, factor p (ZMod.stdAddChar (M i.1 i.2 ⬝ᵥ ξ)) =
        ∑ x : Fin (2*h) × Fin e → Bool, (prob p x : ℂ) *
          ZMod.stdAddChar ((∑ i, (if x i then M i.1 i.2 else 0) - c) ⬝ᵥ ξ) := by
      intro ξ
      have h3 : ∀ i : Fin (2*h) × Fin e, factor p (ZMod.stdAddChar (M i.1 i.2 ⬝ᵥ ξ)) =
          ∑ b : Bool, (coin p b : ℂ) * ZMod.stdAddChar ((if b then M i.1 i.2 else 0) ⬝ᵥ ξ) := by
        intro i
        simp [factor,coin,add_comm]
      simp_rw [h3]
      rw [prod_univ_sum,Fintype.piFinset_univ,mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [prod_mul_distrib, ← char_sum, mul_left_comm, ← AddChar.map_add_eq_mul, sub_dotProduct,
        sum_dotProduct,prob, Complex.ofReal_prod]
      congr 2; ring
    simp_rw [h2]
    rw [sum_comm]
    simp_rw [← mul_sum,orth,sub_eq_zero,mul_ite,mul_zero]
    rw [← sum_filter, ← sum_mul, mass, Complex.ofReal_sum]
  have h2 : mass (prob p) S * (P:ℝ)^e ≤ ∑ ξ : Fin e → ZMod P, ∏ a : Fin (2*h),
      ∏ j, ‖factor p (ZMod.stdAddChar (M a j ⬝ᵥ ξ))‖ := by
    have m0 := mass_nonneg (prob_nonneg p0 p1) S
    have eq : ‖(mass (prob p) S : ℂ) * (P:ℂ)^e‖ = mass (prob p) S * (P:ℝ)^e := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg m0]; simp
    rw [← eq,h1]
    refine (norm_sum_le _ _).trans (sum_le_sum fun ξ _ => ?_)
    rw [norm_mul, norm_prod, Fintype.prod_prod_type]
    simp
  have amgm : ∀ F : Fin (2*h) → ℝ, (∀ a, 0 ≤ F a) → ∏ a, F a ≤ (1/(2*h:ℕ):ℝ) * ∑ a, F a^(2*h) := by
    intro F hF
    have hl : ((2*h:ℕ):ℝ) ≠ 0 := by positivity
    have := Real.geom_mean_le_arith_mean_weighted (univ : Finset (Fin (2*h)))
      (fun _ => (1/(2*h:ℕ):ℝ)) (fun a => F a^(2*h)) (fun _ _ => by positivity)
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hl])
      (fun a _ => pow_nonneg (hF a) _)
    rw [← mul_sum] at this
    refine le_trans (le_of_eq (prod_congr rfl fun a _ => ?_)) this
    rw [one_div, Real.pow_rpow_inv_natCast (hF a) (by omega)]
  have h3 : mass (prob p) S * (P:ℝ)^e ≤ ((P:ℝ)*μ)^e := by
    refine h2.trans ((sum_le_sum fun ξ _ => amgm _ fun _ => by positivity).trans ?_)
    rw [← mul_sum,sum_comm]
    refine le_trans (mul_le_mul_of_nonneg_left
      (sum_le_sum fun a _ => vector_moment h e hP mom (M a) (hM a)) (by positivity)) ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
      one_div_mul_cancel (by positivity), one_mul]
  rw [mul_pow,mul_comm] at h3
  exact le_of_mul_le_mul_left h3 (by positivity)

end FiniteMath.SymmWeight.Sharp
