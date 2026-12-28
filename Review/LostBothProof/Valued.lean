module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Common zeros of polynomials with coefficients close to given ones, for a valuation
-/

noncomputable section
open Finset
open scoped Classical Matrix
namespace FiniteMath.LostBoth

variable {r : ℕ}

section
variable {A R : Type*} [CommRing A] [CommRing R] (φ : A →+* R)

/-- Expansion to first order. -/
theorem taylor (P : MvPolynomial (Fin r) A) (u w : Fin r → R) (t : R) :
    ∃ e, MvPolynomial.eval₂ φ (fun i => u i + t * w i) P = MvPolynomial.eval₂ φ u P +
      t * ∑ i, w i * MvPolynomial.eval₂ φ u (MvPolynomial.pderiv i P) + t^2 * e := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨e, he⟩ := hp
    obtain ⟨e', he'⟩ := hq
    refine ⟨e + e', ?_⟩
    simp only [MvPolynomial.eval₂_add, he, he', map_add, mul_add, Finset.sum_add_distrib]
    ring
  | mul_X p j hp =>
    obtain ⟨e, he⟩ := hp
    let s := ∑ i, w i * MvPolynomial.eval₂ φ u (MvPolynomial.pderiv i p)
    refine ⟨e * (u j + t * w j) + s * w j, ?_⟩
    have : ∑ i, w i * MvPolynomial.eval₂ φ u (MvPolynomial.pderiv i (p * MvPolynomial.X j)) =
        s * u j + w j * MvPolynomial.eval₂ φ u p := by
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_X, mul_add, Finset.sum_add_distrib, s, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.sum_eq_single j]
        · rw [MvPolynomial.pderiv_X_self, MvPolynomial.eval₂_one, mul_one]
        · intro i _ ne
          rw [MvPolynomial.pderiv_X_of_ne ne.symm, MvPolynomial.eval₂_zero]; ring
        · simp
    rw [this, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, he, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_X]
    ring

/-- Far away the leading form dominates. -/
theorem leading_part {S : Type*} [CommRing S] (ψ : R →+* S) {D : ℕ} (P : MvPolynomial (Fin r) A)
    (hP : P.totalDegree ≤ D) (w : Fin r → R) (t : R) : ∃ e : R, ∀ l : S, l * ψ t = 1 →
      MvPolynomial.eval₂ (ψ.comp φ) (fun i => l * ψ (w i)) P =
        l^D * ψ (MvPolynomial.eval₂ φ w (MvPolynomial.homogeneousComponent D P) + t * e) := by
  refine ⟨∑ i ∈ range D, t^(D-1-i) * MvPolynomial.eval₂ φ w (MvPolynomial.homogeneousComponent i P),
    fun l hl => ?_⟩
  have e1 : P = ∑ i ∈ range (D+1), MvPolynomial.homogeneousComponent i P := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
    exact MvPolynomial.homogeneousComponent_eq_zero i P (by simpa using hi)
  have term (i : ℕ) : MvPolynomial.eval₂ (ψ.comp φ) (fun i => l * ψ (w i))
      (MvPolynomial.homogeneousComponent i P) =
        l^i * ψ (MvPolynomial.eval₂ φ w (MvPolynomial.homogeneousComponent i P)) := by
    rw [MvPolynomial.hom_eval₂, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hd := (MvPolynomial.homogeneousComponent_isHomogeneous i P) (MvPolynomial.mem_support_iff.mp hm)
    have : ∑ j ∈ m.support, m j = i := by
      rw [← hd, Finsupp.weight_apply]
      simp [Finsupp.sum]
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this, Function.comp]
    ring
  conv_lhs => rw [e1]
  rw [MvPolynomial.eval₂_sum, Finset.sum_range_succ, term, map_add, mul_add, add_comm]
  congr 1
  rw [map_mul, map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  rw [term, map_mul, map_pow]
  have : l^i = l^D * (ψ t * ψ t^(D-1-i)) := by
    have e : D = i + (D-1-i+1) := by omega
    conv_rhs => rw [← pow_succ', e, pow_add, mul_assoc,
      show i + (D-1-i+1) - 1 - i + 1 = D-1-i+1 by omega, ← mul_pow, hl, one_pow, mul_one]
  rw [this]; ring
end

variable {K : Subfield ℝ} (V : ValuationSubring ℝ) (hK : ∀ a ∈ K, a ∈ V)

/-- The inclusion of the field of coefficients in the valuation ring. -/
def incl : K →+* V := K.subtype.codRestrict V fun a => hK a.1 a.2

/-- Coefficients in the residue field. -/
def bar : K →+* IsLocalRing.ResidueField V := (IsLocalRing.residue V).comp (incl V hK)

local notation "res" => IsLocalRing.residue V

theorem res_zero {a : V} : res a = 0 ↔ a ∈ IsLocalRing.maximalIdeal V := IsLocalRing.residue_eq_zero_iff a

theorem bar_eval (P : MvPolynomial (Fin r) K) (u : Fin r → V) :
    res (MvPolynomial.eval₂ (incl V hK) u P) = MvPolynomial.eval₂ (bar V hK) (fun i => res (u i)) P :=
  MvPolynomial.hom_eval₂ _ _ _ _

theorem real_eval (P : MvPolynomial (Fin r) K) (u : Fin r → V) :
    ((MvPolynomial.eval₂ (incl V hK) u P : V) : ℝ) = MvPolynomial.eval₂ K.subtype (fun i => (u i : ℝ)) P :=
  MvPolynomial.hom_eval₂ P (incl V hK) V.subtype u

theorem bar_point (P : MvPolynomial (Fin r) K) (z : Fin r → K) :
    MvPolynomial.eval₂ (bar V hK) (fun i => bar V hK (z i)) P = bar V hK (MvPolynomial.eval z P) := by
  have := MvPolynomial.hom_eval₂ P (RingHom.id K) (bar V hK) z
  rw [RingHom.comp_id] at this
  exact this.symm

variable {J I : Type*} [Fintype J] {M : J → MvPolynomial (Fin r) K} {P : I → MvPolynomial (Fin r) K}
  {z : J → Fin r → K} {s : J → Fin r → V}

theorem values_unit (hM : ∀ i j, MvPolynomial.eval (z i) (M j) = if i = j then 1 else 0)
    (hs : ∀ i l, res (s i l) = bar V hK (z i l)) :
    IsUnit (Matrix.det fun i j : J => MvPolynomial.eval₂ (incl V hK) (s i) (M j)) := by
    let B : Matrix J J V := fun i j => MvPolynomial.eval₂ (incl V hK) (s i) (M j)
    have at_s (i) (Q : MvPolynomial (Fin r) K) :
        res (MvPolynomial.eval₂ (incl V hK) (s i) Q) = bar V hK (MvPolynomial.eval (z i) Q) := by
      rw [bar_eval, funext (hs i), bar_point]
    change IsUnit B.det
    have : res B.det = 1 := by
      rw [RingHom.map_det]
      have : (res).mapMatrix B = 1 := by
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply]
        simp only [B, at_s, hM]
        split_ifs <;> simp
      rw [this, Matrix.det_one]
    by_contra n
    have := (res_zero V).mpr ((IsLocalRing.mem_maximalIdeal _).mpr n)
    simp_all

/-- Values at the points s i can be prescribed. -/
theorem values_free (hM : ∀ i j, MvPolynomial.eval (z i) (M j) = if i = j then 1 else 0)
    (hs : ∀ i l, res (s i l) = bar V hK (z i l)) (v : J → ℝ) :
    ∃ w : J → ℝ, ∀ i, ∑ j, w j * MvPolynomial.eval₂ K.subtype (fun l => (s i l : ℝ)) (M j) = v i := by
  let B : Matrix J J V := fun i j => MvPolynomial.eval₂ (incl V hK) (s i) (M j)
  have uB : IsUnit (V.subtype.mapMatrix B).det := by
    rw [← RingHom.map_det]; exact (values_unit V hK hM hs).map V.subtype
  refine ⟨(V.subtype.mapMatrix B)⁻¹ *ᵥ v, fun i => ?_⟩
  have : V.subtype.mapMatrix B *ᵥ ((V.subtype.mapMatrix B)⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ uB, Matrix.one_mulVec]
  conv_rhs => rw [← congrFun this i]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, ← real_eval V hK]; rfl

/-- Small corrections make the P a vanish at the points s i. -/
theorem corrections (hM : ∀ i j, MvPolynomial.eval (z i) (M j) = if i = j then 1 else 0)
    (hP : ∀ i a, MvPolynomial.eval (z i) (P a) = 0) (hs : ∀ i l, res (s i l) = bar V hK (z i l)) :
    ∃ c : I → J → V, (∀ a j, res (c a j) = 0) ∧ ∀ a i, MvPolynomial.eval₂ (incl V hK) (s i) (P a) =
      ∑ j, c a j * MvPolynomial.eval₂ (incl V hK) (s i) (M j) := by
  let B : Matrix J J V := fun i j => MvPolynomial.eval₂ (incl V hK) (s i) (M j)
  have at_s (i) (Q : MvPolynomial (Fin r) K) :
      res (MvPolynomial.eval₂ (incl V hK) (s i) Q) = bar V hK (MvPolynomial.eval (z i) Q) := by
    rw [bar_eval, funext (hs i), bar_point]
  have uB : IsUnit B.det := values_unit V hK hM hs
  refine ⟨fun a => B⁻¹ *ᵥ fun i => MvPolynomial.eval₂ (incl V hK) (s i) (P a), fun a j => ?_, fun a i => ?_⟩
  · simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, at_s, hP, map_zero, mul_zero,
      Finset.sum_const_zero]
  · have : B *ᵥ (B⁻¹ *ᵥ fun i => MvPolynomial.eval₂ (incl V hK) (s i) (P a)) =
        fun i => MvPolynomial.eval₂ (incl V hK) (s i) (P a) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ uB, Matrix.one_mulVec]
    rw [← congrFun this i]
    simp only [Matrix.mulVec, dotProduct, B]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The coordinate with the largest value divides the others. -/
theorem largest {x : Fin r → ℝ} (hx : x ≠ 0) : ∃ l, x l ≠ 0 ∧ ∀ i, x i / x l ∈ V := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  obtain ⟨l, _, hl⟩ := Finset.exists_max_image univ (fun i => V.valuation (x i)) ⟨j, Finset.mem_univ j⟩
  have l0 : x l ≠ 0 := fun h => by
    have := hl j (Finset.mem_univ j)
    rw [h, map_zero, le_zero_iff, map_eq_zero] at this
    exact hj this
  refine ⟨l, l0, fun i => ?_⟩
  rw [← V.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ (hl i (Finset.mem_univ i)) zero_le

variable {c : I → J → V} (hc : ∀ (a : I) (j : J), IsLocalRing.residue V (c a j) = 0) {D : ℕ}
include hc

/-- Common zeros are integral when the leading forms have no common zero in the residue field. -/
theorem integral (dM : ∀ j, (M j).totalDegree ≤ D) (dP : ∀ a, (P a).totalDegree ≤ D)
    (inf : ∀ u : Fin r → IsLocalRing.ResidueField V, (∀ a, MvPolynomial.eval₂ (bar V hK) u
      (MvPolynomial.homogeneousComponent D (P a)) = 0) → u = 0) {x : Fin r → ℝ}
    (hx : ∀ a, MvPolynomial.eval₂ K.subtype x (P a) =
      ∑ j, (c a j : ℝ) * MvPolynomial.eval₂ K.subtype x (M j)) (i : Fin r) : x i ∈ V := by
  by_contra no
  have x0 : x ≠ 0 := fun h => no (by rw [h]; exact V.zero_mem)
  obtain ⟨l, l0, hl⟩ := largest V x0
  have lV : x l ∉ V := fun h => no (by
    have := V.mul_mem _ _ (hl i) h
    rwa [div_mul_cancel₀ _ l0] at this)
  let t : V := ⟨(x l)⁻¹, (V.mem_or_inv_mem (x l)).resolve_left lV⟩
  have t0 : res t = 0 := (res_zero V).mpr (ValuationSubring.coe_mem_nonunits_iff.mp
    (V.mem_nonunits_iff_or.mpr (.inr (by simpa [t] using lV))))
  let w (i : Fin r) : V := ⟨x i / x l, hl i⟩
  have xw : x = fun i => x l * V.subtype (w i) := funext fun i => by
    change x i = x l * (x i / x l); field_simp
  have ht : x l * V.subtype t = 1 := mul_inv_cancel₀ l0
  have lead (Q : MvPolynomial (Fin r) K) (dQ : Q.totalDegree ≤ D) : ∃ e : V,
      MvPolynomial.eval₂ K.subtype x Q = x l^D * V.subtype (MvPolynomial.eval₂ (incl V hK) w
        (MvPolynomial.homogeneousComponent D Q) + t * e) := by
    obtain ⟨e, he⟩ := leading_part (incl V hK) V.subtype Q dQ w t
    refine ⟨e, ?_⟩
    rw [← he (x l) ht, ← xw]; rfl
  have sinj : Function.Injective V.subtype := Subtype.val_injective
  choose eM hM using fun j => lead (M j) (dM j)
  have key := inf (fun i => res (w i)) fun a => by
    obtain ⟨e, he⟩ := lead (P a) (dP a)
    have := hx a
    rw [he] at this
    simp only [hM] at this
    have h2 : V.subtype (MvPolynomial.eval₂ (incl V hK) w (MvPolynomial.homogeneousComponent D (P a)) + t * e) =
        V.subtype (∑ j, c a j * (MvPolynomial.eval₂ (incl V hK) w
          (MvPolynomial.homogeneousComponent D (M j)) + t * eM j)) := by
      refine mul_left_cancel₀ (pow_ne_zero D l0) (this.trans ?_)
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; change (c a j : ℝ) * _ = _ * ((c a j : ℝ) * _); ring
    have h3 := congrArg (res) (sinj h2)
    simp only [map_add, map_mul, t0, zero_mul, add_zero, map_sum, hc, Finset.sum_const_zero] at h3
    rw [← bar_eval]; exact h3
  have := congrFun key l
  have w1 : w l = 1 := Subtype.ext (div_self l0)
  simp only [w1, map_one, Pi.zero_apply] at this
  exact one_ne_zero this

omit hc in
theorem down {u : Fin r → V} {a : I}
    (hx : MvPolynomial.eval₂ K.subtype (fun i => (u i : ℝ)) (P a) =
      ∑ j, (c a j : ℝ) * MvPolynomial.eval₂ K.subtype (fun i => (u i : ℝ)) (M j)) :
    MvPolynomial.eval₂ (incl V hK) u (P a) = ∑ j, c a j * MvPolynomial.eval₂ (incl V hK) u (M j) := by
  refine Subtype.val_injective ?_
  change V.subtype _ = V.subtype _
  rw [map_sum]
  simp only [map_mul]
  exact (real_eval V hK _ _).trans (hx.trans (Finset.sum_congr rfl fun j _ =>
    congrArg _ (real_eval V hK _ _).symm))

/-- Integral common zeros reduce to common zeros. -/
theorem reduces {u : Fin r → V}
    (hx : ∀ a, MvPolynomial.eval₂ K.subtype (fun i => (u i : ℝ)) (P a) =
      ∑ j, (c a j : ℝ) * MvPolynomial.eval₂ K.subtype (fun i => (u i : ℝ)) (M j)) (a : I) :
    MvPolynomial.eval₂ (bar V hK) (fun i => res (u i)) (P a) = 0 := by
  rw [← bar_eval, down V hK (hx a)]
  simp [hc]

/-- Only one common zero reduces to a simple zero. -/
theorem only_one {u u' : Fin r → V} {y : Fin r → K} (hu : ∀ i, res (u i) = bar V hK (y i))
    (hu' : ∀ i, res (u' i) = bar V hK (y i)) (f : Fin r → I)
    (grad : (Matrix.det fun i l => MvPolynomial.eval y (MvPolynomial.pderiv l (P (f i)))) ≠ 0)
    (hx : ∀ a, MvPolynomial.eval₂ K.subtype (fun i => (u i : ℝ)) (P a) =
      ∑ j, (c a j : ℝ) * MvPolynomial.eval₂ K.subtype (fun i => (u i : ℝ)) (M j))
    (hx' : ∀ a, MvPolynomial.eval₂ K.subtype (fun i => (u' i : ℝ)) (P a) =
      ∑ j, (c a j : ℝ) * MvPolynomial.eval₂ K.subtype (fun i => (u' i : ℝ)) (M j)) : u = u' := by
  by_contra ne
  let δ (i : Fin r) : ℝ := (u i : ℝ) - u' i
  have δ0 : δ ≠ 0 := fun h => ne (funext fun i => Subtype.ext (sub_eq_zero.mp (congrFun h i)))
  obtain ⟨l, l0, hl⟩ := largest V δ0
  let t : V := u l - u' l
  have t0 : t ≠ 0 := fun h => l0 (congrArg Subtype.val h)
  have rt : res t = 0 := by simp only [t, map_sub, hu, hu', sub_self]
  let w (i : Fin r) : V := ⟨δ i / δ l, hl i⟩
  have e : u = fun i => u' i + t * w i := funext fun i => Subtype.ext (by
    change (u i : ℝ) = u' i + δ l * (δ i / δ l)
    field_simp
    simp [δ])
  have key (a : I) : ∑ i, res (w i) * bar V hK (MvPolynomial.eval y (MvPolynomial.pderiv i (P a))) = 0 := by
    have d1 := down V hK (hx a)
    have d2 := down V hK (hx' a)
    obtain ⟨e1, h1⟩ := taylor (incl V hK) (P a) u' w t
    choose e2 h2 using fun j => taylor (incl V hK) (M j) u' w t
    rw [e, h1] at d1
    simp only [h2] at d1
    have h3 : t * (∑ i, w i * MvPolynomial.eval₂ (incl V hK) u' (MvPolynomial.pderiv i (P a)) + t * e1) =
        t * ∑ j, c a j * (∑ i, w i * MvPolynomial.eval₂ (incl V hK) u' (MvPolynomial.pderiv i (M j)) + t * e2 j) := by
      have : ∑ j, c a j * (MvPolynomial.eval₂ (incl V hK) u' (M j) +
          t * ∑ i, w i * MvPolynomial.eval₂ (incl V hK) u' (MvPolynomial.pderiv i (M j)) + t^2 * e2 j) =
          ∑ j, c a j * MvPolynomial.eval₂ (incl V hK) u' (M j) +
          t * ∑ j, c a j * (∑ i, w i * MvPolynomial.eval₂ (incl V hK) u' (MvPolynomial.pderiv i (M j)) + t * e2 j) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, d2] at d1
      linear_combination d1
    have h4 := congrArg (res) (mul_left_cancel₀ t0 h3)
    simp only [map_add, map_mul, rt, zero_mul, add_zero, map_sum, hc, Finset.sum_const_zero] at h4
    rw [← h4]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bar_eval, funext hu', bar_point]
  let N : Matrix (Fin r) (Fin r) K := fun i l => MvPolynomial.eval y (MvPolynomial.pderiv l (P (f i)))
  have dN : ((bar V hK).mapMatrix N).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact fun h => grad ((map_eq_zero _).mp h)
  refine dN (Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun i => res (w i), fun h => ?_, funext fun i => ?_⟩)
  · have := congrFun h l
    have w1 : w l = 1 := Subtype.ext (div_self l0)
    simp only [w1, map_one, Pi.zero_apply] at this
    exact one_ne_zero this
  · rw [Pi.zero_apply, ← key (f i)]
    change ∑ l, bar V hK (N i l) * res (w l) = _
    exact Finset.sum_congr rfl fun l _ => mul_comm (bar V hK (N i l)) (res (w l))

end FiniteMath.LostBoth
