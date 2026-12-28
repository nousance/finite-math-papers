module

public import FiniteMath.Corank.Smooth
public import Mathlib.Analysis.RCLike.Basic

@[expose] public section

/-!
# Fourier decay from overlapping subsets of the positions

A binary sum over many positions is split into a few pieces. For each character one piece
carries its share of the decay, and the other pieces still smooth the sum. The number of pieces
enters only once, so the same positions serve both purposes.
-/

noncomputable section
namespace CorankFast
open Finset Smooth
open scoped BigOperators Classical ComplexConjugate

variable {X Y I G : Type*} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]
  [Fintype G] [AddCommGroup G]

/-- The modulus of one factor of the Fourier transform of a binary sum. -/
def factor (ψ : AddChar G ℂ) (g : G) : ℝ := ‖(1 + ψ g) / 2‖

omit [Fintype G] in
lemma factor_nonneg (ψ : AddChar G ℂ) (g : G) : 0 ≤ factor ψ g := norm_nonneg _

lemma factor_le_one (ψ : AddChar G ℂ) (g : G) : factor ψ g ≤ 1 := by
  unfold factor
  rw [norm_div, div_le_one (by norm_num)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, AddChar.norm_apply]
  norm_num

/-- The Fourier transform of a density is the average of the character. -/
lemma coeff_density (v : X → G) (ψ : AddChar G ℂ) : coeff (density v) ψ = 𝔼 x, ψ (v x) := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h (z : G) : ((density v z : ℝ) : ℂ) * ψ z =
      𝔼 x, (Fintype.card G : ℂ) * (if v x = z then ψ z else 0) := by
    unfold density pr flag
    rw [← mul_expect, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_expect, mul_assoc,
      expect_mul]
    congr 1
    apply expect_congr rfl
    intro x _
    by_cases h : v x = z <;> simp [h]
  unfold coeff
  simp_rw [h]
  rw [expect_comm]
  apply expect_congr rfl
  intro x _
  rw [← mul_expect, Fintype.expect_eq_sum_div_card, Finset.sum_ite_eq, ite_eq_left (mem_univ _),
    mul_div_cancel₀ _ hG]

lemma norm_coeff (v : I → G) (ψ : AddChar G ℂ) :
    ‖coeff (density (binarySum v)) ψ‖ = ∏ i, factor ψ (v i) := by
  rw [coeff_density, binary_spectrum]
  rfl

/-- Parseval for a sum whose density is bounded. -/
lemma spectrum_sum (v : I → G) {U : ℝ} (h : ∀ z, density (binarySum v) z ≤ U) :
    ∑ ψ : AddChar G ℂ, ∏ i, factor ψ (v i) ^ 2 ≤ U := by
  simp_rw [prod_pow, ← norm_coeff]
  rw [parseval]
  exact density_moment _ h

section Restrict
variable (Q : I → Prop)

/-- The entries at the positions satisfying `Q`. -/
def sub (v : I → G) : {i // Q i} → G := fun i => v i.val

omit [Fintype G] [DecidableEq I] in
lemma binarySum_split (v : I → G) (x : Cube I) :
    binarySum v x = binarySum (sub Q v) (fun i => x i.val) +
      binarySum (sub (fun i => ¬ Q i) v) (fun i => x i.val) :=
  (Fintype.sum_subtype_add_sum_subtype Q fun i => (x i).val • v i).symm

omit [AddCommGroup G] [Fintype G] in
lemma pr_equiv (e : X ≃ Y) (p : Y → Prop) : pr (fun x => p (e x)) = pr p :=
  Fintype.expect_equiv e _ _ fun _ => rfl

/-- Adding the remaining positions cannot raise the maximal density. -/
theorem density_le_of_sub (v : I → G) {U : ℝ} (h : ∀ z, density (binarySum (sub Q v)) z ≤ U)
    (z : G) : density (binarySum v) z ≤ U := by
  have he : density (binarySum v) z =
      smear (density (binarySum (sub Q v))) (binarySum (sub (fun i => ¬ Q i) v)) z := by
    rw [smear_density, density, density]
    congr 1
    rw [← pr_equiv (Equiv.piEquivPiSubtypeProd Q fun _ => ZMod 2)]
    simp_rw [binarySum_split Q v]
    rfl
  rw [he]
  exact smear_le _ h z

def subHom : (I → G) →+ ({i // Q i} → G) where
  toFun := sub Q
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Fintype I] [Fintype G] [DecidableEq I] in
lemma subHom_surjective : Function.Surjective (subHom Q : (I → G) →+ _) := by
  intro w
  refine ⟨fun i => if h : Q i then w ⟨i, h⟩ else 0, ?_⟩
  funext i
  change (if h : Q i.val then w ⟨i.val, h⟩ else 0) = w i
  rw [dite_eq_left i.property]

/-- A uniform list restricts to a uniform list. -/
lemma pr_sub (p : ({i // Q i} → G) → Prop) : pr (fun v : I → G => p (sub Q v)) = pr p :=
  pr_onto (subHom Q) (subHom_surjective Q) p

end Restrict

section Pieces
variable {M : ℕ}

/-- The positions outside the piece `j`. -/
def off (c : I → Fin M) (j : Fin M) (i : I) : Prop := c i ≠ j

omit [DecidableEq I] in
/-- One of the pieces carries its share of the decay. -/
theorem pieces_product (c : I → Fin M) (hM : 0 < M) (β : I → ℝ) (h0 : ∀ i, 0 ≤ β i)
    {t : ℝ} (ht : 0 ≤ t) (h : ∏ i, β i ≤ t ^ M) :
    ∏ i, β i ^ 2 ≤ t ^ 2 * ∑ j, ∏ i : {i // off c j i}, β i.val ^ 2 := by
  have hfib : ∏ j, ∏ i : {i // c i = j}, β i.val = ∏ i, β i := Fintype.prod_fiberwise c β
  have hex : ∃ j, ∏ i : {i // c i = j}, β i.val ≤ t := by
    by_contra! hlt
    have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    rcases ht.eq_or_lt with rfl | hpos
    · rw [zero_pow hM.ne'] at h
      have := prod_pos fun j (_ : j ∈ (univ : Finset (Fin M))) => hlt j
      rw [hfib] at this
      linarith
    · have h' : ∏ _j : Fin M, t < ∏ j, ∏ i : {i // c i = j}, β i.val :=
        prod_lt_prod_of_nonempty₀ (fun _ _ => hpos) (fun j _ => hlt j) univ_nonempty
      rw [hfib, prod_const, card_univ, Fintype.card_fin] at h'
      linarith
  obtain ⟨j, hj⟩ := hex
  have he : ∏ i : {i // ¬ c i = j}, β i.val ^ 2 = ∏ i : {i // off c j i}, β i.val ^ 2 := by
    let e : {i // ¬ c i = j} ≃ {i // off c j i} := Equiv.subtypeEquivRight fun _ => Iff.rfl
    exact Fintype.prod_equiv e _ _ fun _ => rfl
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => c i = j) fun i => β i ^ 2, he]
  apply mul_le_mul
  · rw [prod_pow]
    exact pow_le_pow_left₀ (prod_nonneg fun i _ => h0 _) hj 2
  · exact single_le_sum (f := fun j => ∏ i : {i // off c j i}, β i.val ^ 2)
      (fun _ _ => prod_nonneg fun _ _ => sq_nonneg _) (mem_univ j)
  · exact prod_nonneg fun _ _ => sq_nonneg _
  · exact sq_nonneg _

/-- Quadratic mass of the characters in `H`, each with small product over all positions. -/
theorem high_mass (c : I → Fin M) (hM : 0 < M) (v : I → G) (H : Finset (AddChar G ℂ))
    {t U : ℝ} (ht : 0 ≤ t) (hH : ∀ ψ ∈ H, ∏ i, factor ψ (v i) ≤ t ^ M)
    (hU : ∀ j z, density (binarySum (sub (off c j) v)) z ≤ U) :
    ∑ ψ ∈ H, ∏ i, factor ψ (v i) ^ 2 ≤ t ^ 2 * (M * U) := by
  calc
    _ ≤ ∑ ψ ∈ H, t ^ 2 * ∑ j, ∏ i : {i // off c j i}, factor ψ (v i.val) ^ 2 :=
      sum_le_sum fun ψ hψ => pieces_product c hM _ (fun _ => factor_nonneg _ _) ht (hH ψ hψ)
    _ ≤ ∑ ψ, t ^ 2 * ∑ j, ∏ i : {i // off c j i}, factor ψ (v i.val) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => mul_nonneg (sq_nonneg _)
        (sum_nonneg fun _ _ => prod_nonneg fun _ _ => sq_nonneg _)
    _ = t ^ 2 * ∑ j, ∑ ψ, ∏ i : {i // off c j i}, factor ψ (v i.val) ^ 2 := by
      rw [← mul_sum, sum_comm]
    _ ≤ t ^ 2 * ∑ _j : Fin M, U := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
      exact sum_le_sum fun j _ => spectrum_sum (sub (off c j) v) (hU j)
    _ = _ := by simp

end Pieces

section Expansion

/-- The part of the Fourier expansion of `f` with characters in `H`. -/
def partial_ (f : G → ℝ) (H : Finset (AddChar G ℂ)) (z : G) : ℂ :=
  ∑ ψ ∈ H, coeff f ψ * conj (ψ z)

lemma expand (f : G → ℝ) (z : G) : partial_ f univ z = f z := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ = ∑ ψ : AddChar G ℂ, 𝔼 w, (f w : ℂ) * ψ (w - z) := by
      apply sum_congr rfl
      intro ψ _
      rw [coeff, expect_mul]
      apply expect_congr rfl
      intro w _
      rw [AddChar.map_sub_eq_div, div_eq_mul_inv, AddChar.inv_apply_eq_conj, mul_assoc]
    _ = 𝔼 w, (f w : ℂ) * ∑ ψ : AddChar G ℂ, ψ (w - z) := by
      rw [← expect_sum_comm]
      simp_rw [mul_sum]
    _ = _ := by
      simp_rw [AddChar.sum_apply_eq_ite, sub_eq_zero]
      rw [Fintype.expect_eq_sum_div_card]
      simp [hG]

lemma partial_mass (f : G → ℝ) (H : Finset (AddChar G ℂ)) :
    𝔼 z, ‖partial_ f H z‖ ^ 2 = ∑ ψ ∈ H, ‖coeff f ψ‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_expect]
  calc
    _ = 𝔼 z, ∑ ψ ∈ H, ∑ χ ∈ H, coeff f ψ * conj (coeff f χ) * (χ - ψ) z := by
      apply expect_congr rfl
      intro z _
      rw [Complex.ofReal_pow, ← Complex.mul_conj', partial_, map_sum, sum_mul_sum]
      apply sum_congr rfl
      intro ψ _
      apply sum_congr rfl
      intro χ _
      rw [map_mul, Complex.conj_conj, AddChar.sub_apply', ← AddChar.inv_apply_eq_conj,
        div_eq_mul_inv]
      ring
    _ = ∑ ψ ∈ H, ∑ χ ∈ H, coeff f ψ * conj (coeff f χ) * 𝔼 z, (χ - ψ) z := by
      rw [expect_sum_comm]
      apply sum_congr rfl
      intro ψ _
      rw [expect_sum_comm]
      simp_rw [mul_expect]
    _ = _ := by
      apply sum_congr rfl
      intro ψ hψ
      simp_rw [AddChar.expect_eq_ite, sub_eq_zero]
      rw [Finset.sum_eq_single ψ]
      · simp [Complex.mul_conj']
      · intro χ _ hne
        simp [hne]
      · exact fun h => (h hψ).elim

/-- After smearing, each character is multiplied by its own average. -/
lemma smear_partial (f : G → ℝ) (H : Finset (AddChar G ℂ)) (v : X → G) (z : G) :
    𝔼 x, partial_ f H (z - v x) = ∑ ψ ∈ H, coeff f ψ * conj (ψ z) * 𝔼 x, ψ (v x) := by
  simp_rw [partial_, mul_expect]
  rw [expect_sum_comm]
  apply sum_congr rfl
  intro ψ _
  apply expect_congr rfl
  intro x _
  rw [AddChar.map_sub_eq_div, map_div₀, mul_assoc]
  congr 1
  rw [← AddChar.inv_apply_eq_conj, ← AddChar.inv_apply_eq_conj, div_inv_eq_mul]

end Expansion

/-- The characters outside `H` other than the trivial one contribute at most `s`. An excess of
`s + θ` over the mean must then come from `H`, and it survives without the extra sum `p`. -/
theorem excess_from_high [Nonempty X] [Nonempty Y] {f : G → ℝ} (hmean : 𝔼 z, f z = 1)
    (H : Finset (AddChar G ℂ)) (h0 : 0 ∉ H) (v : X → G) (p : Y → G) {s θ : ℝ}
    (hs : ∑ ψ ∈ Hᶜ.erase 0, ‖coeff f ψ‖ * ‖𝔼 x, ψ (v x)‖ * ‖𝔼 y, ψ (p y)‖ ≤ s) (z : G)
    (hz : 1 + s + θ < smear (smear f v) p z) :
    ∃ w, θ < smear (fun g => ‖partial_ f H g‖) v w := by
  let u : X × Y → G := fun x => v x.1 + p x.2
  have hu (ψ : AddChar G ℂ) : 𝔼 x, ψ (u x) = (𝔼 x, ψ (v x)) * 𝔼 y, ψ (p y) := by
    rw [← univ_product_univ, expect_product, Fintype.expect_mul_expect]
    simp only [u, AddChar.map_add_eq_mul]
  have hsm (g : G → ℂ) : 𝔼 x, g (z - u x) = 𝔼 y, 𝔼 x, g (z - p y - v x) := by
    rw [← univ_product_univ, expect_product, expect_comm]
    simp only [u, sub_sub, add_comm]
  have hreal : ((smear (smear f v) p z : ℝ) : ℂ) = 𝔼 x, partial_ f univ (z - u x) := by
    rw [hsm]
    simp only [smear, Complex.ofReal_expect, expand]
  have hc0 : coeff f 0 = 1 := by
    simp only [coeff, AddChar.zero_apply, mul_one, ← Complex.ofReal_expect, hmean,
      Complex.ofReal_one]
  have hsplit : 𝔼 x, partial_ f univ (z - u x) =
      1 + (∑ ψ ∈ Hᶜ.erase 0, coeff f ψ * conj (ψ z) * 𝔼 x, ψ (u x)) +
        𝔼 x, partial_ f H (z - u x) := by
    rw [smear_partial, smear_partial, ← sum_compl_add_sum H,
      ← add_sum_erase _ _ (mem_compl.mpr h0)]
    simp [hc0]
  have hlow : ‖∑ ψ ∈ Hᶜ.erase 0, coeff f ψ * conj (ψ z) * 𝔼 x, ψ (u x)‖ ≤ s := by
    refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) hs)
    apply sum_congr rfl
    intro ψ _
    rw [hu, norm_mul, norm_mul, norm_mul, Complex.norm_conj, AddChar.norm_apply, mul_one, mul_assoc]
  have hhigh : θ < ‖𝔼 x, partial_ f H (z - u x)‖ := by
    have h1 : smear (smear f v) p z = ‖((smear (smear f v) p z : ℝ) : ℂ)‖ ∨
        smear (smear f v) p z ≤ ‖((smear (smear f v) p z : ℝ) : ℂ)‖ := by
      right
      rw [Complex.norm_real]
      exact le_abs_self _
    have h2 : smear (smear f v) p z ≤ 1 + s + ‖𝔼 x, partial_ f H (z - u x)‖ := by
      refine (h1.elim le_of_eq id).trans ?_
      rw [hreal, hsplit]
      refine (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans ?_) _)
      rw [norm_one]
      exact add_le_add_right hlow 1
    linarith
  by_contra! hw
  refine absurd hhigh (not_lt.mpr ?_)
  rw [hsm]
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun y _ => ?_)
  exact (RCLike.norm_expect_le (K := ℂ)).trans (hw _)

end CorankFast
