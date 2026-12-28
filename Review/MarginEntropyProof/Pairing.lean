module

public import FiniteMath.Corank.Bilinear

@[expose] public section

/-! # Pairs of words whose product lands in a small set

Paper 8, Section 11.1, "One pairing" and "Combining the bounds". -/

open Finset Matrix
open scoped BigOperators ComplexConjugate

noncomputable section
namespace MarginEntropy

section Biased
variable {A G : Type*} [Fintype A] [AddCommGroup G] [Fintype G]

/-- If values in S occur more often than twice their share, a nontrivial character is biased. -/
lemma exists_biased [Nonempty A] [DecidableEq G] (f : A → G) (S : Finset G) (hS : S.Nonempty) {θ : ℝ}
    (hθ : 0 < θ) (h : θ < 𝔼 a, if f a ∈ S then (1 : ℝ) else 0)
    (hq : (S.card : ℝ) / Fintype.card G ≤ θ / 2) :
    ∃ ψ : AddChar G ℂ, ψ ≠ 0 ∧ θ / (2 * S.card) ≤ ‖𝔼 a, ψ (f a)‖ := by
  classical
  have s0 : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  set ρ := θ / (2 * S.card) with hρ
  have ρ0 : 0 < ρ := by positivity
  by_contra! hneg
  have havg : (𝔼 ψ : AddChar G ℂ, ‖𝔼 a, ψ (f a)‖) ≤ 1 / (Fintype.card G : ℝ) + ρ := by
    calc
      _ ≤ 𝔼 ψ : AddChar G ℂ, ((if ψ = 0 then (1 : ℝ) else 0) + ρ) := by
        refine expect_le_expect fun ψ _ => ?_
        by_cases hp : ψ = 0
        · rw [hp, ite_eq_left rfl]
          simp [ρ0.le]
        · rw [ite_eq_right hp, zero_add]
          exact (hneg ψ hp).le
      _ = _ := by
        rw [expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card]
        simp
  have : (𝔼 a, if f a ∈ S then (1 : ℝ) else 0) ≤ S.card * (1 / (Fintype.card G : ℝ) + ρ) := by
    calc _ = 𝔼 a, ∑ s ∈ S, (if f a = s then (1 : ℝ) else 0) := by
          refine expect_congr rfl fun a _ => ?_
          rw [sum_ite_eq]
      _ = ∑ s ∈ S, 𝔼 a, (if f a = s then (1 : ℝ) else 0) := expect_sum_comm _ _ _
      _ ≤ ∑ s ∈ S, (1 / (Fintype.card G : ℝ) + ρ) :=
          sum_le_sum fun s _ => (BinaryBilinear.atom_le f s).trans havg
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have e : S.card * (1 / (Fintype.card G : ℝ) + ρ) = S.card / Fintype.card G + θ / 2 := by
    rw [hρ]; field_simp
  linarith

end Biased

section Field
variable {F : Type*} [Field F] [Fintype F] {t : ℕ}

/-- The character of a dot product. -/
def dotChar (ψ : AddChar F ℂ) : (Fin t → F) →+ AddChar (Fin t → F) ℂ where
  toFun u :=
    { toFun := fun v => ψ (u ⬝ᵥ v)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun v w => by rw [dotProduct_add, ψ.map_add_eq_mul] }
  map_zero' := by ext v; simp
  map_add' u v := by ext w; simp [add_dotProduct, AddChar.map_add_eq_mul]

lemma dotChar_bijective (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) :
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

/-- A nontrivial character and an invertible matrix give a perfect pairing. -/
def matrixPairing (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) (V : Matrix (Fin t) (Fin t) F) (hV : IsUnit V.det) :
    (Fin t → F) ≃+ AddChar (Fin t → F) ℂ :=
  let T : (Fin t → F) →+ (Fin t → F) :=
    { toFun := fun y => y ᵥ* V
      map_zero' := by simp
      map_add' := add_vecMul V }
  let hT : Function.Bijective T :=
    (Fintype.bijective_iff_injective_and_card T).2
      ⟨vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 hV), rfl⟩
  AddEquiv.ofBijective ((dotChar ψ).comp T) ((dotChar_bijective ψ hψ).comp hT)

lemma moment_eq {B : Type*} {ψ : AddChar F ℂ} (hψ : ψ ≠ 0) (k : ℕ)
    (D : Finset B) (x : B → Fin t → F) :
    BinaryBilinear.moment (fun d : D => x d.1) k =
      ∑ ξ : Fin t → F, ‖𝔼 d ∈ D, ψ (∑ i, ξ i * x d i)‖ ^ (2 * k) := by
  symm
  refine Fintype.sum_bijective (dotChar ψ) (dotChar_bijective ψ hψ) _ _ fun ξ => ?_
  change _ = ‖𝔼 d : D, ψ (∑ i, ξ i * x d.1 i)‖ ^ (2 * k)
  have heq (f : B → ℂ) : (𝔼 x : D, f x.val) = 𝔼 x ∈ D, f x := by
    rw [Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, sum_coe_sort, Fintype.card_coe]
  rw [heq (fun d => ψ (∑ i, ξ i * x d i))]

/-- The bias of the pairing is at most the product of the two Fourier moments. -/
theorem combine [DecidableEq F] {B : Type*} {ψ : AddChar F ℂ} (hψ : ψ ≠ 0) {k : ℕ} (V : Matrix (Fin t) (Fin t) F)
    (hV : IsUnit V.det) (X Y : Finset B) (hX : X.Nonempty) (hY : Y.Nonempty) (x : B → Fin t → F)
    (S : Finset F) (hS : S.Nonempty) {θ : ℝ} (hθ : 0 < θ) (hq : (S.card : ℝ) / Fintype.card F ≤ θ / 2)
    (h : θ * X.card * Y.card < ∑ b ∈ Y, ∑ a ∈ X, if x b ᵥ* V ⬝ᵥ x a ∈ S then (1 : ℝ) else 0)
    {MX MY : ℝ} (hMX : ∑ ξ : Fin t → F, ‖𝔼 d ∈ X, ψ (∑ i, ξ i * x d i)‖ ^ (2 * k) ≤ Fintype.card F ^ t * MX)
    (hMY : ∑ ξ : Fin t → F, ‖𝔼 d ∈ Y, ψ (∑ i, ξ i * x d i)‖ ^ (2 * k) ≤ Fintype.card F ^ t * MY) :
    (θ / (2 * S.card)) ^ (4 * k ^ 2) ≤ Fintype.card F ^ t * (MY * MX) := by
  have x0 : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have y0 : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
  have _ : Nonempty X := nonempty_coe_sort.mpr hX
  have _ : Nonempty Y := nonempty_coe_sort.mpr hY
  let f (a : Y × X) : F := x a.1.val ᵥ* V ⬝ᵥ x a.2.val
  have hf : θ < 𝔼 a, if f a ∈ S then (1 : ℝ) else 0 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_coe, Nat.cast_mul, lt_div_iff₀ (by positivity)]
    have e1 : ∀ b : B, ∑ a : X, (if x b ᵥ* V ⬝ᵥ x a.1 ∈ S then (1 : ℝ) else 0) =
        ∑ a ∈ X, if x b ᵥ* V ⬝ᵥ x a ∈ S then (1 : ℝ) else 0 := fun b =>
      sum_coe_sort X (fun a => if x b ᵥ* V ⬝ᵥ x a ∈ S then (1 : ℝ) else 0)
    have e2 := sum_coe_sort Y (fun b => ∑ a ∈ X, if x b ᵥ* V ⬝ᵥ x a ∈ S then (1 : ℝ) else 0)
    simp only [f, e1]
    rw [e2]; linarith
  obtain ⟨χ, hχ, hb⟩ := exists_biased f S hS hθ hf hq
  rw [← univ_product_univ, expect_product, expect_comm] at hb
  let T := matrixPairing χ hχ V hV
  have hbias : θ / (2 * S.card) ≤ ‖𝔼 a : X, 𝔼 b : Y, T (x b.1) (x a.1)‖ := hb
  have c0 : (0 : ℝ) < (Fintype.card F : ℝ) ^ t := by have := Fintype.card_pos (α := F); positivity
  have hmain := (pow_le_pow_left₀ (by positivity) hbias (4 * k ^ 2)).trans
    (BinaryBilinear.two_sided (fun a : X => x a.1) (fun b : Y => x b.1) T k)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, moment_eq hψ, moment_eq hψ] at hmain
  refine hmain.trans ?_
  have m1 : (∑ ξ : Fin t → F, ‖𝔼 d ∈ Y, ψ (∑ i, ξ i * x d i)‖ ^ (2 * k)) / (Fintype.card F : ℝ) ^ t ≤ MY := by
    rw [div_le_iff₀ c0]; exact hMY.trans_eq (mul_comm _ _)
  have m0 : 0 ≤ MY := le_trans (by positivity) m1
  calc _ ≤ MY * (Fintype.card F ^ t * MX) := mul_le_mul m1 hMX (sum_nonneg fun _ _ => by positivity) m0
    _ = _ := by ring

end Field
end MarginEntropy
