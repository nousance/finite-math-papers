module

public import Review.SymmWeightProof.Grid
public import Review.SymmCountLevelsProof.Heavy

@[expose] public section

/-! # Weighted incidence: two dense families of words cannot both be heavy -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmWeight
open Finset Matrix FiniteMath.SymmCount
open scoped Classical

/-- The loss on each side: classes of almost constant weight and the exact rectangle. -/
def loss (β B η : ℝ) (s : ℕ) : ℝ := 72*(s:ℝ)^2/η * (2:ℝ)^(B * (s:ℝ)^(1-β))

theorem loss_nonneg {β B η : ℝ} {s : ℕ} (h : 0 < η) : 0 ≤ loss β B η s := by
  unfold loss; positivity

theorem rect_mass {β A B η : ℝ} {s : ℕ} (hs : 1 ≤ s) (hR : RectangleAt β A B s) (h0 : 0 < η)
    (hη : (s:ℝ)^(-β) ≤ η/32)
    {W : Type} [Fintype W] (F : Matrix W W ℚ)
    (hrank : ∀ v : ℚ, v = 0 ∨ v = 1 → ((F - Matrix.of fun _ _ => v).rank : ℝ) ≤ A*s)
    (hheight : ∀ v : ℚ, v = 0 ∨ v = 1 → ∀ (n : ℕ) (I : Fin n → W) (J : Fin n → W),
      height ((F - Matrix.of fun _ _ => v).submatrix I J).det ≤ ((s:ℝ)+2)^(A*s))
    {w₁ w₂ : W → ℝ} (p1 : ∀ x, 0 ≤ w₁ x) (q1 : ∀ x, w₁ x ≤ 1) (p2 : ∀ x, 0 ≤ w₂ x)
    (q2 : ∀ x, w₂ x ≤ 1) (S T : Finset W) (cS : S.card ≤ 2^s) (cT : T.card ≤ 2^s)
    (hS : (4:ℝ)⁻¹^s ≤ η/8 * mass w₁ S) (hT : (4:ℝ)⁻¹^s ≤ η/8 * mass w₂ T)
    (hd : η * (mass w₁ S * mass w₂ T) ≤
      ∑ q ∈ S ×ˢ T, when (F q.1 q.2 = 0 ∨ F q.1 q.2 = 1) (w₁ q.1 * w₂ q.2)) :
    ∃ X' ⊆ S, ∃ Y' ⊆ T, X'.Nonempty ∧ Y'.Nonempty ∧
      mass w₁ S ≤ loss β B η s * mass w₁ X' ∧ mass w₂ T ≤ loss β B η s * mass w₂ Y' ∧
      (∃ u : ℝ, 0 < u ∧ ∀ x ∈ X', u ≤ w₁ x ∧ w₁ x ≤ 2*u) ∧
      (∃ u : ℝ, 0 < u ∧ ∀ x ∈ Y', u ≤ w₂ x ∧ w₂ x ≤ 2*u) ∧
      ∃ v : ℚ, ∀ x ∈ X', ∀ y ∈ Y', F x y = v := by
  obtain ⟨S', hS', T', hT', u, v, u0, v0, hu, hv, nS, nT, mS, mT, dens⟩ :=
    uniform_pair p1 q1 p2 q2 S T (fun x y => F x y = 0 ∨ F x y = 1) hs cS cT h0 hS hT hd
  obtain ⟨X', hX, Y', hY, nX, nY, lX, lY, z, hz⟩ := pair_rect (η := η/8) hR (by linarith) F hrank
    hheight S' T' nS nT ((le_of_eq (by ring)).trans (dens.trans (le_of_eq (by congr))))
  have back : ∀ {w : W → ℝ} {V V' X : Finset W} {u : ℝ}, 0 < u → (∀ x ∈ V', u ≤ w x ∧ w x ≤ 2*u) →
      X ⊆ V' → mass w V ≤ 36*(s:ℝ)^2/η * mass w V' →
      (V'.card : ℝ) ≤ (2:ℝ)^(B * (s:ℝ)^(1-β)) * X.card → mass w V ≤ loss β B η s * mass w X := by
    intro w V V' X u u0 hu hX h1 h2
    have a1 : mass w V' ≤ 2*u*V'.card := by
      calc mass w V' ≤ ∑ _x ∈ V', 2*u := sum_le_sum fun x hx => (hu x hx).2
        _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
    have a2 : u*X.card ≤ mass w X := by
      calc u*X.card = ∑ _x ∈ X, u := by rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := sum_le_sum fun x hx => (hu x (hX hx)).1
    calc mass w V ≤ 36*(s:ℝ)^2/η * mass w V' := h1
      _ ≤ 36*(s:ℝ)^2/η * (2*u*((2:ℝ)^(B * (s:ℝ)^(1-β)) * X.card)) := by gcongr; exact a1.trans (by gcongr)
      _ = 72*(s:ℝ)^2/η * (2:ℝ)^(B * (s:ℝ)^(1-β)) * (u*X.card) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left a2 (loss_nonneg h0)
  exact ⟨X', hX.trans hS', Y', hY.trans hT', nX, nY, back u0 hu hX mS lX, back v0 hv hY mT lY,
    ⟨u, u0, fun x hx => hu x (hX hx)⟩, ⟨v, v0, fun x hx => hv x (hY hx)⟩, z, hz⟩

/-- Constant pairing on a product: the masses multiply to at most `a^b`. -/
theorem orth_mass {κ₁ κ₂ J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] {s : ℕ} {a : ℝ} (a1 : 1 ≤ a)
    (X : Finset κ₁) (Y : Finset κ₂)
    (row : κ₁ → J₁ → ℚ) (col : κ₂ → J₂ → ℚ) (P : Matrix J₁ J₂ ℚ) (Q : Matrix J₂ J₁ ℚ)
    [DecidableEq J₂] (hQ : Q * P = 1)
    (v : ℚ) (h : ∀ x ∈ X, ∀ y ∈ Y, row x ⬝ᵥ P.mulVec (col y) = v)
    (L₁ : (J₁ → ℚ) →ₗ[ℚ] (Fin s → ℚ)) (L₂ : (J₂ → ℚ) →ₗ[ℚ] (Fin s → ℚ))
    (h1 : ∀ x ∈ X, ∀ y ∈ X, L₁ (row x) = L₁ (row y) → x = y)
    (h2 : ∀ x ∈ Y, ∀ y ∈ Y, L₂ (col x) = L₂ (col y) → x = y)
    (b1 : ∀ x ∈ X, ∀ i, L₁ (row x) i = 0 ∨ L₁ (row x) i = 1)
    (b2 : ∀ x ∈ Y, ∀ i, L₂ (col x) i = 0 ∨ L₂ (col x) i = 1)
    {v₁ v₂ : Fin s → Bool → ℝ} (g1 : IsGrid a v₁) (g2 : IsGrid a v₂) {w₁ : κ₁ → ℝ} {w₂ : κ₂ → ℝ}
    (p2 : ∀ x, 0 ≤ w₂ x)
    (c1 : ∀ x ∈ X, w₁ x ≤ wgt v₁ fun i => bitOf (L₁ (row x) i))
    (c2 : ∀ x ∈ Y, w₂ x ≤ wgt v₂ fun i => bitOf (L₂ (col x) i)) :
    mass w₁ X * mass w₂ Y ≤ a ^ Fintype.card J₁ := by
  let M₁ : Matrix (X × X) J₁ ℚ := Matrix.of fun q => row q.1.1 - row q.2.1
  let M₂ : Matrix (Y × Y) J₂ ℚ := Matrix.of fun q => col q.1.1 - col q.2.1
  have z : M₁ * (P * M₂ᵀ) = 0 := by
    ext p q
    have : (M₁ * (P * M₂ᵀ)) p q = (row p.1.1 - row p.2.1) ⬝ᵥ P.mulVec (col q.1.1 - col q.2.1) := rfl
    rw [this, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      h _ p.1.2 _ q.1.2, h _ p.2.2 _ q.1.2, h _ p.1.2 _ q.2.2, h _ p.2.2 _ q.2.2]
    simp
  have r := Matrix.rank_add_rank_le_card_of_mul_eq_zero z
  have r2 : M₂.rank ≤ (P * M₂ᵀ).rank := by
    have := Matrix.rank_mul_le_right Q (P * M₂ᵀ)
    rwa [← Matrix.mul_assoc, hQ, Matrix.one_mul, Matrix.rank_transpose] at this
  have side : ∀ {c J : Type} [Fintype J] (Z : Finset c) (g : c → J → ℚ)
      (L : (J → ℚ) →ₗ[ℚ] (Fin s → ℚ)), (∀ x ∈ Z, ∀ y ∈ Z, L (g x) = L (g y) → x = y) →
      (∀ x ∈ Z, ∀ i, L (g x) i = 0 ∨ L (g x) i = 1) →
      ∀ {u : Fin s → Bool → ℝ} (_ : IsGrid a u) {w : c → ℝ},
      (∀ x ∈ Z, w x ≤ wgt u fun i => bitOf (L (g x) i)) →
      mass w Z ≤ a ^ (Matrix.of fun q : Z × Z => g q.1.1 - g q.2.1).rank := by
    intro c J _ Z g L i1 i2 u hu w hw
    let N : Matrix (Z × Z) J ℚ := Matrix.of fun q => g q.1.1 - g q.2.1
    refine (affine_mass a1 ((Submodule.span ℚ (Set.range N.row)).map L) Z (fun x => L (g x)) i1 i2 ?_
      hu w hw).trans (pow_le_pow_right₀ a1 ?_)
    · intro x hx y hy
      exact ⟨g x - g y, Submodule.subset_span ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩, map_sub L _ _⟩
    · refine (Submodule.finrank_map_le _ _).trans ?_
      rw [Matrix.finrank_span_range_row]
  have a0 : 0 ≤ a := by linarith
  calc mass w₁ X * mass w₂ Y ≤ a ^ M₁.rank * a ^ M₂.rank :=
        mul_le_mul (side X row L₁ h1 b1 g1 c1) (side Y col L₂ h2 b2 g2 c2) (mass_nonneg p2 _)
          (pow_nonneg a0 _)
    _ = a ^ (M₁.rank + M₂.rank) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ a1 (by omega)

/-- Weighted incidence: for two families of accepted weighted density `η`, the product of the
masses is at most `a^b`, up to the loss on each side. -/
theorem pair_mass {β A B η a : ℝ} {s : ℕ} (hs : 1 ≤ s) (hR : RectangleAt β A B s) (h0 : 0 < η)
    (hη : (s:ℝ)^(-β) ≤ η/32) (a1 : 1 ≤ a)
    {W J₁ J₂ : Type} [Fintype W] [Fintype J₁] [Fintype J₂] [DecidableEq J₂]
    (row : W → J₁ → ℚ) (col : W → J₂ → ℚ) (P : Matrix J₁ J₂ ℚ) (Q : Matrix J₂ J₁ ℚ) (hQ : Q * P = 1)
    (L₁ : (J₁ → ℚ) →ₗ[ℚ] (Fin s → ℚ)) (L₂ : (J₂ → ℚ) →ₗ[ℚ] (Fin s → ℚ))
    (h1 : ∀ x y, L₁ (row x) = L₁ (row y) → x = y) (h2 : ∀ x y, L₂ (col x) = L₂ (col y) → x = y)
    (b1 : ∀ x i, L₁ (row x) i = 0 ∨ L₁ (row x) i = 1) (b2 : ∀ x i, L₂ (col x) i = 0 ∨ L₂ (col x) i = 1)
    (F : Matrix W W ℚ) (hF : ∀ x y, F x y = row x ⬝ᵥ P.mulVec (col y))
    (hrank : ∀ v : ℚ, v = 0 ∨ v = 1 → ((F - Matrix.of fun _ _ => v).rank : ℝ) ≤ A*s)
    (hheight : ∀ v : ℚ, v = 0 ∨ v = 1 → ∀ (n : ℕ) (I : Fin n → W) (J : Fin n → W),
      height ((F - Matrix.of fun _ _ => v).submatrix I J).det ≤ ((s:ℝ)+2)^(A*s))
    {v₁ v₂ : Fin s → Bool → ℝ} (g1 : IsGrid a v₁) (g2 : IsGrid a v₂)
    {w₁ w₂ : W → ℝ} (p1 : ∀ x, 0 ≤ w₁ x) (q1 : ∀ x, w₁ x ≤ 1) (p2 : ∀ x, 0 ≤ w₂ x)
    (q2 : ∀ x, w₂ x ≤ 1)
    (c1 : ∀ x, w₁ x ≤ wgt v₁ fun i => bitOf (L₁ (row x) i))
    (c2 : ∀ x, w₂ x ≤ wgt v₂ fun i => bitOf (L₂ (col x) i))
    (S T : Finset W) (cS : S.card ≤ 2^s) (cT : T.card ≤ 2^s)
    (hS : (4:ℝ)⁻¹^s ≤ η/8 * mass w₁ S) (hT : (4:ℝ)⁻¹^s ≤ η/8 * mass w₂ T)
    (hd : η * (mass w₁ S * mass w₂ T) ≤
      ∑ q ∈ S ×ˢ T, when (F q.1 q.2 = 0 ∨ F q.1 q.2 = 1) (w₁ q.1 * w₂ q.2)) :
    mass w₁ S * mass w₂ T ≤ loss β B η s ^ 2 * a ^ Fintype.card J₁ := by
  obtain ⟨X, -, Y, -, -, -, mX, mY, -, -, v, hv⟩ := rect_mass hs hR h0 hη F hrank hheight p1 q1 p2 q2
    S T cS cT hS hT hd
  have o := orth_mass a1 X Y row col P Q hQ v (fun x hx y hy => by rw [← hF]; exact hv x hx y hy)
    L₁ L₂ (fun x _ y _ => h1 x y) (fun x _ y _ => h2 x y) (fun x _ => b1 x) (fun x _ => b2 x) g1 g2
    p2 (fun x _ => c1 x) (fun x _ => c2 x)
  have l0 := loss_nonneg (β := β) (B := B) (s := s) h0
  calc mass w₁ S * mass w₂ T ≤ (loss β B η s * mass w₁ X) * (loss β B η s * mass w₂ Y) :=
        mul_le_mul mX mY (mass_nonneg p2 _) (mul_nonneg l0 (mass_nonneg p1 _))
    _ = loss β B η s ^ 2 * (mass w₁ X * mass w₂ Y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left o (sq_nonneg _)

end FiniteMath.SymmWeight
