module

public import Review.SymmGridProof.Table
public import Review.SymmWeightProof.Dense

@[expose] public section

/-! # Weighted incidence over a finite pool in a number field -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmGrid
open Finset Matrix FiniteMath.SymmCount
open FiniteMath.SymmWeight (mass mass_nonneg mass_mono when uniform_pair loss loss_nonneg)
open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K] {l : ℕ} {b : Module.Basis (Fin l) ℚ K} {Γ : Pool K}

/-- The loss on each side: classes of almost constant weight and the exact rectangle. -/
def lossK (q : ℕ) (β B η : ℝ) (s : ℕ) : ℝ := (q:ℝ)^2 * loss β B η s

theorem lossK_nonneg {q : ℕ} {β B η : ℝ} {s : ℕ} (h : 0 < η) : 0 ≤ lossK q β B η s :=
  mul_nonneg (sq_nonneg _) (loss_nonneg h)

/-- One value of the pool on a rectangle. -/
theorem pair_rect {β A B η : ℝ} {s : ℕ} (hR : RectK b β A B Γ.size s) (hη : (s:ℝ)^(-β) ≤ η)
    {W : Type} [Fintype W] (F : Matrix W W K) (hfine : ∀ γ, Fine b A s (F - Matrix.of fun _ _ => Γ.val γ))
    (S T : Finset W) (hS : S.Nonempty) (hT : T.Nonempty)
    (hd : η * (S.card * T.card) ≤ (((S ×ˢ T).filter fun q => ∃ γ, F q.1 q.2 = Γ.val γ).card : ℝ)) :
    ∃ X' ⊆ S, ∃ Y' ⊆ T, X'.Nonempty ∧ Y'.Nonempty ∧
      (S.card : ℝ) ≤ (2:ℝ)^(B * (s:ℝ)^(1-β)) * X'.card ∧
      (T.card : ℝ) ≤ (2:ℝ)^(B * (s:ℝ)^(1-β)) * Y'.card ∧ ∃ v : K, ∀ x ∈ X', ∀ y ∈ Y', F x y = v := by
  have z0 : (0:ℝ) < Γ.size := by exact_mod_cast Γ.size_pos
  obtain ⟨γ, hdv⟩ : ∃ γ, η/Γ.size * (S.card * T.card) ≤ (((S ×ˢ T).filter fun q => F q.1 q.2 = Γ.val γ).card : ℝ) := by
    by_contra hcon
    push Not at hcon
    have h1 : (((S ×ˢ T).filter fun q => ∃ γ, F q.1 q.2 = Γ.val γ).card : ℝ) ≤
        ∑ γ : Γ.Sym, (((S ×ˢ T).filter fun q => F q.1 q.2 = Γ.val γ).card : ℝ) := by
      rw [← Nat.cast_sum]
      refine Nat.cast_le.2 (le_trans (card_le_card fun q hq => ?_) card_biUnion_le)
      obtain ⟨hq, γ, h⟩ := mem_filter.1 hq
      exact mem_biUnion.2 ⟨γ, mem_univ _, mem_filter.2 ⟨hq, h⟩⟩
    have h2 : ∑ γ : Γ.Sym, (((S ×ˢ T).filter fun q => F q.1 q.2 = Γ.val γ).card : ℝ) <
        ∑ _γ : Γ.Sym, η/Γ.size * (S.card * T.card) :=
      sum_lt_sum_of_nonempty ⟨Γ.zero, mem_univ _⟩ fun γ _ => hcon γ
    rw [sum_const, card_univ, nsmul_eq_mul] at h2
    have h3 : (Fintype.card Γ.Sym : ℝ) * (η/Γ.size * (S.card * T.card)) = η * (S.card * T.card) := by
      change (Γ.size:ℝ) * _ = _; field_simp
    linarith
  have iS : Nonempty S := hS.to_subtype
  have iT : Nonempty T := hT.to_subtype
  let C : Matrix S T K := (F - Matrix.of fun _ _ => Γ.val γ).submatrix Subtype.val Subtype.val
  have hC : ∀ x y, C x y = F x.1 y.1 - Γ.val γ := fun _ _ => rfl
  let E : Finset (S × T) := univ.filter fun q => C q.1 q.2 = 0
  have cE : ((S ×ˢ T).filter fun q => F q.1 q.2 = Γ.val γ).card ≤ E.card := by
    refine card_le_card_of_surjOn (fun q : S × T => (q.1.1, q.2.1)) ?_
    rintro ⟨x, y⟩ hq
    obtain ⟨hq, h⟩ := mem_filter.1 (mem_coe.1 hq)
    obtain ⟨hx, hy⟩ := mem_product.1 hq
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), mem_coe.2 (mem_filter.2 ⟨mem_univ _, by rw [hC]; exact sub_eq_zero.2 h⟩), rfl⟩
  obtain ⟨X', Y', nX, nY, hz, uX, uY⟩ := hR S T C ((hfine γ).submatrix _ _) E
    (fun q hq => (mem_filter.1 hq).2) (η/Γ.size) (by gcongr)
    (by rw [Fintype.card_coe, Fintype.card_coe]; exact hdv.trans (Nat.cast_le.2 cE))
  rw [Fintype.card_coe] at uX uY
  refine ⟨X'.map (Function.Embedding.subtype _), ?_, Y'.map (Function.Embedding.subtype _), ?_,
    nX.map, nY.map, by rwa [card_map], by rwa [card_map], Γ.val γ, ?_⟩
  · intro x hx; obtain ⟨x, _, rfl⟩ := mem_map.1 hx; exact x.2
  · intro x hx; obtain ⟨x, _, rfl⟩ := mem_map.1 hx; exact x.2
  · intro x hx y hy
    obtain ⟨x, hx', rfl⟩ := mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := mem_map.1 hy
    have := hz x hx' y hy'
    rw [hC] at this
    exact sub_eq_zero.1 this

theorem rect_mass {β A B η : ℝ} {s q : ℕ} (hs : 1 ≤ s) (hq : 1 ≤ q) (hR : RectK b β A B Γ.size s) (h0 : 0 < η)
    (hη : (s:ℝ)^(-β) ≤ η/16)
    {W : Type} [Fintype W] (F : Matrix W W K) (hfine : ∀ γ, Fine b A s (F - Matrix.of fun _ _ => Γ.val γ))
    {w₁ w₂ : W → ℝ} (p1 : ∀ x, 0 ≤ w₁ x) (q1 : ∀ x, w₁ x ≤ 1) (p2 : ∀ x, 0 ≤ w₂ x)
    (q2 : ∀ x, w₂ x ≤ 1) (S T : Finset W) (cS : S.card ≤ 2^(q*s)) (cT : T.card ≤ 2^(q*s))
    (hS : (4:ℝ)⁻¹^(q*s) ≤ η/8 * mass w₁ S) (hT : (4:ℝ)⁻¹^(q*s) ≤ η/8 * mass w₂ T)
    (hd : η * (mass w₁ S * mass w₂ T) ≤
      ∑ q ∈ S ×ˢ T, when (∃ γ, F q.1 q.2 = Γ.val γ) (w₁ q.1 * w₂ q.2)) :
    ∃ X' ⊆ S, ∃ Y' ⊆ T, X'.Nonempty ∧ Y'.Nonempty ∧
      mass w₁ S ≤ lossK q β B η s * mass w₁ X' ∧ mass w₂ T ≤ lossK q β B η s * mass w₂ Y' ∧
      (∃ u : ℝ, 0 < u ∧ ∀ x ∈ X', u ≤ w₁ x ∧ w₁ x ≤ 2*u) ∧
      (∃ u : ℝ, 0 < u ∧ ∀ x ∈ Y', u ≤ w₂ x ∧ w₂ x ≤ 2*u) ∧
      ∃ v : K, ∀ x ∈ X', ∀ y ∈ Y', F x y = v := by
  obtain ⟨S', hS', T', hT', u, v, u0, v0, hu, hv, nS, nT, mS, mT, dens⟩ :=
    uniform_pair p1 q1 p2 q2 S T (fun x y => ∃ γ, F x y = Γ.val γ) (Nat.mul_pos hq hs) cS cT h0 hS hT hd
  obtain ⟨X', hX, Y', hY, nX, nY, lX, lY, z, hz⟩ := pair_rect (η := η/16) hR hη F hfine S' T' nS nT
    (dens.trans (le_of_eq (by congr)))
  have back : ∀ {w : W → ℝ} {V V' X : Finset W} {u : ℝ}, 0 < u → (∀ x ∈ V', u ≤ w x ∧ w x ≤ 2*u) →
      X ⊆ V' → mass w V ≤ 36*((q*s : ℕ):ℝ)^2/η * mass w V' →
      (V'.card : ℝ) ≤ (2:ℝ)^(B * (s:ℝ)^(1-β)) * X.card → mass w V ≤ lossK q β B η s * mass w X := by
    intro w V V' X u u0 hu hX h1 h2
    have a1 : mass w V' ≤ 2*u*V'.card := by
      calc mass w V' ≤ ∑ _x ∈ V', 2*u := sum_le_sum fun x hx => (hu x hx).2
        _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
    have a2 : u*X.card ≤ mass w X := by
      calc u*X.card = ∑ _x ∈ X, u := by rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := sum_le_sum fun x hx => (hu x (hX hx)).1
    calc mass w V ≤ 36*((q*s : ℕ):ℝ)^2/η * mass w V' := h1
      _ ≤ 36*((q*s : ℕ):ℝ)^2/η * (2*u*((2:ℝ)^(B * (s:ℝ)^(1-β)) * X.card)) := by gcongr; exact a1.trans (by gcongr)
      _ = lossK q β B η s * (u*X.card) := by unfold lossK loss; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left a2 (lossK_nonneg h0)
  exact ⟨X', hX.trans hS', Y', hY.trans hT', nX, nY, back u0 hu hX mS lX, back v0 hv hY mT lY,
    ⟨u, u0, fun x hx => hu x (hX hx)⟩, ⟨v, v0, fun x hx => hv x (hY hx)⟩, z, hz⟩

/-- Constant pairing on a product: the masses multiply to at most `a^b`. -/
theorem orth_mass {κ₁ κ₂ J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] {s : ℕ} {a : ℝ} (a1 : 1 ≤ a)
    (X : Finset κ₁) (Y : Finset κ₂)
    (row : κ₁ → J₁ → K) (col : κ₂ → J₂ → K) (P : Matrix J₁ J₂ K) (Q : Matrix J₂ J₁ K)
    [DecidableEq J₂] (hQ : Q * P = 1)
    (v : K) (h : ∀ x ∈ X, ∀ y ∈ Y, row x ⬝ᵥ P.mulVec (col y) = v)
    (L₁ : (J₁ → K) →ₗ[K] (Fin s → K)) (L₂ : (J₂ → K) →ₗ[K] (Fin s → K))
    (h1 : ∀ x ∈ X, ∀ y ∈ X, L₁ (row x) = L₁ (row y) → x = y)
    (h2 : ∀ x ∈ Y, ∀ y ∈ Y, L₂ (col x) = L₂ (col y) → x = y)
    (b1 : ∀ x ∈ X, ∀ i, ∃ γ, L₁ (row x) i = Γ.val γ)
    (b2 : ∀ x ∈ Y, ∀ i, ∃ γ, L₂ (col x) i = Γ.val γ)
    {v₁ v₂ : Fin s → Γ.Sym → ℝ} (g1 : IsGrid a v₁) (g2 : IsGrid a v₂) {w₁ : κ₁ → ℝ} {w₂ : κ₂ → ℝ}
    (p2 : ∀ x, 0 ≤ w₂ x)
    (c1 : ∀ x ∈ X, w₁ x ≤ wgt v₁ fun i => Γ.symOf (L₁ (row x) i))
    (c2 : ∀ x ∈ Y, w₂ x ≤ wgt v₂ fun i => Γ.symOf (L₂ (col x) i)) :
    mass w₁ X * mass w₂ Y ≤ a ^ Fintype.card J₁ := by
  let M₁ : Matrix (X × X) J₁ K := Matrix.of fun q => row q.1.1 - row q.2.1
  let M₂ : Matrix (Y × Y) J₂ K := Matrix.of fun q => col q.1.1 - col q.2.1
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
  have side : ∀ {c J : Type} [Fintype J] (Z : Finset c) (g : c → J → K)
      (L : (J → K) →ₗ[K] (Fin s → K)), (∀ x ∈ Z, ∀ y ∈ Z, L (g x) = L (g y) → x = y) →
      (∀ x ∈ Z, ∀ i, ∃ γ, L (g x) i = Γ.val γ) →
      ∀ {u : Fin s → Γ.Sym → ℝ} (_ : IsGrid a u) {w : c → ℝ},
      (∀ x ∈ Z, w x ≤ wgt u fun i => Γ.symOf (L (g x) i)) →
      mass w Z ≤ a ^ (Matrix.of fun q : Z × Z => g q.1.1 - g q.2.1).rank := by
    intro c J _ Z g L i1 i2 u hu w hw
    let N : Matrix (Z × Z) J K := Matrix.of fun q => g q.1.1 - g q.2.1
    refine (affine_mass a1 ((Submodule.span K (Set.range N.row)).map L) Z (fun x => L (g x)) i1 i2 ?_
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
theorem pair_mass {β A B η a : ℝ} {s q : ℕ} (hs : 1 ≤ s) (hq : 1 ≤ q) (hR : RectK b β A B Γ.size s) (h0 : 0 < η)
    (hη : (s:ℝ)^(-β) ≤ η/16) (a1 : 1 ≤ a)
    {W J₁ J₂ : Type} [Fintype W] [Fintype J₁] [Fintype J₂] [DecidableEq J₂]
    (row : W → J₁ → K) (col : W → J₂ → K) (P : Matrix J₁ J₂ K) (Q : Matrix J₂ J₁ K) (hQ : Q * P = 1)
    (L₁ : (J₁ → K) →ₗ[K] (Fin s → K)) (L₂ : (J₂ → K) →ₗ[K] (Fin s → K))
    (h1 : ∀ x y, L₁ (row x) = L₁ (row y) → x = y) (h2 : ∀ x y, L₂ (col x) = L₂ (col y) → x = y)
    (b1 : ∀ x i, ∃ γ, L₁ (row x) i = Γ.val γ) (b2 : ∀ x i, ∃ γ, L₂ (col x) i = Γ.val γ)
    (F : Matrix W W K) (hF : ∀ x y, F x y = row x ⬝ᵥ P.mulVec (col y))
    (hfine : ∀ γ, Fine b A s (F - Matrix.of fun _ _ => Γ.val γ))
    {v₁ v₂ : Fin s → Γ.Sym → ℝ} (g1 : IsGrid a v₁) (g2 : IsGrid a v₂)
    {w₁ w₂ : W → ℝ} (p1 : ∀ x, 0 ≤ w₁ x) (q1 : ∀ x, w₁ x ≤ 1) (p2 : ∀ x, 0 ≤ w₂ x)
    (q2 : ∀ x, w₂ x ≤ 1)
    (c1 : ∀ x, w₁ x ≤ wgt v₁ fun i => Γ.symOf (L₁ (row x) i))
    (c2 : ∀ x, w₂ x ≤ wgt v₂ fun i => Γ.symOf (L₂ (col x) i))
    (S T : Finset W) (cS : S.card ≤ 2^(q*s)) (cT : T.card ≤ 2^(q*s))
    (hS : (4:ℝ)⁻¹^(q*s) ≤ η/8 * mass w₁ S) (hT : (4:ℝ)⁻¹^(q*s) ≤ η/8 * mass w₂ T)
    (hd : η * (mass w₁ S * mass w₂ T) ≤
      ∑ q ∈ S ×ˢ T, when (∃ γ, F q.1 q.2 = Γ.val γ) (w₁ q.1 * w₂ q.2)) :
    mass w₁ S * mass w₂ T ≤ lossK q β B η s ^ 2 * a ^ Fintype.card J₁ := by
  obtain ⟨X, -, Y, -, -, -, mX, mY, -, -, v, hv⟩ := rect_mass hs hq hR h0 hη F hfine p1 q1 p2 q2
    S T cS cT hS hT hd
  have o := orth_mass a1 X Y row col P Q hQ v (fun x hx y hy => by rw [← hF]; exact hv x hx y hy)
    L₁ L₂ (fun x _ y _ => h1 x y) (fun x _ y _ => h2 x y) (fun x _ => b1 x) (fun x _ => b2 x) g1 g2
    p2 (fun x _ => c1 x) (fun x _ => c2 x)
  have l0 := lossK_nonneg (q := q) (β := β) (B := B) (s := s) h0
  calc mass w₁ S * mass w₂ T ≤ (lossK q β B η s * mass w₁ X) * (lossK q β B η s * mass w₂ Y) :=
        mul_le_mul mX mY (mass_nonneg p2 _) (mul_nonneg l0 (mass_nonneg p1 _))
    _ = lossK q β B η s ^ 2 * (mass w₁ X * mass w₂ Y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left o (sq_nonneg _)

end FiniteMath.SymmGrid
