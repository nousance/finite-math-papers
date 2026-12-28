module

public import Review.SymmCountControlProof.Table

@[expose] public section

/-! # Two dense families of words cannot both be large -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset Matrix
open scoped Classical

/-- The conclusion of the rectangle theorem at one `s`. -/
def RectangleAt (β A B : ℝ) (s : ℕ) : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (C : Matrix X Y ℚ),
      (C.rank : ℝ) ≤ A*s →
      (∀ (n : ℕ) (I : Fin n → X) (J : Fin n → Y), Function.Injective I → Function.Injective J →
        height (C.submatrix I J).det ≤ ((s:ℝ)+2)^(A*s)) →
      ∀ (E : Finset (X × Y)), (∀ q ∈ E, C q.1 q.2 = 0) →
      ∀ δ : ℝ, (s:ℝ)^(-β) ≤ δ → δ * (Fintype.card X * Fintype.card Y) ≤ E.card →
      ∃ (X' : Finset X) (Y' : Finset Y), X'.Nonempty ∧ Y'.Nonempty ∧
        (∀ x ∈ X', ∀ y ∈ Y', C x y = 0) ∧
        δ/2 * (X'.card * Y'.card) ≤ ((E.filter fun q => q.1 ∈ X' ∧ q.2 ∈ Y').card : ℝ) ∧
        Real.logb 2 (Fintype.card X / X'.card) ≤ B * (s:ℝ)^(1-β) ∧
        Real.logb 2 (Fintype.card Y / Y'.card) ≤ B * (s:ℝ)^(1-β)

/-- Constant pairing on a product: the difference directions are orthogonal, so the numbers of
binary words multiply to at most `2^b`. -/
theorem orth_bound {a b J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] {s : ℕ} (X : Finset a) (Y : Finset b)
    (row : a → J₁ → ℚ) (col : b → J₂ → ℚ) (P : Matrix J₁ J₂ ℚ) (Q : Matrix J₂ J₁ ℚ)
    [DecidableEq J₂] (hQ : Q * P = 1)
    (v : ℚ) (h : ∀ x ∈ X, ∀ y ∈ Y, row x ⬝ᵥ P.mulVec (col y) = v)
    (L₁ : (J₁ → ℚ) →ₗ[ℚ] (Fin s → ℚ)) (L₂ : (J₂ → ℚ) →ₗ[ℚ] (Fin s → ℚ))
    (h1 : ∀ x ∈ X, ∀ y ∈ X, L₁ (row x) = L₁ (row y) → x = y)
    (h2 : ∀ x ∈ Y, ∀ y ∈ Y, L₂ (col x) = L₂ (col y) → x = y)
    (b1 : ∀ x ∈ X, ∀ i, L₁ (row x) i = 0 ∨ L₁ (row x) i = 1)
    (b2 : ∀ x ∈ Y, ∀ i, L₂ (col x) i = 0 ∨ L₂ (col x) i = 1) :
    X.card * Y.card ≤ 2 ^ Fintype.card J₁ := by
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
      Z.card ≤ 2 ^ (Matrix.of fun q : Z × Z => g q.1.1 - g q.2.1).rank := by
    intro c J _ Z g L i1 i2
    let N : Matrix (Z × Z) J ℚ := Matrix.of fun q => g q.1.1 - g q.2.1
    refine (binary_le ((Submodule.span ℚ (Set.range N.row)).map L) Z (fun x => L (g x)) i1 i2 ?_).trans
      (Nat.pow_le_pow_right two_pos ?_)
    · intro x hx y hy
      exact ⟨g x - g y, Submodule.subset_span ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩, map_sub L _ _⟩
    · refine (Submodule.finrank_map_le _ _).trans ?_
      rw [Matrix.finrank_span_range_row]
  calc X.card * Y.card ≤ 2 ^ M₁.rank * 2 ^ M₂.rank :=
        Nat.mul_le_mul (side X row L₁ h1 b1) (side Y col L₂ h2 b2)
    _ = 2 ^ (M₁.rank + M₂.rank) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)

theorem pair_bound {β A B η : ℝ} {s : ℕ} (hR : RectangleAt β A B s) (hη : (s:ℝ)^(-β) ≤ η/4)
    {W J₁ J₂ : Type} [Fintype W] [Fintype J₁] [Fintype J₂] [DecidableEq J₂]
    (row : W → J₁ → ℚ) (col : W → J₂ → ℚ) (P : Matrix J₁ J₂ ℚ) (Q : Matrix J₂ J₁ ℚ) (hQ : Q * P = 1)
    (L₁ : (J₁ → ℚ) →ₗ[ℚ] (Fin s → ℚ)) (L₂ : (J₂ → ℚ) →ₗ[ℚ] (Fin s → ℚ))
    (h1 : ∀ x y, L₁ (row x) = L₁ (row y) → x = y) (h2 : ∀ x y, L₂ (col x) = L₂ (col y) → x = y)
    (b1 : ∀ x i, L₁ (row x) i = 0 ∨ L₁ (row x) i = 1) (b2 : ∀ x i, L₂ (col x) i = 0 ∨ L₂ (col x) i = 1)
    (F : Matrix W W ℚ) (hF : ∀ x y, F x y = row x ⬝ᵥ P.mulVec (col y))
    (hrank : ∀ v : ℚ, v = 0 ∨ v = 1 → ((F - Matrix.of fun _ _ => v).rank : ℝ) ≤ A*s)
    (hheight : ∀ v : ℚ, v = 0 ∨ v = 1 → ∀ (n : ℕ) (I : Fin n → W) (J : Fin n → W),
      height ((F - Matrix.of fun _ _ => v).submatrix I J).det ≤ ((s:ℝ)+2)^(A*s))
    (S T : Finset W) (hS : S.Nonempty) (hT : T.Nonempty)
    (hd : η/2 * (S.card * T.card) ≤
      (((S ×ˢ T).filter fun q => F q.1 q.2 = 0 ∨ F q.1 q.2 = 1).card : ℝ)) :
    (S.card : ℝ) * T.card ≤ (2:ℝ)^((Fintype.card J₁ : ℝ) + 2*(B * (s:ℝ)^(1-β))) := by
  obtain ⟨v, hv, hdv⟩ : ∃ v : ℚ, (v = 0 ∨ v = 1) ∧
      η/4 * (S.card * T.card) ≤ (((S ×ˢ T).filter fun q => F q.1 q.2 = v).card : ℝ) := by
    by_contra hcon
    push Not at hcon
    have e0 := hcon 0 (Or.inl rfl)
    have e1 := hcon 1 (Or.inr rfl)
    have : (((S ×ˢ T).filter fun q => F q.1 q.2 = 0 ∨ F q.1 q.2 = 1).card : ℝ) ≤
        ((S ×ˢ T).filter fun q => F q.1 q.2 = 0).card + ((S ×ˢ T).filter fun q => F q.1 q.2 = 1).card := by
      rw [filter_or]; exact_mod_cast card_union_le _ _
    linarith
  have iS : Nonempty S := hS.to_subtype
  have iT : Nonempty T := hT.to_subtype
  let C : Matrix S T ℚ := (F - Matrix.of fun _ _ => v).submatrix Subtype.val Subtype.val
  have hC : ∀ x y, C x y = F x.1 y.1 - v := fun _ _ => rfl
  let E : Finset (S × T) := univ.filter fun q => C q.1 q.2 = 0
  have cE : ((S ×ˢ T).filter fun q => F q.1 q.2 = v).card ≤ E.card := by
    refine card_le_card_of_surjOn (fun q : S × T => (q.1.1, q.2.1)) ?_
    rintro ⟨x, y⟩ hq
    obtain ⟨hq, h⟩ := mem_filter.1 (mem_coe.1 hq)
    obtain ⟨hx, hy⟩ := mem_product.1 hq
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), mem_coe.2 (mem_filter.2 ⟨mem_univ _, by rw [hC]; exact sub_eq_zero.2 h⟩), rfl⟩
  have r1 : C.rank ≤ (F - Matrix.of fun _ _ => v).rank := Matrix.rank_submatrix_le _ _ _
  have r2 : (C.rank : ℝ) ≤ A*s := le_trans (Nat.cast_le.2 r1) (hrank v hv)
  have r3 : ∀ (n : ℕ) (I : Fin n → S) (J : Fin n → T), Function.Injective I → Function.Injective J →
      height (C.submatrix I J).det ≤ ((s:ℝ)+2)^(A*s) := fun n I J _ _ =>
    hheight v hv n (fun i => (I i).1) (fun j => (J j).1)
  have r4 : ∀ q ∈ E, C q.1 q.2 = 0 := fun q hq => (mem_filter.1 hq).2
  have r5 : η/4 * (Fintype.card S * Fintype.card T) ≤ (E.card : ℝ) := by
    rw [Fintype.card_coe, Fintype.card_coe]; exact hdv.trans (Nat.cast_le.2 cE)
  obtain ⟨X', Y', nX, nY, hz, -, lX, lY⟩ := hR S T C r2 r3 E r4 (η/4) hη r5
  rw [Fintype.card_coe] at lX lY
  have hor := orth_bound X' Y' (fun x : S => row x.1) (fun y : T => col y.1) P Q hQ v
    (fun x hx y hy => by have := hz x hx y hy; rw [hC, hF] at this; linarith) L₁ L₂
    (fun x _ y _ h => Subtype.ext (h1 _ _ h)) (fun x _ y _ h => Subtype.ext (h2 _ _ h))
    (fun x _ => b1 _) (fun x _ => b2 _)
  have un : ∀ {n m : ℕ} {t : ℝ}, 0 < n → 0 < m → Real.logb 2 ((n:ℝ)/m) ≤ t → (n:ℝ) ≤ (2:ℝ)^t * m := by
    intro n m t hn hm h
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rwa [Real.logb_le_iff_le_rpow one_lt_two (by positivity), div_le_iff₀ hm'] at h
  have uX := un hS.card_pos nX.card_pos lX
  have uY := un hT.card_pos nY.card_pos lY
  set t := B * (s:ℝ)^(1-β)
  have hor' : (X'.card : ℝ) * Y'.card ≤ (2:ℝ)^(Fintype.card J₁ : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast hor
  calc (S.card : ℝ) * T.card ≤ ((2:ℝ)^t * X'.card) * ((2:ℝ)^t * Y'.card) := by gcongr
    _ = ((2:ℝ)^t * (2:ℝ)^t) * (X'.card * Y'.card) := by ring
    _ ≤ ((2:ℝ)^t * (2:ℝ)^t) * (2:ℝ)^(Fintype.card J₁ : ℝ) := by gcongr
    _ = _ := by rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring

end FiniteMath.SymmCount
