module

public import Review.BallsSignsProof.Final
public import Mathlib.Data.Set.Card

@[expose] public section

/-! From tables of bits to the sign tables of the proof. -/

noncomputable section
namespace BallsSigns
open Finset Matrix
open scoped Classical

abbrev Table (n : ℕ) := Fin n → Fin n → Bool
def difference {n : ℕ} (Y X : Table n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if Y i j then (1 : ℝ) else 0) - if X i j then (1 : ℝ) else 0
def signs {n : ℕ} (X : Table n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => 1 - 2 * if X i j then (1 : ℝ) else 0
def Signs {n : ℕ} (σ : Fin n → ℝ) : Prop := ∀ i, σ i = 1 ∨ σ i = -1
def errors {n : ℕ} (X : Table n) (σ τ : Fin n → ℝ) : Finset (Fin n × Fin n) :=
  {p | signs X p.1 p.2 ≠ σ p.1 * τ p.2}
def Minimizing {n : ℕ} (X : Table n) (σ τ : Fin n → ℝ) : Prop :=
  Signs σ ∧ Signs τ ∧ ∀ σ' τ', Signs σ' → Signs τ' → #(errors X σ τ) ≤ #(errors X σ' τ')
def Fixed {n : ℕ} (X : Table n) (σ τ : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ Z : Matrix (Fin n) (Fin n) ℝ, (∀ i j, D i j = σ i * τ j * Z i j) ∧
    (∀ i j, Z i j = 0 ∨ Z i j = 1) ∧ ∀ p ∈ errors X σ τ, Z p.1 p.2 = 0

variable {n : ℕ}

theorem signs_sgn (X : Table n) (i j : Fin n) : Sgn (signs X i j) := by
  unfold signs; rw [of_apply]; split_ifs
  · right; norm_num
  · left; norm_num

theorem possible (X : Table n) (D : Matrix (Fin n) (Fin n) ℝ) :
    (∃ Y, D = difference Y X) ↔ ∀ i j, D i j = 0 ∨ D i j = signs X i j := by
  constructor
  · rintro ⟨Y, rfl⟩ i j
    simp only [difference, signs, of_apply]
    cases Y i j <;> cases X i j <;> norm_num
  · intro h
    refine ⟨fun i j => if D i j = 0 then X i j else !X i j, ?_⟩
    ext i j
    simp only [difference, of_apply]
    by_cases z : D i j = 0
    · simp [z]
    · have := (h i j).resolve_left z
      simp only [z, if_false]
      rw [this]; simp only [signs, of_apply]
      cases X i j <;> norm_num

theorem errors_dis (X : Table n) (σ τ : Fin n → ℝ) : errors X σ τ = dis (signs X) σ τ := by
  ext p; simp only [errors, dis, mem_filter, mem_univ, true_and, ne_comm]

theorem fixed_iff (X : Table n) {σ τ : Fin n → ℝ} (hσ : Signs σ) (hτ : Signs τ) (D : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j, D i j = 0 ∨ D i j = signs X i j) :
    Fixed X σ τ D ↔ ¬ ∃ i j, D i j ≠ 0 ∧ σ i * τ j ≠ signs X i j := by
  constructor
  · rintro ⟨Z, e, -, z⟩ ⟨i, j, nz, err⟩
    apply nz; rw [e, z (i, j) (mem_filter.mpr ⟨mem_univ _, err.symm⟩), mul_zero]
  · intro c
    push Not at c
    refine ⟨Matrix.of fun i j => σ i * τ j * D i j, fun i j => ?_, fun i j => ?_, fun p hp => ?_⟩
    · have := (Sgn.mul (hσ i) (hτ j)).sq
      rw [of_apply]; linear_combination (-D i j) * this
    · rw [of_apply]
      by_cases z : D i j = 0
      · left; rw [z, mul_zero]
      · right; rw [(h i j).resolve_left z, ← c i j z]; exact (Sgn.mul (hσ i) (hτ j)).sq
    · rw [of_apply]
      have err := (mem_filter.mp hp).2
      by_cases z : D p.1 p.2 = 0
      · rw [z, mul_zero]
      · exact (err (c _ _ z).symm).elim

/-- The exceptional tables of a center. -/
theorem table_count {t : ℕ} (ht : 1 ≤ t) : ∃ C c : ℝ, 0 < c ∧ ∀ (n : ℕ) (X : Table n) (σ τ : Fin n → ℝ),
    Minimizing X σ τ →
    (#{Y : Table n | (difference Y X).rank = t ∧ ¬ Fixed X σ τ (difference Y X)} : ℝ) ≤
      C * (((t : ℝ) + 1) * 2 ^ t) ^ n * Real.exp (-(c * n)) := by
  obtain ⟨C, c, -, c0, h⟩ := one_pattern ht
  refine ⟨C, c, c0, fun n X σ τ ⟨hσ, hτ, least⟩ => ?_⟩
  have key := h n (signs X) (signs_sgn X) σ τ hσ hτ (by
    intro σ' τ' a b; have := least σ' τ' a b; rwa [errors_dis, errors_dis] at this)
  push_cast at key
  rw [mul_assoc]
  refine le_trans ?_ key
  have := card_le_card_of_injOn (s := {Y : Table n | (difference Y X).rank = t ∧ ¬ Fixed X σ τ (difference Y X)})
    (t := exceptions t (signs X) σ τ) (fun Y => difference Y X) ?_ ?_
  · exact_mod_cast this
  · intro Y hY
    obtain ⟨h1, h2⟩ := (mem_filter.mp hY).2
    have pos := (possible X (difference Y X)).mp ⟨Y, rfl⟩
    rw [fixed_iff X hσ hτ _ pos, not_not] at h2
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j => ?_, h1, h2⟩
    simpa using pos i j
  · intro Y _ Y' _ e
    funext i j
    have := congrFun (congrFun e i) j
    simp only [difference, of_apply] at this
    revert this
    cases Y i j <;> cases Y' i j <;> cases X i j <;> norm_num

theorem converse {t : ℕ} (X : Table n) {σ τ : Fin n → ℝ} (hσ : Signs σ) (hτ : Signs τ)
    (Z : Matrix (Fin n) (Fin n) ℝ) (bin : ∀ i j, Z i j = 0 ∨ Z i j = 1)
    (zero : ∀ p ∈ errors X σ τ, Z p.1 p.2 = 0) (rank : Z.rank = t) :
    ∃ Y, (∀ i j, difference Y X i j = σ i * τ j * Z i j) ∧ (difference Y X).rank = t := by
  obtain ⟨Y, hY⟩ := (possible X (Matrix.of fun i j => σ i * τ j * Z i j)).mpr (by
    intro i j
    rw [of_apply]
    by_cases err : signs X i j = σ i * τ j
    · rcases bin i j with h | h
      · left; rw [h, mul_zero]
      · right; rw [h, mul_one, err]
    · left; rw [zero (i, j) (mem_filter.mpr ⟨mem_univ _, err⟩), mul_zero])
  refine ⟨Y, fun i j => by rw [← hY]; rfl, ?_⟩
  rw [← hY, ← rank]
  have e : (Matrix.of fun i j => σ i * τ j * Z i j) = diagonal σ * Z * diagonal τ := by
    ext i j; rw [mul_diagonal, diagonal_mul, of_apply]; ring
  have u {ρ : Fin n → ℝ} (h : Signs ρ) : IsUnit (diagonal ρ).det := by
    rw [det_diagonal, isUnit_iff_ne_zero]; exact prod_ne_zero_iff.mpr fun i _ => Sgn.ne_zero (h i)
  rw [e, rank_mul_eq_left_of_isUnit_det _ _ (u hτ), rank_mul_eq_right_of_isUnit_det _ _ (u hσ)]

/-- Display (3). -/
theorem signed_product {t : ℕ} (P : Matrix (Fin t) (Fin t) ℝ) (inv : IsUnit P.det) {c : ℝ} (hc : c = 1 ∨ c = -1)
    (A B : Finset (Fin t → ℝ)) (s s' : Fin t → ℝ)
    (ca : ∀ x ∈ A, ∀ a, x a = 0 ∨ x a = s a) (cb : ∀ y ∈ B, ∀ a, y a = 0 ∨ y a = s' a)
    (pair : ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ P⁻¹ *ᵥ y = 0 ∨ x ⬝ᵥ P⁻¹ *ᵥ y = c) :
    #A * #B ≤ (t + 1) * 2 ^ t ∧ (#A * #B = (t + 1) * 2 ^ t →
      Submodule.span ℝ (A : Set (Fin t → ℝ)) = ⊤ ∧ Submodule.span ℝ (B : Set (Fin t → ℝ)) = ⊤) := by
  have hc' : Sgn c := hc
  have h := product (A.image (c • ·)) B (c • s) s' P⁻¹ (isUnit_nonsing_inv_det _ inv) ?_ cb ?_
  · rw [card_image_of_injective _ (inj_smul hc')] at h
    refine ⟨h.1, fun e => ⟨?_, (h.2 e).2⟩⟩
    rw [← top_le_iff, ← (h.2 e).1, Submodule.span_le]
    intro x hx
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
    exact Submodule.smul_mem _ _ (Submodule.subset_span hx')
  · intro x hx a
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
    rcases ca x' hx' a with h | h <;> simp [h]
  · intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
    have e := smul_pair P⁻¹ c 1 x' y
    rw [one_smul, mul_one] at e
    rw [e]
    rcases pair x' hx' y hy with h | h
    · left; rw [h, mul_zero]
    · right; rw [h, hc'.sq]

end BallsSigns
