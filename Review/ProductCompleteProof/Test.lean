module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # The quadratic test

The products `y i * y j` of the coordinates of a vector are read on unordered pairs. For a
vector `z` the number `(z ⬝ y) ^ 2 - z ⬝ y` is a linear function of these products if `y` is a
zero-one vector. It vanishes just if `z ⬝ y` is zero or one, and it is not negative if `z ⬝ y`
is an integer. -/

noncomputable section
namespace SignProjection.Complete

open Set Module

variable {d : ℕ}

def Bits {I : Type*} (v : I → ℝ) : Prop := ∀ i, v i = 0 ∨ v i = 1

/-- The products of two coordinates. -/
def squares (y : Fin d → ℝ) : Sym2 (Fin d) → ℝ :=
  Sym2.lift ⟨fun i j => y i * y j, fun _ _ => mul_comm _ _⟩

@[simp] theorem squares_mk (y : Fin d → ℝ) (i j : Fin d) : squares y s(i, j) = y i * y j := rfl

theorem squares_bits {y : Fin d → ℝ} (h : Bits y) : Bits (squares y) := by
  refine Sym2.ind fun i j => ?_
  rcases h i with a | a <;> rcases h j with b | b <;> simp [a, b]

/-- The left side of the test as a linear function. -/
def test (z : Fin d → ℝ) : (Sym2 (Fin d) → ℝ) →ₗ[ℝ] ℝ where
  toFun T := ∑ i, ∑ j, z i * z j * T s(i, j) - ∑ i, z i * T s(i, i)
  map_add' S T := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  map_smul' c T := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun i _ => by ring

theorem test_squares (z : Fin d → ℝ) {y : Fin d → ℝ} (h : Bits y) :
    test z (squares y) = (z ⬝ᵥ y) ^ 2 - z ⬝ᵥ y := by
  change ∑ i, ∑ j, z i * z j * (y i * y j) - ∑ i, z i * (y i * y i) = _
  congr 1
  · rw [sq, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rcases h i with a | a <;> simp [a]

theorem test_zero {a : ℝ} : a ^ 2 - a = 0 ↔ a = 0 ∨ a = 1 := by
  rw [show a ^ 2 - a = a * (a - 1) by ring, mul_eq_zero, sub_eq_zero]

theorem test_nonneg (n : ℤ) : (0 : ℝ) ≤ (n : ℝ) ^ 2 - n := by
  have : 0 ≤ n ^ 2 - n := by
    rcases le_or_gt n 0 with h | h <;> nlinarith
  exact_mod_cast this

/-- Some of the vectors form a basis of the span. -/
theorem choose_family {J V : Type} [Finite J] [AddCommGroup V] [Module ℝ V] {d : ℕ} (v : J → V)
    (rank : finrank ℝ (Submodule.span ℝ (range v)) = d) :
    ∃ c : Fin d → J, LinearIndependent ℝ (v ∘ c) ∧
      Submodule.span ℝ (range (v ∘ c)) = Submodule.span ℝ (range v) := by
  obtain ⟨κ, a, inj, span, ind⟩ := exists_linearIndependent' ℝ v
  have : Finite κ := Finite.of_injective a inj
  have := Fintype.ofFinite κ
  have card : Fintype.card κ = d := by rw [← finrank_span_eq_card ind, span, rank]
  let e := (Fintype.equivFinOfCardEq card).symm
  refine ⟨a ∘ e, ind.comp e e.injective, ?_⟩
  rw [← span, ← Function.comp_assoc, e.surjective.range_comp]

/-- A basis among finitely many vectors of products. -/
theorem choose_basis {J : Type} [Finite J] (y : J → Fin d → ℝ) :
    ∃ (n : ℕ) (c : Fin n → J), n ≤ (d+1).choose 2 ∧
      ∀ j, squares (y j) ∈ Submodule.span ℝ (range fun k => squares (y (c k))) := by
  obtain ⟨c, ind, span⟩ := choose_family (fun j => squares (y j)) rfl
  refine ⟨_, c, ?_, fun j => ?_⟩
  · refine (Submodule.finrank_le _).trans_eq ?_
    rw [finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin]
  · have h : squares (y j) ∈ Submodule.span ℝ (range fun j => squares (y j)) :=
      Submodule.subset_span ⟨j, rfl⟩
    rw [← span] at h
    exact h

end SignProjection.Complete
