module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.BinaryProductProof.SignCube

@[expose] public section

/-! # Counting by spanning sets: definitions -/

noncomputable section
namespace SignProjection.Spanning

open Finset Polynomial
open scoped Classical Nat Polynomial.Bivariate

def Basic {i j : ℕ} (M : Matrix (Fin i) (Fin j) ℝ) : Prop :=
  (∀ x y, M x y = 0 ∨ M x y = 1) ∧ Function.Injective M.row ∧ Function.Injective M.col ∧
    (∀ x, M.row x ≠ 0) ∧ ∀ y, M.col y ≠ 0

def capacity {i j : ℕ} (M : Matrix (Fin i) (Fin j) ℝ) : ℕ :=
  {v : Fin i → ℝ | (∀ x, v x = 0 ∨ v x = 1) ∧ v ∈ Submodule.span ℝ (Set.range M.col)}.ncard

def J (d a b q : ℕ) : ℕ :=
  {M : Matrix (Fin (a-1)) (Fin (b-1)) ℝ | Basic M ∧ M.rank = d ∧ capacity M = q}.ncard

abbrev Space (r : ℕ) := Fin r → ℝ

variable {r : ℕ}

def Spans (S : Finset (Space r)) : Prop := Submodule.span ℝ (S : Set (Space r)) = ⊤

/-- The projective cube, with last coordinate one. -/
def half (r : ℕ) : Finset (Space r) :=
  Fintype.piFinset fun i => if i.val+1 = r then {1} else {1, -1}

def Normal (f : Space r) : Prop := ∃ i, 0 < f i ∧ ∀ j < i, f j = 0

def tests (P : Finset (Space r)) : Set (Space r) := {f | Normal f ∧ ∀ x ∈ P, IsSign (f ⬝ᵥ x)}

def number (j : ℕ) (T : Set (Space r)) : ℕ :=
  {S : Finset (Space r) | (S : Set (Space r)) ⊆ T ∧ S.card = j ∧ Spans S}.ncard

def axes (r : ℕ) : Finset (Space r) := univ.image fun i => Pi.single i 1

def domain (F : Finset (Space r)) : Finset (Space r) :=
  (half r).filter fun x => ∀ f ∈ F, IsSign (f ⬝ᵥ x)

def families (r : ℕ) : Set (Finset (Space r)) :=
  {F | (∀ f ∈ F, Normal f ∧ f ∉ axes r) ∧ Spans (domain F)}

def halves (F : Finset (Space r)) : ℕ :=
  #{p : Fin r × Fin r × Bool | p.1 < p.2.1 ∧
    ∀ x ∈ half r, x p.1 = (if p.2.2 then 1 else -1) * x p.2.1 → x ∈ domain F}

def spanning (T : Finset (Space r)) : ℚ[X] :=
  ∑ u ∈ range (T.card+1), monomial u (number (r+u) (axes r ∪ T : Set (Space r)) : ℚ)

def Delta (F : Finset (Space r)) : ℚ[X][Y] :=
  ∑ T ∈ F.powerset, (-1)^(F.card-T.card) *
    (Y^T.card * C (C ((spanning T).eval 0)⁻¹ * spanning T))

theorem mem_half {x : Space r} :
    x ∈ half r ↔ (∀ i, IsSign (x i)) ∧ ∀ i, i.val+1 = r → x i = 1 := by
  unfold half
  rw [Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i e => ?_⟩
    · have := h i
      split at this
      · exact Or.inl (by simpa using this)
      · simpa [IsSign] using this
    · simpa [e] using h i
  · rintro ⟨h, g⟩ i
    split
    · simpa using g i ‹_›
    · simpa [IsSign] using h i

theorem _root_.SignProjection.IsSign.opp {x : ℝ} (h : IsSign x) : IsSign (-x) := by
  rcases h with rfl | rfl <;> simp [IsSign]

theorem isSign_neg {x : ℝ} : IsSign (-x) ↔ IsSign x :=
  ⟨fun h => by simpa using h.opp, IsSign.opp⟩

theorem _root_.SignProjection.IsSign.prod {x y : ℝ} (h : IsSign x) (g : IsSign y) : IsSign (x * y) := by
  rcases h with rfl | rfl <;> rcases g with rfl | rfl <;> simp [IsSign]

/-- A symmetric property holds twice as often on all sign vectors. -/
theorem card_half (pos : 1 ≤ r) (p : Space r → Prop) [DecidablePred p] (sym : ∀ x, p x → p (-x)) :
    #((cube (Fin r)).filter p) = 2 * #((half r).filter p) := by
  let l : Fin r := ⟨r-1, by omega⟩
  have split : (cube (Fin r)).filter p =
      (half r).filter p ∪ ((half r).filter p).image Neg.neg := by
    ext x
    simp only [mem_filter, mem_union, mem_image, mem_cube, mem_half]
    constructor
    · rintro ⟨h, px⟩
      rcases h l with e | e
      · refine Or.inl ⟨⟨h, fun i hi => ?_⟩, px⟩
        rwa [show i = l from Fin.ext (by change i.val = r-1; omega)]
      · refine Or.inr ⟨-x, ⟨⟨fun i => (h i).opp, fun i hi => ?_⟩, sym x px⟩, neg_neg x⟩
        rw [show i = l from Fin.ext (by change i.val = r-1; omega), Pi.neg_apply, e, neg_neg]
    · rintro (⟨⟨h, -⟩, px⟩ | ⟨y, ⟨⟨h, -⟩, px⟩, rfl⟩)
      · exact ⟨h, px⟩
      · exact ⟨fun i => (h i).opp, sym y px⟩
  have disj : Disjoint ((half r).filter p) (((half r).filter p).image Neg.neg) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨y, hz, rfl⟩ := mem_image.mp hy
    have a := (mem_half.mp (mem_filter.mp hx).1).2 l (by change r-1+1 = r; omega)
    have b := (mem_half.mp (mem_filter.mp hz).1).2 l (by change r-1+1 = r; omega)
    rw [Pi.neg_apply, b] at a
    norm_num at a
  rw [split, card_union_of_disjoint disj, card_image_of_injective _ neg_injective]
  ring

theorem half_card (pos : 1 ≤ r) : #(half r) = 2^(r-1) := by
  have h := card_half pos (fun _ => True) (fun _ _ => trivial)
  simp only [filter_true, card_cube, Fintype.card_fin] at h
  obtain ⟨s, rfl⟩ : ∃ s, r = s+1 := ⟨r-1, by omega⟩
  rw [pow_succ] at h
  simp only [Nat.add_sub_cancel]
  omega

end SignProjection.Spanning
