module

public import Review.ExpansionMainProof.FoldAtoms
public import Review.ExpansionProof.Core
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

/-! # Three vertices with a fourth one in their span -/

noncomputable section
namespace FiniteMath.Boundary.Objection

open Finset Module
open scoped Classical

variable {n k : ℕ}

def point (b : Signs n) : Fin (n+1) → ℝ := Fin.cons 1 (sign b)

theorem sign_or (b : Signs n) (i : Fin n) : sign b i = 1 ∨ sign b i = -1 := by
  unfold sign
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem point_or (b : Signs n) (i : Fin (n+1)) : point b i = 1 ∨ point b i = -1 :=
  Fin.cases (Or.inl rfl) (fun j => sign_or b j) i

theorem point_injective : Function.Injective (point (n := n)) := by
  intro a b h
  funext i
  have := congrFun h i.succ
  change (if a i then (1:ℝ) else -1) = if b i then 1 else -1 at this
  cases ha : a i <;> cases hb : b i <;> rw [ha, hb] at this <;> norm_num at this

/-- A subspace of dimension `d` contains at most `2^(d-1)` vertices of the form `(1,b)`. -/
theorem card_points (V : Submodule ℝ (Fin (n+1) → ℝ)) :
    2 * (univ.filter fun b : Signs n => point b ∈ V).card ≤ 2 ^ finrank ℝ V := by
  refine le_trans ?_ (Core.card_le V)
  let g : Bool × Signs n → (Fin (n+1) → Bool) := fun x j => x.1 == (Fin.cons true x.2 : Fin (n+1) → Bool) j
  have hg : Function.Injective g := by
    rintro ⟨s, a⟩ ⟨t, b⟩ h
    have h0 : (s == true) = (t == true) := congrFun h 0
    have hst : s = t := by revert h0; cases s <;> cases t <;> decide
    subst t
    refine Prod.ext rfl (funext fun i => ?_)
    have h1 : (s == a i) = (s == b i) := congrFun h i.succ
    change a i = b i
    revert h1
    cases s <;> cases a i <;> cases b i <;> decide
  have hv (x : Bool × Signs n) : Core.signs (g x) = (if x.1 then (1:ℝ) else -1) • point x.2 := by
    funext j
    change (if (x.1 == (Fin.cons true x.2 : Fin (n+1) → Bool) j) = true then (1:ℝ) else -1) = _
    rw [sign_beq, Pi.smul_apply, smul_eq_mul]
    congr 1
    refine Fin.cases ?_ (fun i => ?_) j
    · exact ite_eq_left rfl
    · rfl
  calc 2 * (univ.filter fun b : Signs n => point b ∈ V).card
      = ((univ : Finset Bool) ×ˢ (univ.filter fun b : Signs n => point b ∈ V)).card := by
        rw [card_product, card_univ, Fintype.card_bool]
    _ = (((univ : Finset Bool) ×ˢ (univ.filter fun b : Signs n => point b ∈ V)).image g).card :=
        (card_image_of_injective _ hg).symm
    _ ≤ _ := card_le_card fun c hc => by
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
        rw [Core.mem_accepted, hv]
        exact V.smul_mem _ (mem_filter.mp (mem_product.mp hx).2).2

/-! ## Triples -/

def Triple (w : Fin 3 → Signs n) : Prop :=
  ∀ j, (point (w 0) + point (w 1) - point (w 2)) j = 1 ∨ (point (w 0) + point (w 1) - point (w 2)) j = -1

def Free (w : Fin k → Signs n) : Prop := LinearIndependent ℝ fun i => point (w i)

def okay (t : Fin 3 → Bool) : Bool := !(t 0 == t 1) || (t 2 == t 0)

theorem triple_iff (w : Fin 3 → Signs n) : Triple w ↔ ∀ j : Fin n, okay (fun i => w i j) = true := by
  have h (s t u : Bool) : ((if s then (1:ℝ) else -1) + (if t then 1 else -1) - (if u then 1 else -1) = 1 ∨
      (if s then (1:ℝ) else -1) + (if t then 1 else -1) - (if u then 1 else -1) = -1) ↔
      (!(s == t) || (u == s)) = true := by
    cases s <;> cases t <;> cases u <;> norm_num
  constructor
  · intro hw j
    exact (h (w 0 j) (w 1 j) (w 2 j)).mp (hw j.succ)
  · intro hw j
    refine Fin.cases ?_ (fun j => ?_) j
    · left
      change (1:ℝ) + 1 - 1 = 1
      norm_num
    · exact (h (w 0 j) (w 1 j) (w 2 j)).mpr (hw j)

/-- Count triples through their columns. -/
theorem card_columns (Q : (Fin 3 → Bool) → Bool) :
    (univ.filter fun w : Fin 3 → Signs n => ∀ j : Fin n, Q (fun i => w i j) = true).card =
      (univ.filter fun t : Fin 3 → Bool => Q t = true).card ^ n := by
  calc _ = (Fintype.piFinset fun _ : Fin n => univ.filter fun t : Fin 3 → Bool => Q t = true).card := by
        refine card_equiv (Equiv.piComm fun _ _ => Bool) fun w => ?_
        rw [mem_filter, Fintype.mem_piFinset]
        simp only [mem_filter, mem_univ, true_and]
        rfl
    _ = _ := by
        rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]

theorem card_triples : (univ.filter fun w : Fin 3 → Signs n => Triple w).card = 6^n := by
  have h := card_columns (n := n) okay
  rw [show (univ.filter fun t : Fin 3 → Bool => okay t = true).card = 6 by decide +kernel] at h
  rw [← h]
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and, triple_iff]

/-- If both remaining column types occur, then the three vertices are independent. -/
theorem free_of_types {w : Fin 3 → Signs n} {j l : Fin n} (h1 : w 0 j ≠ w 1 j) (h2 : w 2 j = w 0 j)
    (h3 : w 0 l ≠ w 1 l) (h4 : w 2 l = w 1 l) : Free w := by
  refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
  have h0 := congrFun hg 0
  have hj := congrFun hg j.succ
  have hl := congrFun hg l.succ
  rw [Fin.sum_univ_three] at h0 hj hl
  change g 0 * 1 + g 1 * 1 + g 2 * 1 = 0 at h0
  change g 0 * (if w 0 j then 1 else -1) + g 1 * (if w 1 j then 1 else -1) +
    g 2 * (if w 2 j then 1 else -1) = 0 at hj
  change g 0 * (if w 0 l then 1 else -1) + g 1 * (if w 1 l then 1 else -1) +
    g 2 * (if w 2 l then 1 else -1) = 0 at hl
  rw [h2] at hj
  rw [h4] at hl
  have a1 : g 1 = 0 := by
    revert hj h1
    cases w 0 j <;> cases w 1 j <;> simp <;> intro hj <;> linarith
  have a0 : g 0 = 0 := by
    revert hl h3
    cases w 0 l <;> cases w 1 l <;> simp <;> intro hl <;> linarith
  intro i
  fin_cases i
  · exact a0
  · exact a1
  · change g 2 = 0
    linarith

theorem card_dependent :
    (univ.filter fun w : Fin 3 → Signs n => Triple w ∧ ¬ Free w).card ≤ 2 * 4^n := by
  let Q1 : (Fin 3 → Bool) → Bool := fun t => okay t && !(!(t 0 == t 1) && (t 2 == t 0))
  let Q2 : (Fin 3 → Bool) → Bool := fun t => okay t && !(!(t 0 == t 1) && (t 2 == t 1))
  have h1 := card_columns (n := n) Q1
  have h2 := card_columns (n := n) Q2
  rw [show (univ.filter fun t : Fin 3 → Bool => Q1 t = true).card = 4 by decide +kernel] at h1
  rw [show (univ.filter fun t : Fin 3 → Bool => Q2 t = true).card = 4 by decide +kernel] at h2
  rw [two_mul]
  nth_rw 1 [← h1]
  rw [← h2]
  refine le_trans (card_le_card fun w hw => ?_) (card_union_le _ _)
  obtain ⟨-, ht, hf⟩ := mem_filter.mp hw
  rw [triple_iff] at ht
  rw [mem_union, mem_filter, mem_filter]
  by_contra hn
  push Not at hn
  obtain ⟨⟨j, hj⟩, ⟨l, hl⟩⟩ := (⟨hn.1 (mem_univ w), hn.2 (mem_univ w)⟩ : _ ∧ _)
  apply hf
  have a1 := ht j
  have a2 := ht l
  have b1 : w 0 j ≠ w 1 j ∧ w 2 j = w 0 j := by
    revert hj a1
    change ¬ (okay (fun i => w i j) && !(!(w 0 j == w 1 j) && (w 2 j == w 0 j))) = true → _ → _
    intro hh a1
    revert hh
    rw [a1]
    cases w 0 j <;> cases w 1 j <;> cases w 2 j <;> decide
  have b2 : w 0 l ≠ w 1 l ∧ w 2 l = w 1 l := by
    revert hl a2
    change ¬ (okay (fun i => w i l) && !(!(w 0 l == w 1 l) && (w 2 l == w 1 l))) = true → _ → _
    intro hh a2
    revert hh
    rw [a2]
    cases w 0 l <;> cases w 1 l <;> cases w 2 l <;> decide
  exact free_of_types b1.1 b1.2 b2.1 b2.2

theorem card_good : (6:ℝ)^n - 2 * 4^n ≤
    ((univ.filter fun w : Fin 3 → Signs n => Triple w ∧ Free w).card : ℝ) := by
  have h : (univ.filter fun w : Fin 3 → Signs n => Triple w).card ≤
      (univ.filter fun w : Fin 3 → Signs n => Triple w ∧ Free w).card +
      (univ.filter fun w : Fin 3 → Signs n => Triple w ∧ ¬ Free w).card := by
    refine le_trans (card_le_card fun w hw => ?_) (card_union_le _ _)
    simp only [mem_union, mem_filter, mem_univ, true_and] at hw ⊢
    by_cases hf : Free w
    · exact Or.inl ⟨hw, hf⟩
    · exact Or.inr ⟨hw, hf⟩
  rw [card_triples] at h
  have h' := h.trans (Nat.add_le_add_left card_dependent _)
  have : ((6^n : ℕ) : ℝ) ≤ ((univ.filter fun w : Fin 3 → Signs n => Triple w ∧ Free w).card : ℝ) +
      ((2 * 4^n : ℕ) : ℝ) := by exact_mod_cast h'
  push_cast at this
  linarith

end FiniteMath.Boundary.Objection
end
