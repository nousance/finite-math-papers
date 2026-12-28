module

public import Review.ExpansionProof.PairFormulaDefs
public import Review.ExpansionProof.LocalProbPredict
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section

/-!
# Counting and pricing signed column pairs

Only one ordering of the endpoints is counted. The two signs are separate
prescriptions, including on words of probability zero. A fixed prescription
predicts the deleted column from the retained matrix.
-/

noncomputable section
namespace FiniteMath.Boundary.Pairs

open Finset
open scoped Classical

variable {m l n : ℕ} {ρ δ : ℝ}

abbrev Edge (l : ℕ) := {a : Fin l × Fin l // a.1 < a.2}
abbrev Prescription (l : ℕ) := Edge l × Bool

theorem card_edge (l : ℕ) : Fintype.card (Edge l) = l.choose 2 := by
  unfold Edge
  rw [Fintype.card_subtype, ← univ_product_univ, card_product_filter_lt, card_univ,
    Fintype.card_fin]

theorem card_prescription_le (l : ℕ) :
    (Fintype.card (Prescription l) : ℝ) ≤ (l : ℝ)^2 := by
  rw [Fintype.card_prod, card_edge, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_choose_two]
  nlinarith [Nat.cast_nonneg (α := ℝ) l]

def signedWord (s : Bool) (z : Word m) : Word m :=
  if s then z else fun i => ![(0 : Fin 3), 2, 1] (z i)

theorem vector_injective : Function.Injective (vector (m := m)) := by
  intro y z h
  funext i
  have hi : letter (y i) = letter (z i) := congrFun h i
  generalize y i = a at *
  generalize z i = b at *
  fin_cases a <;> fin_cases b <;> norm_num [letter] at *

theorem vector_signedWord (s : Bool) (z : Word m) :
    vector (signedWord s z) = if s then vector z else -vector z := by
  cases s
  · funext i
    change letter (![(0 : Fin 3), 2, 1] (z i)) = -letter (z i)
    generalize z i = a
    fin_cases a <;> norm_num [letter]
  · rfl

def hit (a : Prescription l) (x : Sample m l) : Prop :=
  x a.1.val.1 = signedWord a.2 (x a.1.val.2)

theorem hit_iff (a : Prescription l) (x : Sample m l) :
    hit a x ↔ vector (x a.1.val.1) =
      if a.2 then vector (x a.1.val.2) else -vector (x a.1.val.2) := by
  rw [← vector_signedWord, vector_injective.eq_iff]
  rfl

theorem hasColPair_iff (x : Sample m l) : hasColPair x ↔ ∃ a, hit a x := by
  constructor
  · rintro ⟨i, j, hij, he⟩
    rcases lt_or_gt_of_ne hij with h | h
    · rcases he with he | he
      · exact ⟨(⟨(i, j), h⟩, true), (hit_iff _ x).mpr he⟩
      · exact ⟨(⟨(i, j), h⟩, false), (hit_iff _ x).mpr he⟩
    · rcases he with he | he
      · exact ⟨(⟨(j, i), h⟩, true), (hit_iff _ x).mpr he.symm⟩
      · exact ⟨(⟨(j, i), h⟩, false), (hit_iff _ x).mpr (by
          change vector (x j) = -vector (x i)
          rw [he, neg_neg])⟩
  · rintro ⟨⟨e, s⟩, he⟩
    refine ⟨_, _, e.property.ne, ?_⟩
    rw [hit_iff] at he
    cases s
    · exact Or.inr he
    · exact Or.inl he

private def cell (s : Bool) (y : Word 2) : Prop :=
  letter (y 0) = if s then letter (y 1) else -letter (y 1)

private theorem cell_mass (ρ δ : ℝ) (s : Bool) :
    (∑ y : Word 2, if cell s y then colMass ρ (pos ρ δ) (neg ρ δ) y else 0) =
      if s then pairPlus ρ δ else pairMinus ρ δ := by
  let e : Fin 3 × Fin 3 ≃ Word 2 :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun y => (y 0, y 1)
      left_inv := fun _ => rfl
      right_inv := fun y => by funext i; fin_cases i <;> rfl }
  have E (a b : Fin 3) : e (a, b) = ![a, b] := rfl
  rw [← e.sum_comp, Fintype.sum_prod_type]
  cases s <;>
    norm_num [Fin.sum_univ_three, E, cell, colMass, Fin.prod_univ_two, letter, pairPlus,
      pairMinus] <;> ring

theorem prob_hit (ρ δ : ℝ) (a : Prescription l) :
    prob ρ (pos ρ δ) (neg ρ δ) (hit (m := m) a) =
      (if a.2 then pairPlus ρ δ else pairMinus ρ δ) ^ m := by
  let t : Fin 2 → Fin l := ![a.1.val.1, a.1.val.2]
  have ht : Function.Injective t := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [t, a.1.property.ne, a.1.property.ne']
  let P : Sample 2 m → Prop := fun y => ∀ i, cell a.2 (y i)
  calc
    _ = prob ρ (pos ρ δ) (neg ρ δ)
        (fun x : Sample m l => P (subSample t id (transpose x))) := by
      apply prob_congr
      intro x
      rw [hit_iff]
      cases hs : a.2 <;> simp [P, cell, subSample, transpose, t, hs, funext_iff, vector]
    _ = prob ρ (pos ρ δ) (neg ρ δ) P := by
      rw [prob_transpose (fun y => P (subSample t id y)),
        prob_subSample (pos_neg_sum ρ δ) ht Function.injective_id P]
    _ = _ := by rw [prob_all_col m (cell a.2), cell_mass]

def main (ρ δ : ℝ) (m l : ℕ) : ℝ :=
  (l.choose 2 : ℝ) * (pairPlus ρ δ ^ m + pairMinus ρ δ ^ m)

theorem sum_prob_hit (ρ δ : ℝ) (m l : ℕ) :
    ∑ a : Prescription l, prob ρ (pos ρ δ) (neg ρ δ) (hit (m := m) a) =
      main ρ δ m l := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, prob_hit, Bool.false_eq_true,
    ite_false, ite_true, sum_const, card_univ, card_edge, nsmul_eq_mul, main]

/-- Fixed numerical slack used to price the deleted column. -/
structure Small (ρ δ : ℝ) : Prop where
  hr : 0 ≤ ρ
  hp : 0 ≤ pos ρ δ
  hb : 0 ≤ neg ρ δ
  hz : ρ ≤ 1/4
  cap : ∀ a : Fin 3, ![ρ, pos ρ δ, neg ρ δ] a ≤ 3/5

theorem prob_hit_drop (h : Small ρ δ) (a : Prescription (l+1))
    (P : Sample m l → Prop) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun x => hit a x ∧ P (dropCol a.1.val.1 x)) ≤
      (3/5 : ℝ)^m * prob ρ (pos ρ δ) (neg ρ δ) P := by
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq a.1.property.ne'
  rw [← prob_transpose (fun x => hit a x ∧ P (dropCol a.1.val.1 x)), ← prob_transpose P]
  refine le_trans (prob_mono h.hr h.hp h.hb ?_)
    (LocalProb.prob_predict_le h.hr h.hp h.hb h.cap (fun z => P (transpose z)) a.1.val.1
      (fun z => signedWord a.2 (transpose z j)))
  intro x hx
  refine ⟨hx.2, ?_⟩
  change transpose x a.1.val.1 = signedWord a.2 (transpose x (a.1.val.1.succAbove j))
  rw [hj]
  exact hx.1

end FiniteMath.Boundary.Pairs
end
