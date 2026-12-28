module

public import Review.NearFair.CircuitMass
public import Review.NearFair.Relations
public import Review.NearFair.Analytic.Marginal
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Semantic copy labels at corank two

The label type consists of a three-set with two relative signs, or a four-set
with one of its three pairings and two relative signs. Its events are actual
equalities or sign reversals of the selected Boolean rows. The first moment
is computed from the Bernoulli product law for all biases and dimensions.
-/

namespace NearFair

open Finset Tikhomirov

noncomputable section

theorem columnMass_embedding {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (p : ℝ) (e : κ ↪ ι) (P : (κ → Bool) → Prop) :
    columnMass p (fun x => P (fun i => x (e i))) = columnMass p P :=
  FiniteMath.NearFair.Analytic.expect_piW_embedding
    (fun _ : ι => bern p) (fun _ => sum_bern p) e (fun x => ind (P x))

abbrev RowSupport (n r : ℕ) := {s : Finset (Fin n) // s.card = r}

def selectedRows {n r : ℕ} (s : RowSupport n r) : Fin r ↪ Fin n :=
  (s.val.orderEmbOfFin s.property).toEmbedding

theorem card_rowSupport (n r : ℕ) : Fintype.card (RowSupport n r) = n.choose r := by
  simp [RowSupport]

def triplePattern (a b : Bool) (x : Fin 3 → Bool) : Prop :=
  x ((0 : Fin 2).succ) = xor a (x 0) ∧ x ((0 : Fin 1).succ.succ) = xor b (x 0)

def pairPattern (j : Fin 3) (a b : Bool) (x : Fin 4 → Bool) : Prop :=
  match j.val with
  | 0 => x ((0 : Fin 3).succ) = xor a (x 0) ∧
      x ((0 : Fin 1).succ.succ.succ) = xor b (x ((0 : Fin 2).succ.succ))
  | 1 => x ((0 : Fin 2).succ.succ) = xor a (x 0) ∧
      x ((0 : Fin 1).succ.succ.succ) = xor b (x ((0 : Fin 3).succ))
  | _ => x ((0 : Fin 1).succ.succ.succ) = xor a (x 0) ∧
      x ((0 : Fin 2).succ.succ) = xor b (x ((0 : Fin 3).succ))

def pairAtom (p : ℝ) (b : Bool) : ℝ :=
  if b then 2 * p * (1 - p) else p ^ 2 + (1 - p) ^ 2

theorem triplePattern_mass (p : ℝ) (a b : Bool) :
    columnMass p (triplePattern a b) =
      if a = false ∧ b = false then p ^ 3 + (1 - p) ^ 3 else p * (1 - p) := by
  cases a <;> cases b
  all_goals simp only [columnMass_succ, columnMass_zero]
  all_goals simp only [triplePattern, Fin.cons_zero, Fin.cons_succ]
  all_goals norm_num [ind]
  all_goals ring

theorem pairPattern_mass (p : ℝ) (j : Fin 3) (a b : Bool) :
    columnMass p (pairPattern j a b) = pairAtom p a * pairAtom p b := by
  fin_cases j <;> cases a <;> cases b
  all_goals simp only [columnMass_succ, columnMass_zero]
  all_goals simp only [pairPattern, Fin.cons_zero, Fin.cons_succ]
  all_goals norm_num [ind, pairAtom]
  all_goals ring

theorem triplePattern_power_sum (p : ℝ) (c : ℕ) :
    (∑ s : Bool × Bool, columnMass p (triplePattern s.1 s.2) ^ c) =
      (p ^ 3 + (1 - p) ^ 3) ^ c + 3 * (p * (1 - p)) ^ c := by
  rw [Fintype.sum_prod_type]
  simp [triplePattern_mass]
  ring

theorem pairPattern_power_sum (p : ℝ) (c : ℕ) (j : Fin 3) :
    (∑ s : Bool × Bool, columnMass p (pairPattern j s.1 s.2) ^ c) =
      ((p ^ 2 + (1 - p) ^ 2) ^ c + (2 * p * (1 - p)) ^ c) ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp [pairPattern_mass, pairAtom, mul_pow]
  ring

/-- Exactly the canonical level-two row labels: triples, or two disjoint
pairs. The row order in each support is increasing. -/
abbrev Copy2Label (n : ℕ) :=
  (RowSupport n 3 × (Bool × Bool)) ⊕ (RowSupport n 4 × (Fin 3 × (Bool × Bool)))

def copy2Pattern {n : ℕ} : Copy2Label n → (Fin n → Bool) → Prop
  | Sum.inl (s, a, b), x => triplePattern a b (fun i => x (selectedRows s i))
  | Sum.inr (s, j, a, b), x => pairPattern j a b (fun i => x (selectedRows s i))

theorem copy2Pattern_inl {n : ℕ} (s : RowSupport n 3) (a b : Bool) :
    copy2Pattern (Sum.inl (s, a, b)) =
      (fun x => triplePattern a b (fun i => x (selectedRows s i))) := by
  funext x
  rfl

theorem copy2Pattern_inr {n : ℕ} (s : RowSupport n 4) (j : Fin 3) (a b : Bool) :
    copy2Pattern (Sum.inr (s, j, a, b)) =
      (fun x => pairPattern j a b (fun i => x (selectedRows s i))) := by
  funext x
  rfl

def copy2FirstMoment (p : ℝ) (n c : ℕ) : ℝ :=
  ∑ l : Copy2Label n, prob (bernMat p (Fin n) (Fin c)) (columnEvent (copy2Pattern l))

theorem card_copy2Label (n : ℕ) :
    Fintype.card (Copy2Label n) = 4 * n.choose 3 + 12 * n.choose 4 := by
  simp [Copy2Label]
  ring

/-- Exact first moment over the actual canonical row-label events. -/
theorem copy2FirstMoment_eq (p : ℝ) (n c : ℕ) :
    copy2FirstMoment p n c =
      (n.choose 3 : ℝ) * ((p ^ 3 + (1 - p) ^ 3) ^ c + 3 * (p * (1 - p)) ^ c) +
      3 * (n.choose 4 : ℝ) * ((p ^ 2 + (1 - p) ^ 2) ^ c + (2 * p * (1 - p)) ^ c) ^ 2 := by
  unfold copy2FirstMoment
  simp_rw [prob_columnEvent]
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  simp only [copy2Pattern_inl, copy2Pattern_inr]
  simp_rw [columnMass_embedding]
  simp only [Fintype.card_fin]
  have ht := triplePattern_power_sum p c
  have hp := fun j : Fin 3 => pairPattern_power_sum p c j
  rw [Fintype.sum_prod_type] at ht
  simp only [Fintype.sum_prod_type] at hp
  simp_rw [ht, hp]
  simp
  ring

end

end NearFair
