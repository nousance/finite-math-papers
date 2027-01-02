module

public import Review.ExpansionLinkProof.ZerosDefs
public import Mathlib.Order.Hom.PowersetCard

@[expose] public section

/-! # Exact expected numbers of triples and of two pairs -/

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkZeros

open Finset
open scoped Classical Matrix
open LinkMarginal

variable {n : ℕ} {ρ δ : ℝ}

def law (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ,(1-ρ)*(1/2+δ),(1-ρ)*(1/2-δ)]

theorem law_total (ρ δ : ℝ) : ∑ a, law ρ δ a = 1 := by
  simp [law, Fin.sum_univ_three]
  ring

/-- Independent lines multiply. -/
theorem lines (w : Fin 3 → ℝ) (Q : (Fin n → Fin 3) → Prop) [DecidablePred Q] :
    (∑ x : Draw n, if ∀ l, Q (x l) then ∏ i, ∏ j, w (x i j) else 0) =
      (∑ y : Fin n → Fin 3, (if Q y then 1 else 0) * ∏ i, w (y i))^n := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset (Fin n → Fin 3)))
    (fun _ y => (if Q y then 1 else 0) * ∏ i, w (y i))
  rw [prod_const, card_univ, Fintype.card_fin, Fintype.piFinset_univ] at h
  rw [h]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib, Fintype.prod_boole]
  split <;> simp

theorem along_rows (w : Fin 3 → ℝ) (Q : (Fin n → Fin 3) → Prop) [DecidablePred Q] :
    (∑ x : Draw n, if ∀ l, Q (fun i => x i l) then ∏ i, ∏ j, w (x i j) else 0) =
      (∑ y : Fin n → Fin 3, (if Q y then 1 else 0) * ∏ i, w (y i))^n := by
  rw [← lines]
  refine Fintype.sum_equiv (Equiv.piComm fun _ _ => Fin 3) _ _ fun x => ?_
  rw [prod_comm]
  rfl

theorem prob_rows {E : Board n → Prop} (Q : (Fin n → Fin 3) → Prop) [DecidablePred Q]
    (h : ∀ x : Draw n, E (board x) ↔ ∀ l, Q fun i => x i l) {c : ℝ}
    (hc : ∑ y : Fin n → Fin 3, (if Q y then 1 else 0) * ∏ i, law ρ δ (y i) = c) :
    probability ρ δ E = c^n := by
  rw [← hc, ← along_rows]
  exact sum_congr rfl fun x _ => if_congr (h x) rfl rfl

theorem prob_columns {E : Board n → Prop} (Q : (Fin n → Fin 3) → Prop) [DecidablePred Q]
    (h : ∀ x : Draw n, E (board x) ↔ ∀ l, Q (x l)) {c : ℝ}
    (hc : ∑ y : Fin n → Fin 3, (if Q y then 1 else 0) * ∏ i, law ρ δ (y i) = c) :
    probability ρ δ E = c^n := by
  rw [← hc, ← lines]
  exact sum_congr rfl fun x _ => if_congr (h x) rfl rfl

def value : Fin 3 → ℝ := ![0,1,-1]
def sgn (s : Bool) : ℝ := if s then 1 else -1

/-- A line sees the copy relation between two of its letters. -/
def Rel (s : Bool) (a b : Fin 3) : Prop := value b = sgn s * value a

theorem triple_rows (e : Fin 3 ↪o Fin n) (s t : Bool) (x : Draw n) :
    TripleAt e s t (board x) ↔ ∀ l, Rel s (x (e 0) l) (x (e 1) l) ∧ Rel t (x (e 0) l) (x (e 2) l) :=
  forall_and.symm

theorem triple_columns (e : Fin 3 ↪o Fin n) (s t : Bool) (x : Draw n) :
    TripleAt e s t (board x)ᵀ ↔ ∀ l, Rel s (x l (e 0)) (x l (e 1)) ∧ Rel t (x l (e 0)) (x l (e 2)) :=
  forall_and.symm

theorem pairs_rows (e : Fin 4 ↪o Fin n) (i : Fin 3) (s t : Bool) (x : Draw n) :
    PairsAt e i s t (board x) ↔ ∀ l, Rel s (x (e (split i 0)) l) (x (e (split i 1)) l) ∧
      Rel t (x (e (split i 2)) l) (x (e (split i 3)) l) :=
  forall_and.symm

theorem pairs_columns (e : Fin 4 ↪o Fin n) (i : Fin 3) (s t : Bool) (x : Draw n) :
    PairsAt e i s t (board x)ᵀ ↔ ∀ l, Rel s (x l (e (split i 0))) (x l (e (split i 1))) ∧
      Rel t (x l (e (split i 2))) (x l (e (split i 3))) :=
  forall_and.symm

theorem line_triple (e : Fin 3 ↪ Fin n) (s t : Bool) :
    ∑ y : Fin n → Fin 3, (if Rel s (y (e 0)) (y (e 1)) ∧ Rel t (y (e 0)) (y (e 2)) then 1 else 0) *
      ∏ i, law ρ δ (y i) = if s ∧ t then constantTriple ρ δ else mixedTriple ρ δ := by
  refine (marginal_if e _ (law_total ρ δ) _ (fun z => Rel s (z 0) (z 1) ∧ Rel t (z 0) (z 2)) ?_).trans ?_
  · exact fun _ => Iff.rfl
  · rw [sum_three]
    cases s <;> cases t <;>
      norm_num [Rel, value, sgn, law, Fin.sum_univ_three, Fin.prod_univ_three, constantTriple,
        mixedTriple] <;> ring

theorem line_pairs (e : Fin 4 ↪ Fin n) (s t : Bool) :
    ∑ y : Fin n → Fin 3, (if Rel s (y (e 0)) (y (e 1)) ∧ Rel t (y (e 2)) (y (e 3)) then 1 else 0) *
      ∏ i, law ρ δ (y i) = (if s then equalPair ρ δ else oppositePair ρ δ) *
        (if t then equalPair ρ δ else oppositePair ρ δ) := by
  refine (marginal_if e _ (law_total ρ δ) _ (fun z => Rel s (z 0) (z 1) ∧ Rel t (z 2) (z 3)) ?_).trans ?_
  · exact fun _ => Iff.rfl
  · rw [sum_four]
    cases s <;> cases t <;>
      norm_num [Rel, value, sgn, law, Fin.sum_univ_three, Fin.prod_univ_four, equalPair,
        oppositePair] <;> ring

def order (e : Fin 4 ↪o Fin n) (i : Fin 3) : Fin 4 ↪ Fin n :=
  ⟨fun a => e (split i a), fun a b h => by
    have h' := e.injective h
    clear h
    revert a b i
    decide⟩

theorem chance_triple (e : Fin 3 ↪o Fin n) (s t : Bool) :
    probability ρ δ (TripleAt e s t) =
      if s ∧ t then constantTriple ρ δ ^ n else mixedTriple ρ δ ^ n := by
  rw [prob_rows _ (triple_rows e s t) (line_triple e.toEmbedding s t)]
  split <;> rfl

theorem chance_triple' (e : Fin 3 ↪o Fin n) (s t : Bool) :
    probability ρ δ (fun A => TripleAt e s t Aᵀ) =
      if s ∧ t then constantTriple ρ δ ^ n else mixedTriple ρ δ ^ n := by
  rw [prob_columns _ (triple_columns e s t) (line_triple e.toEmbedding s t)]
  split <;> rfl

theorem chance_pairs (e : Fin 4 ↪o Fin n) (i : Fin 3) (s t : Bool) :
    probability ρ δ (PairsAt e i s t) =
      (if s then equalPair ρ δ else oppositePair ρ δ)^n *
        (if t then equalPair ρ δ else oppositePair ρ δ)^n := by
  rw [prob_rows _ (pairs_rows e i s t) (line_pairs (order e i) s t), mul_pow]

theorem chance_pairs' (e : Fin 4 ↪o Fin n) (i : Fin 3) (s t : Bool) :
    probability ρ δ (fun A => PairsAt e i s t Aᵀ) =
      (if s then equalPair ρ δ else oppositePair ρ δ)^n *
        (if t then equalPair ρ δ else oppositePair ρ δ)^n := by
  rw [prob_columns _ (pairs_columns e i s t) (line_pairs (order e i) s t), mul_pow]

theorem card_order (k n : ℕ) : Fintype.card (Fin k ↪o Fin n) = n.choose k := by
  rw [Fintype.card_congr Set.powersetCard.ofFinEmbEquiv, ← Nat.card_eq_fintype_card,
    Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem count_triples (n : ℕ) (ρ δ : ℝ) :
    (∑ e : Fin 3 ↪o Fin n, ∑ s, ∑ t, (probability ρ δ (TripleAt e s t) +
      probability ρ δ fun A => TripleAt e s t Aᵀ)) = T n ρ δ := by
  simp only [chance_triple, chance_triple', sum_const, card_univ, card_order, nsmul_eq_mul]
  norm_num [T, Fintype.sum_bool]
  ring

theorem count_pairs (n : ℕ) (ρ δ : ℝ) :
    (∑ e : Fin 4 ↪o Fin n, ∑ i, ∑ s, ∑ t, (probability ρ δ (PairsAt e i s t) +
      probability ρ δ fun A => PairsAt e i s t Aᵀ)) = P n ρ δ := by
  simp only [chance_pairs, chance_pairs', sum_const, card_univ, card_order, nsmul_eq_mul]
  norm_num [P, Fintype.sum_bool]
  ring

end FiniteMath.Verification.ExpansionLinkZeros
end
