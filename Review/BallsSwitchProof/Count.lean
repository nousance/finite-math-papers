module

public import Review.BallsMoveProof.Move
public import Mathlib.Data.Finset.SymmDiff

@[expose] public section

/-! # Exact number of moves when two bit products differ on a rectangle -/

noncomputable section
namespace BallsSw
open Finset BallsMove
open scoped Classical

variable {ι : Type} [Fintype ι]

/-- As many lines of either sign. -/
def Bal (s : ι → Bool) (R : Finset ι) : Prop := #{i ∈ R | s i = true} = #{i ∈ R | s i = false}

lemma bal_congr {s t : ι → Bool} {R : Finset ι} (h : ∀ i ∈ R, s i = t i) : Bal s R ↔ Bal t R := by
  have e (b : Bool) : {i ∈ R | s i = b} = {i ∈ R | t i = b} :=
    filter_congr (fun i hi => by rw [h i hi])
  unfold Bal; rw [e, e]

lemma bal_xor {s : ι → Bool} {R : Finset ι} (b : Bool) : Bal (fun i => xor b (s i)) R ↔ Bal s R := by
  unfold Bal
  cases b
  · simp
  · simp only [Bool.true_xor, Bool.not_eq_true', Bool.not_eq_false']
    exact eq_comm

/-- Balanced subsets of a set with m lines of either sign. -/
lemma bal_card (s : ι → Bool) (S : Finset ι) (m : ℕ) (h1 : #{i ∈ S | s i = true} = m)
    (h0 : #{i ∈ S | s i = false} = m) :
    #{R ∈ S.powerset | Bal s R} = (2 * m).choose m := by
  have hS : #S = 2 * m := by
    have := card_filter_add_card_filter_not (s := S) (fun i => s i = true)
    simp only [Bool.not_eq_true] at this
    omega
  rw [← hS, ← card_powersetCard]
  set T := {i ∈ S | s i = false} with hT
  have hTS : T ⊆ S := filter_subset _ _
  have key (R : Finset ι) (hR : R ⊆ S) : Bal s R ↔ #(symmDiff R T) = m := by
    have e1 : symmDiff R T = {i ∈ R | s i = true} ∪ (T \ {i ∈ R | s i = false}) := by
      ext i
      have := @hR i
      cases hs : s i <;> simp [mem_symmDiff, hT, hs] <;> tauto
    have d : Disjoint {i ∈ R | s i = true} (T \ {i ∈ R | s i = false}) := by
      rw [disjoint_left]; intro i hi hj
      simp [hT] at hi hj; simp [hi.2] at hj
    have sub : {i ∈ R | s i = false} ⊆ T := filter_subset_filter _ hR
    have := card_le_card sub
    rw [e1, card_union_of_disjoint d, card_sdiff_of_subset sub, h0]
    unfold Bal; omega
  have sdl {A B : Finset ι} (hA : A ⊆ S) (hB : B ⊆ S) : symmDiff A B ⊆ S := by
    intro i hi; rw [mem_symmDiff] at hi; rcases hi with hi | hi
    exacts [hA hi.1, hB hi.1]
  refine card_bij' (fun R _ => symmDiff R T) (fun R _ => symmDiff R T) ?_ ?_ ?_ ?_
  · intro R hR
    rw [mem_filter, mem_powerset] at hR
    exact mem_powersetCard.mpr ⟨sdl hR.1 hTS, (key R hR.1).mp hR.2⟩
  · intro R hR
    rw [mem_powersetCard] at hR
    have h : symmDiff R T ⊆ S := sdl hR.1 hTS
    rw [mem_filter, mem_powerset, key _ h, symmDiff_symmDiff_cancel_right]
    exact ⟨h, hR.2⟩
  · intro R _; exact symmDiff_symmDiff_cancel_right _ _
  · intro R _; exact symmDiff_symmDiff_cancel_right _ _

/-- The nonempty ones. -/
def nb (s : ι → Bool) (S : Finset ι) : Finset (Finset ι) :=
  univ.filter fun R => R.Nonempty ∧ R ⊆ S ∧ Bal s R

lemma nb_card (s : ι → Bool) (S : Finset ι) (m : ℕ) (h1 : #{i ∈ S | s i = true} = m)
    (h0 : #{i ∈ S | s i = false} = m) : #(nb s S) + 1 = (2 * m).choose m := by
  rw [← bal_card s S m h1 h0]
  have : {R ∈ S.powerset | Bal s R} = insert ∅ (nb s S) := by
    ext R
    simp only [mem_filter, mem_powerset, mem_insert, nb, mem_univ, true_and]
    rcases R.eq_empty_or_nonempty with rfl | h
    · simp [Bal]
    · simp [h, h.ne_empty]
  rw [this, card_insert_of_notMem (by simp [nb])]

def flip (X : Board ι) (p : Finset ι × Finset ι) : Board ι :=
  fun i j => if i ∈ p.1 ∧ j ∈ p.2 then !X i j else X i j

/-- A pair of line sets on which the table is a sign product with balanced sides. -/
def Fit (X : Board ι) (p : Finset ι × Finset ι) : Prop :=
  p.1.Nonempty ∧ p.2.Nonempty ∧ ∃ s t : ι → Bool, Bal s p.1 ∧ Bal t p.2 ∧
    ∀ i ∈ p.1, ∀ j ∈ p.2, X i j = (s i == t j)

lemma fit_flip {X : Board ι} {d : ℕ} (hX : Regular X d) {p : Finset ι × Finset ι} (h : Fit X p) :
    flip X p ∈ changes X d := by
  obtain ⟨h1, h2, s, t, hs, ht, hX'⟩ := h
  have ne {s : ι → Bool} {R : Finset ι} (h : R.Nonempty) (hs : Bal s R) :
      ({i ∈ R | s i = true} : Finset ι).Nonempty := by
    rw [← card_pos]
    by_contra h0
    have := card_filter_add_card_filter_not (s := R) (fun i => s i = true)
    simp only [Bool.not_eq_true] at this
    unfold Bal at hs
    have := card_pos.mpr h
    omega
  have dj (s : ι → Bool) (R : Finset ι) :
      Disjoint ({i ∈ R | s i = true} : Finset ι) {i ∈ R | s i = false} := by
    rw [disjoint_left]; intro i hi hj; simp at hi hj; simp [hi.2] at hj
  have hu : flip X p = update X (({i ∈ p.1 | s i = true}, {i ∈ p.1 | s i = false}),
      ({j ∈ p.2 | t j = true}, {j ∈ p.2 | t j = false})) := by
    funext i j
    unfold flip update
    congr 1
    cases hs : s i <;> cases ht : t j <;> simp [hs, ht]
  rw [hu]
  refine update_mem X d hX _ ⟨ne h1 hs, ne h2 ht, hs, ht, dj _ _, dj _ _, ?_, ?_, ?_, ?_⟩ <;>
  · intro i hi j hj
    simp only [mem_filter] at hi hj
    rw [hX' i hi.1 j hj.1, hi.2, hj.2]; rfl

lemma flip_inj {X : Board ι} {p q : Finset ι × Finset ι} (hp : Fit X p) (hq : Fit X q)
    (h : flip X p = flip X q) : p = q := by
  have e (i j : ι) : (i ∈ p.1 ∧ j ∈ p.2) ↔ (i ∈ q.1 ∧ j ∈ q.2) := by
    have := congrFun (congrFun h i) j
    unfold flip at this
    by_cases a : i ∈ p.1 ∧ j ∈ p.2 <;> by_cases b : i ∈ q.1 ∧ j ∈ q.2 <;>
      simp only [a, b, and_self, ite_true, ite_false] at this ⊢ <;> cases X i j <;> simp at this
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, -⟩ := hp
  obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩, -⟩ := hq
  have h1 := (e a b).mp ⟨ha, hb⟩
  have h2 := (e a' b').mpr ⟨ha', hb'⟩
  apply Prod.ext
  · ext i; have := e i b; tauto
  · ext j; have := e a j; tauto

lemma flip_onto {X Y : Board ι} {d : ℕ} (hX : Regular X d) (hY : Y ∈ changes X d) :
    ∃ p, Fit X p ∧ flip X p = Y := by
  obtain ⟨⟨⟨A, B⟩, C, D⟩, ⟨⟨a, ha⟩, ⟨b, hb⟩, hAB, hCD, dA, dC, h1, h2, h3, h4⟩, hu⟩ :=
    represents X d hX Y hY
  simp only at *
  have bal (A B : Finset ι) (h : #A = #B) (dj : Disjoint A B) :
      Bal (fun i => decide (i ∈ A)) (A ∪ B) := by
    unfold Bal
    convert h using 2
    · ext i; simp
    · ext i; have := fun (h : i ∈ A) => disjoint_left.mp dj h; simp; tauto
  refine ⟨(A ∪ B, C ∪ D), ⟨⟨a, mem_union_left _ ha⟩, ⟨b, mem_union_left _ hb⟩,
    fun i => decide (i ∈ A), fun j => decide (j ∈ C), bal A B hAB dA, bal C D hCD dC, ?_⟩, ?_⟩
  · intro i hi j hj
    have nA := fun (h : i ∈ B) => disjoint_left.mp dA.symm h
    have nC := fun (h : j ∈ D) => disjoint_left.mp dC.symm h
    rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
    · simp [h1 i hi j hj, hi, hj]
    · simp [h2 i hi j hj, hi, nC hj]
    · simp [h3 i hi j hj, hj, nA hi]
    · simp [h4 i hi j hj, nA hi, nC hj]
  · rw [← hu]; funext i j; simp only [flip, update, mem_union]

/-- Moves are pairs of line sets. -/
theorem moves_card {X : Board ι} {d : ℕ} (hX : Regular X d) :
    #(changes X d) = #(univ.filter (Fit X)) := by
  symm
  refine card_bij (fun p _ => flip X p) (fun p hp => fit_flip hX (mem_filter.mp hp).2)
    (fun p hp q hq h => flip_inj (mem_filter.mp hp).2 (mem_filter.mp hq).2 h) ?_
  intro Y hY
  obtain ⟨p, hp, h⟩ := flip_onto hX hY
  exact ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩, h⟩

end BallsSw
