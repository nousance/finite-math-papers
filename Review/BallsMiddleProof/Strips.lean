module

public import Review.BallsMoveProof.Move
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Filling the strips evenly -/

noncomputable section
namespace BallsMid
open Finset BallsMove
open scoped Classical

/-- Given row demands at most c, the columns can be filled so that their sums differ by at most one. -/
lemma even_strip {κ : Type} [Fintype κ] {ρ : Type} (S : Finset ρ) (e : ρ → ℕ)
    (he : ∀ i, e i ≤ Fintype.card κ) : ∃ (Y : ρ → κ → Bool) (k : ℕ) (P : Finset κ),
      (∀ i ∈ S, #{j | Y i j = true} = e i) ∧
      ∀ j, #{i ∈ S | Y i j = true} = k + if j ∈ P then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ _ => false, 0, ∅, by simp, by simp⟩
  | insert r S hr ih =>
    obtain ⟨Y, k, P, h1, h2⟩ := ih
    -- the columns that get the next row
    have ⟨Q, k', P', hQ, hP⟩ : ∃ (Q : Finset κ) (k' : ℕ) (P' : Finset κ), #Q = e r ∧
        ∀ j, (k + if j ∈ P then 1 else 0) + (if j ∈ Q then 1 else 0) =
          k' + if j ∈ P' then 1 else 0 := by
      rcases le_total (e r) #Pᶜ with h | h
      · obtain ⟨Q, hQ, hc⟩ := exists_subset_card_eq h
        refine ⟨Q, k, P ∪ Q, hc, fun j => ?_⟩
        have := @hQ j
        rw [mem_compl] at this
        by_cases a : j ∈ P <;> by_cases b : j ∈ Q <;> simp [a, b]
        exact this b a
      · obtain ⟨Q, hQ, hQ', hc⟩ := exists_subsuperset_card_eq (subset_univ Pᶜ) h
          (by rw [card_univ]; exact he r)
        refine ⟨Q, k + 1, P ∩ Q, hc, fun j => ?_⟩
        have := @hQ j
        rw [mem_compl] at this
        by_cases a : j ∈ P <;> by_cases b : j ∈ Q <;> simp [a, b]
        exact b (this a)
    refine ⟨fun i j => if i = r then decide (j ∈ Q) else Y i j, k', P', ?_, ?_⟩
    · intro i hi
      by_cases hir : i = r
      · subst hir; simpa using hQ
      · simpa [hir] using h1 i ((mem_insert.mp hi).resolve_left hir)
    · intro j
      rw [← hP, ← h2 j, filter_insert]
      have e1 : {i ∈ S | (if i = r then decide (j ∈ Q) else Y i j) = true} =
          {i ∈ S | Y i j = true} := by
        refine filter_congr fun i hi => ?_
        have : i ≠ r := fun h => hr (h ▸ hi)
        simp [this]
      rw [e1]
      by_cases b : j ∈ Q
      · simp only [if_true, b, decide_true]
        rw [card_insert_of_notMem (by simp [hr])]
      · simp [b]

/-- The same with fewer than all columns at the higher value. -/
lemma even_normal {κ : Type} [Fintype κ] [Nonempty κ] (u : κ → ℕ) {k : ℕ} {P : Finset κ}
    (h : ∀ j, u j = k + if j ∈ P then 1 else 0) :
    ∃ (k' : ℕ) (P' : Finset κ), #P' < Fintype.card κ ∧ ∀ j, u j = k' + if j ∈ P' then 1 else 0 := by
  rcases (card_le_univ P).lt_or_eq with h' | h'
  · exact ⟨k, P, h', h⟩
  · have := (card_eq_iff_eq_univ P).mp h'
    refine ⟨k + 1, ∅, by simp [Fintype.card_pos], fun j => ?_⟩
    rw [h j, this]; simp

lemma even_sum {κ : Type} [Fintype κ] (u : κ → ℕ) {k : ℕ} {P : Finset κ}
    (h : ∀ j, u j = k + if j ∈ P then 1 else 0) : ∑ j, u j = Fintype.card κ * k + #P := by
  simp_rw [h, sum_add_distrib]
  simp

/-- Two nearly constant vectors with the same sum are equal up to order. -/
lemma even_perm {κ : Type} [Fintype κ] [Nonempty κ] {u v : κ → ℕ} {k k' : ℕ} {P P' : Finset κ}
    (hP : #P < Fintype.card κ) (hP' : #P' < Fintype.card κ)
    (h : ∀ j, u j = k + if j ∈ P then 1 else 0) (h' : ∀ j, v j = k' + if j ∈ P' then 1 else 0)
    (hs : ∑ j, u j = ∑ j, v j) : ∃ e : κ ≃ κ, ∀ j, u (e j) = v j := by
  rw [even_sum u h, even_sum v h'] at hs
  have hk : k = k' := by
    rcases lt_trichotomy k k' with a | a | a
    · have := Nat.mul_le_mul_left (Fintype.card κ) (show k + 1 ≤ k' from a)
      rw [mul_add, mul_one] at this; omega
    · exact a
    · have := Nat.mul_le_mul_left (Fintype.card κ) (show k' + 1 ≤ k from a)
      rw [mul_add, mul_one] at this; omega
  subst hk
  have hc : Fintype.card {j // j ∈ P'} = Fintype.card {j // j ∈ P} := by
    rw [Fintype.card_coe, Fintype.card_coe]; omega
  let e₀ : {j // j ∈ P'} ≃ {j // j ∈ P} := Fintype.equivOfCardEq hc
  refine ⟨e₀.extendSubtype, fun j => ?_⟩
  rw [h, h']
  by_cases hj : j ∈ P'
  · rw [if_pos hj, if_pos (e₀.extendSubtype_mem j hj)]
  · rw [if_neg hj, if_neg (e₀.extendSubtype_not_mem j hj)]

lemma sum_rows {κ ρ : Type} [Fintype κ] [Fintype ρ] (Y : ρ → κ → Bool) :
    ∑ j, #{i | Y i j = true} = ∑ i, #{j | Y i j = true} := by
  simp_rw [card_filter]; exact sum_comm

lemma card_split_sum {α κ : Type} [Fintype α] [Fintype κ] (p : α ⊕ κ → Bool) :
    #(univ.filter fun x => p x = true) = #(univ.filter fun a => p (.inl a) = true) +
      #(univ.filter fun b => p (.inr b) = true) := by
  simp only [card_filter, Fintype.sum_sum_type]

/-- The table with a prescribed square of the four classes. -/
def frameTable {α κ : Type} (s : α → Bool) (Y : α → κ → Bool) (Z : κ → κ → Bool) : Board (α ⊕ κ)
  | .inl i, .inl j => xor (s i) (s j)
  | .inl i, .inr j => Y i j
  | .inr i, .inl j => Y j i
  | .inr i, .inr j => Z i j

/-- The construction of Section 7.3: sizes A, B with room for the strips and for the corner. -/
theorem construct {α κ : Type} [Fintype α] [Fintype κ] [Nonempty κ] (s : α → Bool) {A B d : ℕ}
    (hA : #{i | s i = true} = A) (hB : #{i | s i = false} = B) (hAd : A ≤ d) (hBd : B ≤ d)
    (h1 : d ≤ B + Fintype.card κ) (h2 : d ≤ A + Fintype.card κ)
    (h3 : A * (d - B) + B * (d - A) ≤ Fintype.card κ * d)
    (h4 : Fintype.card κ * d ≤ A * (d - B) + B * (d - A) + Fintype.card κ ^ 2) :
    ∃ (Y : α → κ → Bool) (Z : κ → κ → Bool), Regular (frameTable s Y Z) d := by
  set c := Fintype.card κ with hc
  have c0 : 0 < c := Fintype.card_pos
  obtain ⟨Y, k, P, y1, y2⟩ := even_strip (κ := κ) (univ : Finset α)
    (fun i => if s i = true then d - B else d - A) (fun i => by split_ifs <;> omega)
  obtain ⟨k, P, hP, y2⟩ := even_normal (fun j => #{i | Y i j = true}) y2
  have M : ∑ j, #{i | Y i j = true} = A * (d - B) + B * (d - A) := by
    have hB' : #(univ.filter fun i => ¬ s i = true) = B := by
      simpa only [Bool.not_eq_true] using hB
    rw [sum_rows, sum_congr rfl y1, sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, hA, hB']
  have M' := even_sum _ y2
  rw [M, ← hc] at M'
  have kd : k ≤ d := by
    by_contra hn
    have := Nat.mul_le_mul_left c (show d + 1 ≤ k by omega)
    rw [mul_add, mul_one] at this; omega
  have ud (j : κ) : #{i | Y i j = true} ≤ d := by
    rw [y2 j]
    split_ifs with hj
    · by_contra hn
      have : k = d := by omega
      subst this
      have := card_pos.mpr ⟨j, hj⟩
      omega
    · omega
  have dk : d ≤ k + c := by
    by_contra hn
    have := Nat.mul_le_mul_left c (show k + c + 1 ≤ d by omega)
    rw [mul_add, mul_add, mul_one] at this
    rw [sq] at h4; omega
  obtain ⟨Z, l, Q, z1, z2⟩ := even_strip (κ := κ) (univ : Finset κ)
    (fun j => d - #{i | Y i j = true}) (fun j => by
      have := y2 j; rw [this]; omega)
  obtain ⟨l, Q, hQ, z2⟩ := even_normal (fun j => #{i | Z i j = true}) z2
  -- the demands are nearly constant too
  have w : ∃ (l' : ℕ) (Q' : Finset κ), #Q' < c ∧
      ∀ j, d - #{i | Y i j = true} = l' + if j ∈ Q' then 1 else 0 := by
    by_cases hP0 : k = d
    · refine ⟨0, ∅, by simpa using c0, fun j => ?_⟩
      have := y2 j; have := ud j; simp; omega
    · refine even_normal (P := Pᶜ) (k := d - k - 1) _ fun j => ?_
      have := y2 j
      rw [this]; by_cases hj : j ∈ P <;> simp [hj] <;> omega
  obtain ⟨l', Q', hQ', w⟩ := w
  obtain ⟨e, he⟩ := even_perm hQ hQ' z2 w (by
    rw [sum_rows, sum_congr rfl z1])
  have cx (b : Bool) : #(univ.filter fun j => xor b (s j) = true) = if b = true then B else A := by
    cases b
    · simpa using hA
    · simpa using hB
  have cx' (b : Bool) : #(univ.filter fun j => xor (s j) b = true) = if b = true then B else A := by
    simp_rw [Bool.xor_comm _ b]; exact cx b
  refine ⟨Y, fun i j => Z i (e j), ?_, ?_⟩
  · rintro (i | i)
    · have : #(row (frameTable s Y fun i j => Z i (e j)) (.inl i)) =
          #(univ.filter fun j => xor (s i) (s j) = true) + #(univ.filter fun j => Y i j = true) :=
        card_split_sum (frameTable s Y (fun i j => Z i (e j)) (.inl i))
      rw [this, y1 i (mem_univ _), cx]
      split_ifs <;> omega
    · have : #(row (frameTable s Y fun i j => Z i (e j)) (.inr i)) =
          #(univ.filter fun j => Y j i = true) + #(univ.filter fun j => Z i (e j) = true) :=
        card_split_sum (frameTable s Y (fun i j => Z i (e j)) (.inr i))
      have ez : #{j | Z i (e j) = true} = #{j | Z i j = true} := card_equiv e (by simp)
      rw [this, ez, z1 i (mem_univ _)]
      have := ud i; omega
  · rintro (j | j)
    · have : #(col (frameTable s Y fun i j => Z i (e j)) (.inl j)) =
          #(univ.filter fun i => xor (s i) (s j) = true) + #(univ.filter fun i => Y j i = true) :=
        card_split_sum (fun a => frameTable s Y (fun i j => Z i (e j)) a (.inl j))
      rw [this, y1 j (mem_univ _), cx']
      split_ifs <;> omega
    · have hc : #(col (frameTable s Y fun i j => Z i (e j)) (.inr j)) =
          #(univ.filter fun i => Y i j = true) + #(univ.filter fun i => Z i (e j) = true) :=
        card_split_sum (fun a => frameTable s Y (fun i j => Z i (e j)) a (.inr j))
      have := he j
      rw [hc, this]
      have := ud j; omega

end BallsMid
