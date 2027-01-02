module

public import Review.LawProperProof.Shapes
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-! The number of patterns on `m` ordered rows, by the recursion that removes
the last row. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Blocks

open Finset JSS.Proper
open scoped Classical

variable {G : Type*} [Fintype G] {m k : ℕ}

/-- Marks on `m` rows as marks on `m+1` rows. -/
def up : Mark (Fin m) G → Mark (Fin (m+1)) G
  | none => none
  | some none => some none
  | some (some (r,g)) => some (some (r.castSucc,g))

def down : Mark (Fin (m+1)) G → Mark (Fin m) G
  | none => none
  | some none => some none
  | some (some (r,g)) => if h : r.val < m then some (some (⟨r.val,h⟩,g)) else none

theorem down_up (x : Mark (Fin m) G) : down (up x) = x := by
  rcases x with _ | _ | ⟨r,g⟩
  · rfl
  · rfl
  · simp [up,down]

theorem up_down {x : Mark (Fin (m+1)) G} (h : ∀ r g, x = some (some (r,g)) → r.val < m) : up (down x) = x := by
  rcases x with _ | _ | ⟨r,g⟩
  · rfl
  · rfl
  · have := h r g rfl
    simp only [down,this,dite_true,up]
    rfl

theorem up_none {x : Mark (Fin m) G} : up x = none ↔ x = none := by
  rcases x with _ | _ | ⟨r,g⟩ <;> simp [up]

theorem up_zero {x : Mark (Fin m) G} : up x = some none ↔ x = some none := by
  rcases x with _ | _ | ⟨r,g⟩ <;> simp [up]

/-- The weight of a pattern, where a zero row counts `z`. -/
def zeros (z : ℕ) {α : Type} (f : α → Mark α G) (i : α) : ℕ := if f i = some none then z else 1

/-- The weighted number of patterns. -/
def number (G : Type*) [Fintype G] (z m k : ℕ) : ℕ :=
  ∑ f ∈ patterns (α := Fin m) (G := G) univ k, ∏ i, zeros z f i

/-- The marks that the last row can have. -/
def choices (f : Fin m → Mark (Fin m) G) (s : ℕ) : Finset (Mark (Fin m) G) :=
  {x | (∀ r g, x = some (some (r,g)) → f r = none) ∧ #(marked f) + (if x = none then 0 else 1) = s}

theorem marked_snoc (f : Fin m → Mark (Fin m) G) (x : Mark (Fin m) G) :
    #(marked (Fin.snoc (fun i => up (f i)) (up x) : Fin (m+1) → Mark (Fin (m+1)) G)) =
      #(marked f) + (if x = none then 0 else 1) := by
  unfold marked
  rw [card_filter,card_filter,Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,ne_eq,up_none]
  congr 1
  split <;> simp_all

theorem admissible_snoc (f : Fin m → Mark (Fin m) G) (x : Mark (Fin m) G) :
    Admissible univ (Fin.snoc (fun i => up (f i)) (up x) : Fin (m+1) → Mark (Fin (m+1)) G) ↔
      Admissible univ f ∧ ∀ r g, x = some (some (r,g)) → f r = none := by
  unfold Admissible
  constructor
  · intro h
    refine ⟨⟨fun i hi => (hi (mem_univ _)).elim,fun i r g e => ?_⟩,fun r g e => ?_⟩
    · have := h.2 i.castSucc r.castSucc g (by simp [e,up])
      rw [Fin.snoc_castSucc,up_none] at this
      exact ⟨mem_univ _,this.2.1,this.2.2⟩
    · have := h.2 (Fin.last m) r.castSucc g (by simp [e,up])
      rw [Fin.snoc_castSucc,up_none] at this
      exact this.2.2
  · rintro ⟨⟨_,h1⟩,h2⟩
    refine ⟨fun i hi => (hi (mem_univ _)).elim,fun i r g e => ?_⟩
    have key (y : Mark (Fin m) G) (hy : up y = some (some (r,g))) : ∃ r' : Fin m, r = r'.castSucc ∧
        y = some (some (r',g)) := by
      rcases y with _ | _ | ⟨r',g'⟩
      · simp [up] at hy
      · simp [up] at hy
      · simp only [up,Option.some.injEq,Prod.mk.injEq] at hy
        exact ⟨r',hy.1.symm,by rw [hy.2]⟩
    revert e
    refine Fin.lastCases ?_ (fun i => ?_) i
    · intro e
      rw [Fin.snoc_last] at e
      obtain ⟨r',rfl,hr⟩ := key _ e
      refine ⟨mem_univ _,Fin.castSucc_lt_last _,?_⟩
      rw [Fin.snoc_castSucc,up_none]
      exact h2 r' g hr
    · intro e
      rw [Fin.snoc_castSucc] at e
      obtain ⟨r',rfl,hr⟩ := key _ e
      obtain ⟨_,h3,h4⟩ := h1 i r' g hr
      refine ⟨mem_univ _,h3,?_⟩
      rw [Fin.snoc_castSucc,up_none]
      exact h4

theorem number_split (z s : ℕ) : number G z (m+1) s =
    ∑ f : Fin m → Mark (Fin m) G, if Admissible univ f then
      (∏ i, zeros z f i) * ∑ x ∈ choices f s, (if x = some none then z else 1) else 0 := by
  have h1 : (∑ f : Fin m → Mark (Fin m) G, if Admissible univ f then
      (∏ i, zeros z f i) * ∑ x ∈ choices f s, (if x = some none then z else 1) else 0) =
      ∑ p ∈ ({p | Admissible univ p.1 ∧ p.2 ∈ choices p.1 s} : Finset ((Fin m → Mark (Fin m) G) × Mark (Fin m) G)),
        (∏ i, zeros z p.1 i) * (if p.2 = some none then z else 1) := by
    rw [sum_filter,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro f _
    by_cases hf : Admissible univ f
    · simp only [hf,ite_true,true_and]
      rw [mul_sum,← sum_filter]
      apply sum_congr _ fun _ _ => rfl
      ext x; simp
    · simp [hf]
  rw [h1]
  unfold number
  symm
  refine sum_bij' (fun p _ => (Fin.snoc (fun i => up (p.1 i)) (up p.2) : Fin (m+1) → Mark (Fin (m+1)) G))
    (fun f _ => (fun i => down (f i.castSucc),down (f (Fin.last m)))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h2,h3⟩ := (mem_filter.mp hp).2
    obtain ⟨h3,h4⟩ := (mem_filter.mp h3).2
    exact mem_filter.mpr ⟨mem_univ _,(admissible_snoc _ _).mpr ⟨h2,h3⟩,(marked_snoc _ _).trans h4⟩
  · intro f hf
    obtain ⟨h2,h3⟩ := (mem_filter.mp hf).2
    have e : (Fin.snoc (fun i => up (down (f i.castSucc))) (up (down (f (Fin.last m)))) :
        Fin (m+1) → Mark (Fin (m+1)) G) = f := by
      funext i
      have hd (i : Fin (m+1)) : up (down (f i)) = f i := up_down fun r g h => by
        have := (h2.2 i r g h).2.1
        have := i.isLt
        have h4 : r.val < i.val := ‹r < i›
        omega
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last,hd]
      · rw [Fin.snoc_castSucc,hd]
    rw [← e] at h2 h3
    rw [admissible_snoc] at h2
    rw [marked_snoc] at h3
    exact mem_filter.mpr ⟨mem_univ _,h2.1,mem_filter.mpr ⟨mem_univ _,h2.2,h3⟩⟩
  · intro p _
    simp only [Fin.snoc_castSucc,Fin.snoc_last,down_up]
  · intro f hf
    obtain ⟨h2,_⟩ := (mem_filter.mp hf).2
    funext i
    have hd (i : Fin (m+1)) : up (down (f i)) = f i := up_down fun r g h => by
      have h4 : r.val < i.val := (h2.2 i r g h).2.1
      have := i.isLt
      omega
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last,hd]
    · rw [Fin.snoc_castSucc,hd]
  · intro p _
    rw [Fin.prod_univ_castSucc]
    simp only [zeros,Fin.snoc_castSucc,Fin.snoc_last,up_zero]

theorem choices_sum (z s : ℕ) (f : Fin m → Mark (Fin m) G) :
    (∑ x ∈ choices f (s+1), if x = some none then z else 1) =
      (if #(marked f) = s+1 then 1 else 0) + if #(marked f) = s then z + Fintype.card G * (m-s) else 0 := by
  unfold choices
  rw [sum_filter,Fintype.sum_option,Fintype.sum_option,Fintype.sum_prod_type]
  have hfree : #(marked f) + #{r | f r = none} = m := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun r => f r = none)
    rw [card_univ,Fintype.card_fin] at this
    have h2 : #(marked f) = #{r | ¬f r = none} := rfl
    omega
  congr 1
  · simp
  · by_cases h : #(marked f) = s
    · have h1 : #{r | f r = none} = m - s := by omega
      have h2 : (∑ x : Fin m, ∑ y : G, if (∀ r g, some (some (x,y)) = some (some (r,g)) → f r = none) ∧
          #(marked f) + (if (some (some (x,y)) : Mark (Fin m) G) = none then 0 else 1) = s + 1 then
          (if (some (some (x,y)) : Mark (Fin m) G) = some none then z else 1) else 0) =
          ∑ x : Fin m, if f x = none then Fintype.card G else 0 := by
        apply sum_congr rfl
        intro x _
        by_cases hx : f x = none <;> simp [h,hx]
      rw [h2,← sum_filter,sum_const,h1,smul_eq_mul,mul_comm (m-s)]
      simp [h]
    · simp [h]

theorem number_succ (z s : ℕ) :
    number G z (m+1) (s+1) = number G z m (s+1) + (z + Fintype.card G * (m-s)) * number G z m s := by
  rw [number_split]
  unfold number patterns
  rw [sum_filter,sum_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  rw [choices_sum]
  by_cases h : Admissible univ f
  · simp only [h,true_and,ite_true]
    split <;> split <;> ring
  · simp [h]

theorem number_zero (z m : ℕ) : number G z m 0 = 1 := by
  unfold number
  have : patterns (α := Fin m) (G := G) univ 0 = {fun _ => none} := by
    ext f
    rw [mem_singleton]
    unfold patterns
    rw [mem_filter,card_eq_zero]
    constructor
    · rintro ⟨_,_,h⟩
      funext i
      by_contra hi
      have : i ∈ marked f := mem_filter.mpr ⟨mem_univ _,hi⟩
      rw [h] at this
      exact notMem_empty _ this
    · rintro rfl
      exact ⟨mem_univ _,⟨fun _ _ => rfl,fun i r g h => by simp at h⟩,by simp [marked]⟩
  rw [this]
  simp [zeros]

theorem number_large (z : ℕ) {m k : ℕ} (h : m < k) : number G z m k = 0 := by
  unfold number
  apply sum_eq_zero
  intro f hf
  have h1 := (mem_filter.mp hf).2.2
  have h2 := card_le_univ (marked f)
  rw [Fintype.card_fin] at h2
  omega

/-- One multiplier and zero rows: add a zero row and put the zero rows in its block. -/
theorem number_bits (hG : Fintype.card G = 1) (m k : ℕ) :
    number G 1 m k = Nat.stirlingSecond (m+1) (m+1-k) := by
  induction m generalizing k with
  | zero =>
    rcases k with _ | k
    · rw [number_zero]; simp [Nat.stirlingSecond_self]
    · rw [number_large 1 (Nat.succ_pos k)]
      simp
  | succ m ih =>
    rcases k with _ | k
    · rw [number_zero]; simp [Nat.stirlingSecond_self]
    · rw [number_succ,hG,ih,ih]
      rcases Nat.lt_or_ge m k with h | h
      · have h1 : m + 1 + 1 - (k + 1) = 0 := by omega
        have h2 : m + 1 - (k + 1) = 0 := by omega
        have h3 : m + 1 - k = 0 := by omega
        rw [h1,h2,h3]
        simp
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
        have h1 : k + r + 1 + 1 - (k + 1) = r + 1 := by omega
        have h2 : k + r + 1 - (k + 1) = r := by omega
        have h3 : k + r + 1 - k = r + 1 := by omega
        have h4 : k + r - k = r := by omega
        rw [h1,h2,h3,h4,Nat.stirlingSecond_succ_succ (k+r+1) r]
        ring

/-- Two multipliers and no zero rows. -/
theorem number_signs (hG : Fintype.card G = 2) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    number G 0 m k = 2^k * Nat.stirlingSecond m (m-k) := by
  induction m, hm using Nat.le_induction generalizing k with
  | base =>
    rcases k with _ | k
    · rw [number_zero]; simp [Nat.stirlingSecond_self]
    · have : number G 0 (0+1) (k+1) = 0 := by
        rw [number_succ,number_large 0 (Nat.succ_pos k)]
        simp
      rw [this]
      simp
  | succ m hm ih =>
    rcases k with _ | k
    · rw [number_zero]; simp [Nat.stirlingSecond_self]
    · rw [number_succ,hG,ih,ih]
      rcases Nat.lt_or_ge k m with h | h
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_lt h
        have h1 : k + r + 1 + 1 - (k + 1) = r + 1 := by omega
        have h2 : k + r + 1 - (k + 1) = r := by omega
        have h3 : k + r + 1 - k = r + 1 := by omega
        rw [h1,h2,h3,Nat.stirlingSecond_succ_succ (k+r+1) r]
        ring
      · obtain ⟨m,rfl⟩ : ∃ m', m = m'+1 := ⟨m-1,by omega⟩
        have h1 : m + 1 + 1 - (k + 1) = 0 := by omega
        have h2 : m + 1 - (k + 1) = 0 := by omega
        have h3 : m + 1 - k = 0 := by omega
        rw [h1,h2,h3]
        simp

end JSS.Blocks
