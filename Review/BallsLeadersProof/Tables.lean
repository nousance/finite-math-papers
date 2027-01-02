module

public import Review.BallsLeadersProof.Same
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

/-! The tables X_j and the table of two switches that share one line. -/

noncomputable section
namespace BallsLeaders
open Finset BallsWeights
open BallsSigns (Table)
open BallsConc (HalfFull errs Best mem_errs blocks switched Half Copy place tr all_rows)
open scoped Classical
open BallsRect (A Q P z shared)

variable {r n h : ℕ}

theorem center_blocks (h : ℕ) : center (2 * h) = blocks h := by
  funext i j; unfold center blocks; rw [Nat.mul_div_cancel_left h (by norm_num : 0 < 2)]

/-- Two colorings with classes of equal sizes differ by a permutation. -/
theorem recolor {C : Type} (c c' : Fin n → C) (eq : ∀ x, #{i | c i = x} = #{i | c' i = x}) :
    ∃ g : Equiv.Perm (Fin n), ∀ i, c' (g i) = c i := by
  have e (x : C) : Nonempty ({i // c i = x} ≃ {i // c' i = x}) :=
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact eq x)⟩
  exact ⟨Equiv.ofFiberEquiv fun x => (e x).some, fun i => Equiv.ofFiberEquiv_map _ i⟩

/-- Sets with half of their 2k lines in each block differ by a permutation that keeps the blocks. -/
theorem move_half {k : ℕ} {I I' : Finset (Fin (2 * h))} (hI : Half h k I) (hI' : Half h k I') :
    ∃ g : Equiv.Perm (Fin (2 * h)), ∀ i, ((g i).val < h ↔ i.val < h) ∧ (g i ∈ I' ↔ i ∈ I) := by
  have count (I : Finset (Fin (2 * h))) (hI : Half h k I) (x : Bool × Bool) :
      #{i : Fin (2 * h) | (decide (i.val < h), decide (i ∈ I)) = x} = if x.2 then k else h - k := by
    have a : #{i : Fin (2 * h) | i.val < h} = h := by rw [Fin.card_filter_val_lt]; omega
    have b : #{i : Fin (2 * h) | ¬ i.val < h} = h := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * h)))) (fun i => i.val < h)
      rw [a, card_univ, Fintype.card_fin] at this; omega
    have a' := card_filter_add_card_filter_not (s := ({i | i.val < h} : Finset (Fin (2 * h)))) (fun i => i ∈ I)
    have b' := card_filter_add_card_filter_not (s := ({i | ¬ i.val < h} : Finset (Fin (2 * h)))) (fun i => i ∈ I)
    rw [filter_filter, filter_filter, a] at a'
    rw [filter_filter, filter_filter, b] at b'
    have c1 : #{i : Fin (2 * h) | i.val < h ∧ i ∈ I} = k := by
      rw [← hI.1]; congr 1; ext i; simp [and_comm]
    have c2 : #{i : Fin (2 * h) | ¬ i.val < h ∧ i ∈ I} = k := by
      rw [← hI.2]; congr 1; ext i; simp [and_comm]
    obtain ⟨u, v⟩ := x
    cases u <;> cases v <;> simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not, if_true, Bool.false_eq_true,
      if_false] <;> omega
  obtain ⟨g, hg⟩ := recolor (fun i : Fin (2 * h) => (decide (i.val < h), decide (i ∈ I)))
    (fun i => (decide (i.val < h), decide (i ∈ I'))) fun x => by
      have a := (count I hI x).trans (count I' hI' x).symm; convert a
  refine ⟨g, fun i => ?_⟩
  have := hg i
  simpa only [Prod.mk.injEq, decide_eq_decide] using this

theorem switched_same {k k' : ℕ} {I I' J J' : Finset (Fin (2 * h))} (hI : Half h k I) (hI' : Half h k I')
    (hJ : Half h k' J) (hJ' : Half h k' J') : Same (switched h I J) (switched h I' J') := by
  obtain ⟨e, he⟩ := move_half hI hI'
  obtain ⟨f, hf⟩ := move_half hJ hJ'
  exact ⟨e, f, fun i j => by simp only [switched, blocks, (he i).1, (he i).2, (hf j).1, (hf j).2]⟩

/-- Balanced errors at balanced signs make a half-full table. -/
theorem half_of_balanced {X : Table n} {s t : Fin n → Bool} (hs : 2 * #{i | s i = true} = n)
    (ht : 2 * #{k | t k = true} = n) (hB : BallsConc.Balanced (errs X s t) s t) : HalfFull X := by
  have key {X : Table n} {s t : Fin n → Bool} (ht : 2 * #{k | t k = true} = n)
      (hB : ∀ i, #{k | (i, k) ∈ errs X s t ∧ t k = true} = #{k | (i, k) ∈ errs X s t ∧ t k = false}) (i : Fin n) :
      2 * #{k | X i k = true} = n := by
    have b := hB i
    simp only [mem_errs] at b
    have c1 := BallsConc.split_card (fun k => t k) (univ : Finset (Fin n)) true
    have c2 := BallsConc.split_card (fun k => t k) (univ.filter fun k => X i k = true) true
    have c3 := BallsConc.split_card (fun k => X i k) (univ.filter fun k => t k = true) true
    have c4 := BallsConc.split_card (fun k => X i k) (univ.filter fun k => t k = false) true
    rw [card_univ, Fintype.card_fin] at c1
    rw [filter_filter, filter_filter] at c2 c3 c4
    simp only [Bool.not_true] at c1 c2 c3 c4
    have d1 : #{k | t k = true ∧ X i k = true} = #{k | X i k = true ∧ t k = true} := by simp_rw [and_comm]
    have d2 : #{k | t k = false ∧ X i k = true} = #{k | X i k = true ∧ t k = false} := by simp_rw [and_comm]
    cases hsi : s i
    · have e1 : #{k | X i k ≠ xor (s i) (t k) ∧ t k = true} = #{k | t k = true ∧ X i k = false} := by
        congr 1; ext k; simp only [mem_filter, mem_univ, true_and, hsi]; cases X i k <;> cases t k <;> simp
      have e2 : #{k | X i k ≠ xor (s i) (t k) ∧ t k = false} = #{k | X i k = true ∧ t k = false} := by
        congr 1; ext k; simp only [mem_filter, mem_univ, true_and, hsi]; cases X i k <;> cases t k <;> simp
      rw [e1, e2] at b; omega
    · have e1 : #{k | X i k ≠ xor (s i) (t k) ∧ t k = true} = #{k | X i k = true ∧ t k = true} := by
        congr 1; ext k; simp only [mem_filter, mem_univ, true_and, hsi]; cases X i k <;> cases t k <;> simp
      have e2 : #{k | X i k ≠ xor (s i) (t k) ∧ t k = false} = #{k | t k = false ∧ X i k = false} := by
        congr 1; ext k; simp only [mem_filter, mem_univ, true_and, hsi]; cases X i k <;> cases t k <;> simp
      rw [e1, e2] at b; omega
  refine ⟨key ht hB.1, key (X := fun j i => X i j) (s := t) (t := s) hs fun k => ?_⟩
  have := hB.2 k
  rw [← BallsConc.tr_errs]
  simpa only [BallsConc.mem_tr] using this

def bs (h : ℕ) (i : Fin (2 * h)) : Bool := decide (i.val < h)
def bt (h : ℕ) (j : Fin (2 * h)) : Bool := !decide (j.val < h)

theorem bs_half (h : ℕ) : 2 * #{i | bs h i = true} = 2 * h := by
  simp only [bs, decide_eq_true_eq]; rw [Fin.card_filter_val_lt]; omega

theorem bt_half (h : ℕ) : 2 * #{i | bt h i = true} = 2 * h := by
  have := BallsConc.split_card (bs h) (univ : Finset (Fin (2 * h))) true
  rw [card_univ, Fintype.card_fin] at this
  have a := bs_half h
  have e : #{i | bt h i = true} = #{i | bs h i = !true} := by congr 1
  rw [e]; omega

theorem switched_half {k : ℕ} {I J : Finset (Fin (2 * h))} (hI : Half h k I) (hJ : Half h 1 J) :
    HalfFull (switched h I J) := by
  refine half_of_balanced (bs_half h) (bt_half h) ?_
  have e : errs (switched h I J) (bs h) (bt h) = I ×ˢ J := BallsConc.block_errs h I J
  rw [e]
  have sw {S : Finset (Fin (2 * h))} (p : Fin (2 * h) → Prop) [DecidablePred p] {m : ℕ} (hm : #{k ∈ S | p k} = m) :
      #{k | k ∈ S ∧ p k} = m := by
    rw [← hm]; congr 1; ext k; simp
  constructor
  · intro i
    simp only [mem_product, bt, Bool.not_eq_true', decide_eq_false_iff_not, Bool.not_eq_false', decide_eq_true_eq]
    by_cases hi : i ∈ I
    · simp only [hi, true_and]; rw [sw _ hJ.1, sw _ hJ.2]
    · simp [hi]
  · intro j
    simp only [mem_product, bs, decide_eq_false_iff_not, decide_eq_true_eq]
    by_cases hj : j ∈ J
    · simp only [hj, and_true]; rw [sw _ hI.1, sw _ hI.2]
    · simp [hj]

/-- The rows of X_j that are turned: the first k of each block. -/
def rowsOf (h k : ℕ) : Finset (Fin (2 * h)) := {i | i.val % h < k}

theorem rows_half {k : ℕ} (hk : k ≤ h) : Half h k (rowsOf h k) := by
  rcases Nat.eq_zero_or_pos h with rfl | h0
  · obtain rfl : k = 0 := by omega
    constructor <;> refine card_eq_zero.mpr (eq_empty_of_forall_notMem fun i => i.elim0)
  constructor
  · refine Eq.trans (card_nbij' (t := range k) (fun i => i.val) (fun x => if hx : x < 2 * h then ⟨x, hx⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_) (card_range k)
    · intro i hi
      simp only [rowsOf, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
      rw [Nat.mod_eq_of_lt hi.2] at hi
      simpa using hi.1
    · intro x hx
      have hx : x < k := by simpa using hx
      have : x < 2 * h := by omega
      simp only [rowsOf, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, this, dite_true]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · intro i _; simp
    · intro x hx
      have hx : x < k := by simpa using hx
      have : x < 2 * h := by omega
      simp [this]
  · refine Eq.trans (card_nbij' (t := range k) (fun i => i.val - h) (fun x => if hx : x + h < 2 * h then ⟨x + h, hx⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_) (card_range k)
    · intro i hi
      simp only [rowsOf, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
      have := i.isLt
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hi
      simpa using hi.1
    · intro x hx
      have hx : x < k := by simpa using hx
      have : x + h < 2 * h := by omega
      simp only [rowsOf, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, this, dite_true]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · intro i hi
      simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hi
      have := i.isLt
      have e : i.val - h + h = i.val := by omega
      simp [e]
    · intro x hx
      have hx : x < k := by simpa using hx
      have : x + h < 2 * h := by omega
      simp [this]

/-- X_j of order n: the first j/2 rows of each block and the first column of each block are turned. -/
def turned (n j : ℕ) : Table n := fun i k =>
  if i.val % (n / 2) < j / 2 ∧ k.val % (n / 2) < 1 then !center n i k else center n i k

theorem turned_eq (h k : ℕ) : turned (2 * h) (2 * k) = switched h (rowsOf h k) (rowsOf h 1) := by
  funext i j
  unfold turned switched rowsOf
  rw [center_blocks, Nat.mul_div_cancel_left h (by norm_num : 0 < 2), Nat.mul_div_cancel_left k (by norm_num : 0 < 2)]
  simp only [mem_filter, mem_univ, true_and]

theorem any_rect {k : ℕ} (hk : k ≤ h) (I J : Finset (Fin (2 * h)))
    (hI : #{i ∈ I | i.val < h} = k) (hI' : #{i ∈ I | ¬ i.val < h} = k)
    (hJ : #{j ∈ J | j.val < h} = 1) (hJ' : #{j ∈ J | ¬ j.val < h} = 1) :
    Same (fun i j => if i ∈ I ∧ j ∈ J then !center (2 * h) i j else center (2 * h) i j) (turned (2 * h) (2 * k)) := by
  rw [turned_eq, center_blocks]
  have h1 : 1 ≤ h := by
    obtain ⟨j, hj⟩ := card_pos.mp (show 0 < #{j ∈ J | j.val < h} by omega)
    have := (mem_filter.mp hj).2; omega
  exact switched_same ⟨hI, hI'⟩ (rows_half hk) ⟨hJ, hJ'⟩ (rows_half h1)

theorem turned_zero (n : ℕ) : turned n 0 = center n := by funext i j; simp [turned]

end BallsLeaders
