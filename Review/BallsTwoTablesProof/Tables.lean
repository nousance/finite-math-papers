module

public import Review.BallsTwoTablesProof.Search

@[expose] public section

/-! # The two tables of the figure -/

noncomputable section
namespace BallsTwo
open Finset BallsMove BallsSw
open scoped Classical

def m1 : Fin 12 → ℕ := ![496, 752, 1264, 2288, 271, 527, 1039, 2063, 1809, 2850, 3396, 3720]
def m2 : Fin 12 → ℕ := ![992, 3296, 992, 3296, 992, 31, 31, 31, 3093, 789, 3338, 3594]

lemma full12 : ∀ j : Fin 12, (4095 : ℕ).testBit j = true := by decide +kernel
lemma low8 : ∀ j : Fin 12, (255 : ℕ).testBit j = decide (j.val < 8) := by decide +kernel

lemma s1 : dfs 12 4095 (List.ofFn m1) 4095 4095 0 0 = 22238 := by decide +kernel
lemma s2 : dfs 12 4095 (List.ofFn m2) 4095 4095 0 0 = 35524 := by decide +kernel
lemma t1 : dfs 12 4095 (List.ofFn fun i : Fin 12 => if i.val < 8 then m1 i else 0) 255 255 0 0 = 9522 := by decide +kernel
lemma t2 : dfs 12 4095 (List.ofFn fun i : Fin 12 => if i.val < 8 then m2 i else 0) 255 255 0 0 = 6050 := by decide +kernel

lemma reg {x : Fin 12 → ℕ} (h : (∀ i, #{j : Fin 12 | (x i).testBit j = true} = 5) ∧ ∀ j : Fin 12, #{i | (x i).testBit j = true} = 5) :
    Regular (table x) 5 := h

lemma r1 : Regular (table m1) 5 := ⟨fun i => by
  have : ∀ i, pop 12 (m1 i) = 5 := by decide +kernel
  have h := this i; rw [pop_card] at h; exact h, fun j => by
  have : ∀ j : Fin 12, (∑ i, ((m1 i).testBit j).toNat) = 5 := by decide +kernel
  have h := this j
  unfold col table; rw [card_filter, ← h]; exact sum_congr rfl fun i _ => by cases (m1 i).testBit j <;> rfl⟩

lemma r2 : Regular (table m2) 5 := ⟨fun i => by
  have : ∀ i, pop 12 (m2 i) = 5 := by decide +kernel
  have h := this i; rw [pop_card] at h; exact h, fun j => by
  have : ∀ j : Fin 12, (∑ i, ((m2 i).testBit j).toNat) = 5 := by decide +kernel
  have h := this j
  unfold col table; rw [card_filter, ← h]; exact sum_congr rfl fun i _ => by cases (m2 i).testBit j <;> rfl⟩

lemma count_all {x : Fin 12 → ℕ} (h : Regular (table x) 5) {N : ℕ} (s : dfs 12 4095 (List.ofFn x) 4095 4095 0 0 = 2 * N) :
    ball 1 (table x) = 1 + N := by
  have a := all_moves full12 h
  rw [ball_eq (instDecidableEqFin 12) h]; omega

lemma inside_same {n d : ℕ} {X : Table n} (h : Regular X d) (R : Table n → Prop) :
    #{Y : Table n | (∀ i, #{j | Y i j = true} = #{j | X i j = true}) ∧ (∀ j, #{i | Y i j = true} = #{i | X i j = true}) ∧
      (difference Y X).rank ≤ 1 ∧ Y ≠ X ∧ R Y} = #{Y ∈ changes X d | R Y} := by
  congr 1; ext Y
  have hd : difference Y X = realTable Y - realTable X := by ext i j; simp [difference, realTable]
  simp only [mem_filter, mem_univ, true_and, changes, hd]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨fun i => (h1 i).trans (h.1 i), fun j => (h2 j).trans (h.2 j)⟩, h4, h3⟩, h5⟩
  · rintro ⟨⟨h1, h4, h3⟩, h5⟩
    exact ⟨fun i => (h1.1 i).trans (h.1 i).symm, fun j => (h1.2 j).trans (h.2 j).symm, h3, h4, h5⟩

lemma count_in' {n F e K : ℕ} (hF : ∀ j : Fin n, F.testBit j = true) (f : ∀ j : Fin n, K.testBit j = decide (j.val < e))
    {x : Fin n → ℕ} {d : ℕ} (h : Regular (table x) d) {N : ℕ}
    (s : dfs n F (List.ofFn fun i : Fin n => if i.val < e then x i else 0) K K 0 0 = 2 * N) :
    #{Y : Table n | (∀ i, #{j | Y i j = true} = #{j | table x i j = true}) ∧ (∀ j, #{i | Y i j = true} = #{i | table x i j = true}) ∧
      (difference Y (table x)).rank ≤ 1 ∧ Y ≠ table x ∧ ∀ i j : Fin n, ¬ (i.val < e ∧ j.val < e) → Y i j = table x i j} = N := by
  have a := inside_moves hF f h
  rw [s] at a
  have b := inside_same h fun Y => ∀ i j : Fin n, ¬ (i.val < e ∧ j.val < e) → Y i j = table x i j
  refine Eq.trans ?_ (b.trans (Eq.trans ?_ (Nat.eq_of_mul_eq_mul_left (by norm_num) a)))
  · congr!
  · congr!

end BallsTwo
