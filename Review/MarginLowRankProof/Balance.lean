module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Balanced column sums maximize the number of completions

Moving two unequal column sums one step towards each other never lowers the
number of binary tables with given equal row sums. -/

noncomputable section
namespace MarginLowRank
open Finset
open scoped Classical

/-- The vector of the entries of a binary row. -/
def ind {n : ℕ} (x : Fin n → Bool) : Fin n → ℤ := fun j => if x j then 1 else 0

/-- The number of tables with u rows of sum a and column sums t. -/
def num {n : ℕ} (a : ℕ) : ℕ → (Fin n → ℤ) → ℕ
  | 0, t => if t = 0 then 1 else 0
  | u + 1, t => ∑ x : Fin n → Bool, if ∑ j, (x j).toNat = a then num a u (t - ind x) else 0

lemma sum_swap {n : ℕ} (p q : Fin n) (x : Fin n → Bool) :
    ∑ j, (x (Equiv.swap p q j)).toNat = ∑ j, (x j).toNat :=
  Equiv.sum_comp (Equiv.swap p q) fun j => (x j).toNat

lemma rows_swap {n : ℕ} (p q : Fin n) (f : (Fin n → Bool) → ℕ) :
    ∑ x : Fin n → Bool, f (x ∘ Equiv.swap p q) = ∑ x, f x :=
  (Equiv.arrowCongr (Equiv.swap p q) (Equiv.refl Bool)).sum_comp (fun x => f x) |> fun h => by
    rw [← h]
    apply sum_congr rfl
    intro x _
    congr 1

lemma num_swap {n : ℕ} (a u : ℕ) (p q : Fin n) (t : Fin n → ℤ) :
    num a u (t ∘ Equiv.swap p q) = num a u t := by
  induction u generalizing t with
  | zero =>
    have : t ∘ Equiv.swap p q = 0 ↔ t = 0 := by
      constructor
      · intro h
        funext j
        have := congrFun h (Equiv.swap p q j)
        simpa using this
      · rintro rfl; rfl
    simp only [num, this]
  | succ u ih =>
    simp only [num]
    rw [← rows_swap p q]
    apply sum_congr rfl
    intro x _
    have : t ∘ Equiv.swap p q - ind (x ∘ Equiv.swap p q) = (t - ind x) ∘ Equiv.swap p q := by
      funext j; simp [ind]
    rw [this, ih]
    simp only [Function.comp, sum_swap]

/-- One balancing step. -/
def move {n : ℕ} (p q : Fin n) (t : Fin n → ℤ) : Fin n → ℤ := t - Pi.single p 1 + Pi.single q 1

theorem num_move {n : ℕ} (a u : ℕ) {p q : Fin n} (hpq : p ≠ q) (t : Fin n → ℤ) (h : t q < t p) :
    num a u t ≤ num a u (move p q t) := by
  induction u generalizing t with
  | zero =>
    have : t ≠ 0 := by rintro rfl; simp at h
    simp [num, this]
  | succ u ih =>
    -- combine each row with its reflection
    have two : ∀ f : (Fin n → Bool) → ℕ,
        2 * ∑ x, f x = ∑ x, (f x + f (x ∘ Equiv.swap p q)) := by
      intro f; rw [sum_add_distrib, rows_swap, two_mul]
    have key : 2 * num a (u + 1) t ≤ 2 * num a (u + 1) (move p q t) := by
      simp only [num]
      rw [two, two]
      apply sum_le_sum
      intro x _
      simp only [Function.comp_def, sum_swap]
      split_ifs with hx
      swap
      · exact le_rfl
      set y : Fin n → Bool := fun j => x (Equiv.swap p q j) with hy
      have yp : y p = x q := by simp [hy]
      have yq : y q = x p := by simp [hy]
      have yj : ∀ j, j ≠ p → j ≠ q → y j = x j := by
        intro j h1 h2; simp [hy, Equiv.swap_apply_of_ne_of_ne h1 h2]
      by_cases e : x p = x q
      · have yx : y = x := by
          funext j
          by_cases h1 : j = p
          · subst h1; rw [yp, e]
          by_cases h2 : j = q
          · subst h2; rw [yq, e]
          exact yj j h1 h2
        rw [yx]
        have hm : move p q t - ind x = move p q (t - ind x) := by
          funext j; simp only [move, Pi.add_apply, Pi.sub_apply]; ring
        rw [hm]
        have := ih (t - ind x) (by simp only [Pi.sub_apply, ind, e]; linarith)
        omega
      · -- the two mixed rows
        have mixed : ∀ x y : Fin n → Bool, x p = true → x q = false → y p = false → y q = true →
            (∀ j, j ≠ p → j ≠ q → y j = x j) →
            num a u (t - ind x) + num a u (t - ind y) ≤
              num a u (move p q t - ind x) + num a u (move p q t - ind y) := by
          intro x y x1 x2 y1 y2 hj
          have e1 : t - ind x = move p q t - ind y := by
            funext j
            by_cases h1 : j = p
            · subst h1; simp [move, ind, x1, y1, Pi.single_eq_of_ne hpq]
            by_cases h2 : j = q
            · subst h2; simp [move, ind, x2, y2, Pi.single_eq_of_ne h1]
            simp [move, ind, hj j h1 h2, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
          have e2 : num a u (t - ind y) ≤ num a u (move p q t - ind x) := by
            have vp : (t - ind y) p = t p := by simp [ind, y1]
            have vq : (t - ind y) q = t q - 1 := by simp [ind, y2]
            have tw : move p q t - ind x = move p q (move p q (t - ind y)) := by
              funext j
              by_cases h1 : j = p
              · subst h1; simp [move, ind, x1, y1, Pi.single_eq_of_ne hpq]
              by_cases h2 : j = q
              · subst h2; simp [move, ind, x2, y2, Pi.single_eq_of_ne h1]
              simp [move, ind, hj j h1 h2, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
            by_cases g : t q + 1 < t p
            · rw [tw]
              refine (ih _ (by rw [vp, vq]; linarith)).trans (ih _ ?_)
              have : move p q (t - ind y) p = t p - 1 := by
                simp [move, ind, y1, Pi.single_eq_of_ne hpq]
              rw [this]
              have : move p q (t - ind y) q = t q := by
                simp [move, ind, y2, Pi.single_eq_of_ne hpq.symm]
              rw [this]; linarith
            · have g' : t p = t q + 1 := by linarith
              have : move p q t - ind x = (t - ind y) ∘ Equiv.swap p q := by
                funext j
                by_cases h1 : j = p
                · subst h1
                  simp [move, ind, x1, y2, Pi.single_eq_of_ne hpq, g']
                by_cases h2 : j = q
                · subst h2
                  simp [move, ind, x2, y1, Pi.single_eq_of_ne h1, g']
                simp [move, ind, hj j h1 h2, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2,
                  Equiv.swap_apply_of_ne_of_ne h1 h2]
              rw [this, num_swap]
          rw [e1]; omega
        cases hp : x p <;> cases hq : x q
        · exact absurd (hp.trans hq.symm) e
        · have := mixed y x (yp.trans hq) (yq.trans hp) hp hq fun j h1 h2 => (yj j h1 h2).symm
          omega
        · exact mixed x y hp hq (yp.trans hq) (yq.trans hp) yj
        · exact absurd (hp.trans hq.symm) e
    omega

/-- Some vector with entries differing by at most one has at least as many completions. -/
theorem exists_balanced {n : ℕ} (a u : ℕ) (t : Fin n → ℤ) :
    ∃ s : Fin n → ℤ, ∑ j, s j = ∑ j, t j ∧ (∀ i j, s i ≤ s j + 1) ∧ num a u t ≤ num a u s := by
  generalize hk : (∑ j, t j ^ 2).toNat = k
  induction k using Nat.strong_induction_on generalizing t with
  | _ k ih =>
  by_cases h : ∀ i j, t i ≤ t j + 1
  · exact ⟨t, rfl, h, le_rfl⟩
  push Not at h
  obtain ⟨p, q, hpq⟩ := h
  have ne : p ≠ q := by rintro rfl; linarith
  have m1 : ∑ j, move p q t j = ∑ j, t j := by
    simp [move, sum_add_distrib, sum_sub_distrib]
  have m2 : ∑ j, move p q t j ^ 2 = ∑ j, t j ^ 2 - 2 * (t p - t q - 1) := by
    have pt : ∀ j, move p q t j ^ 2 = t j ^ 2 + (Pi.single p (-2 * t p + 1) : Fin n → ℤ) j +
        (Pi.single q (2 * t q + 1) : Fin n → ℤ) j := by
      intro j
      by_cases h1 : j = p
      · subst h1; simp [move, Pi.single_eq_of_ne ne]; ring
      by_cases h2 : j = q
      · subst h2; simp [move, Pi.single_eq_of_ne h1]; ring
      simp [move, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
    simp only [pt, sum_add_distrib, sum_pi_single', mem_univ, ite_true]
    simp
    ring
  have nn : 0 ≤ ∑ j, move p q t j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨s, s1, s2, s3⟩ := ih _ (by rw [← hk]; omega) (move p q t) rfl
  exact ⟨s, s1.trans m1, s2, (num_move a u ne t (by linarith)).trans s3⟩

end MarginLowRank
