module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic

@[expose] public section

/-! # Folding the tail of a vector into one coordinate -/

noncomputable section
namespace FiniteMath.Boundary.Objection

open Finset
open scoped Classical

abbrev Signs (n : ℕ) := Fin n → Bool

variable {n : ℕ}

def sign (a : Signs n) : Fin n → ℝ := fun i => if a i then 1 else -1

def atom (v : Fin n → ℝ) : ℝ :=
  ((univ.filter fun a : Signs n => ∑ i, sign a i * v i = 0).card : ℝ) / 2^n

def fold (r : ℕ) (b : Signs n) (v : Fin n → ℝ) : Fin n → ℝ := fun i =>
  if i.val + 1 < r then v i
  else if i.val + 1 = r then v i + ∑ j with r ≤ j.val, sign b j * v j
  else 0

def relative (r : ℕ) (c : Signs n) : Signs n := fun j => decide (∀ i : Fin n, i.val + 1 = r → c j = c i)

/-- Keep the first `r` signs of `a` and replace the others by `b` relative to the pivot `p`. -/
def glue (r : ℕ) (p : Fin n) (a b : Signs n) : Signs n := fun i => if i.val < r then a i else a p == b i

theorem sign_beq (s t : Bool) : (if (s == t) = true then (1:ℝ) else -1) =
    (if s then 1 else -1) * (if t then 1 else -1) := by
  cases s <;> cases t <;> norm_num

theorem fold_dot (r : ℕ) (p : Fin n) (hp : p.val + 1 = r) (a b : Signs n) (v : Fin n → ℝ) :
    ∑ i, sign a i * fold r b v i = ∑ i, sign (glue r p a b) i * v i := by
  have h1 (i : Fin n) : sign a i * fold r b v i = (if i.val < r then sign a i * v i else 0) +
      if i = p then sign a p * ∑ j with r ≤ j.val, sign b j * v j else 0 := by
    unfold fold
    by_cases hi : i = p
    · subst i
      rw [ite_eq_right (by omega), ite_eq_left hp, ite_eq_left (by omega), ite_eq_left rfl]
      ring
    · have : i.val ≠ p.val := fun h => hi (Fin.ext h)
      rw [ite_eq_right (c := i = p) hi, add_zero]
      by_cases hr : i.val < r
      · rw [ite_eq_left (by omega), ite_eq_left hr]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hr, mul_zero]
  have h2 (i : Fin n) : sign (glue r p a b) i * v i = (if i.val < r then sign a i * v i else 0) +
      if r ≤ i.val then sign a p * (sign b i * v i) else 0 := by
    unfold sign glue
    by_cases hr : i.val < r
    · simp only [ite_eq_left hr, ite_eq_right (show ¬ r ≤ i.val by omega), add_zero]
    · simp only [ite_eq_right hr, ite_eq_left (show r ≤ i.val by omega), sign_beq, zero_add, mul_assoc]
  rw [sum_congr rfl fun i _ => h1 i, sum_congr rfl fun i _ => h2 i, sum_add_distrib, sum_add_distrib,
    sum_ite_eq' univ p, ite_eq_left (mem_univ p), mul_sum, sum_filter]

/-- Exchange the tails. -/
def swap (r : ℕ) (p : Fin n) (x : Signs n × Signs n) : Signs n × Signs n :=
  (glue r p x.1 x.2, fun i => if i.val < r then x.2 i else x.1 p == x.1 i)

theorem swap_swap (r : ℕ) (p : Fin n) (hp : p.val < r) : Function.Involutive (swap (n := n) r p) := by
  rintro ⟨a, b⟩
  have hc (s t : Bool) : (s == (s == t)) = t := by cases s <;> cases t <;> rfl
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change (if i.val < r then (if i.val < r then a i else a p == b i)
      else (if p.val < r then a p else a p == b p) == (if i.val < r then b i else a p == a i)) = a i
    by_cases hi : i.val < r
    · rw [ite_eq_left hi, ite_eq_left hi]
    · rw [ite_eq_right hi, ite_eq_left hp, ite_eq_right hi, hc]
  · change (if i.val < r then (if i.val < r then b i else a p == a i)
      else (if p.val < r then a p else a p == b p) == (if i.val < r then a i else a p == b i)) = b i
    by_cases hi : i.val < r
    · rw [ite_eq_left hi, ite_eq_left hi]
    · rw [ite_eq_right hi, ite_eq_left hp, ite_eq_right hi, hc]

theorem card_signs : (univ : Finset (Signs n)).card = 2^n := by
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

theorem atom_sum (v : Fin n → ℝ) :
    atom v = (∑ a : Signs n, if ∑ i, sign a i * v i = 0 then (1:ℝ) else 0) / 2^n := by
  rw [atom, card_filter]
  push_cast
  rfl

theorem fold_average (r : ℕ) (hr : 1 ≤ r) (hn : r ≤ n) (v : Fin n → ℝ) :
    atom v = (∑ b : Signs n, atom (fold r b v)) / 2^n := by
  let p : Fin n := ⟨r-1, by omega⟩
  have hp : p.val + 1 = r := Nat.sub_add_cancel hr
  let F : Signs n → ℝ := fun a => if ∑ i, sign a i * v i = 0 then (1:ℝ) else 0
  have h : ∑ b : Signs n, ∑ a : Signs n, F (glue r p a b) = 2^n * ∑ a : Signs n, F a := by
    calc _ = ∑ x : Signs n × Signs n, F (glue r p x.1 x.2) := by
          rw [Fintype.sum_prod_type_right]
      _ = ∑ x : Signs n × Signs n, F x.1 :=
          Equiv.sum_comp (swap_swap (n := n) r p (by omega)).toPerm fun x => F x.1
      _ = _ := by
          rw [Fintype.sum_prod_type_right]
          change ∑ _b : Signs n, ∑ a : Signs n, F a = _
          rw [sum_const, card_signs, nsmul_eq_mul]
          push_cast
          rfl
  have hb (b : Signs n) : atom (fold r b v) = (∑ a : Signs n, F (glue r p a b)) / 2^n := by
    rw [atom_sum]
    simp only [fold_dot r p hp]
    rfl
  rw [sum_congr rfl fun b _ => hb b, ← sum_div, h, atom_sum, mul_div_cancel_left₀ _ (by positivity)]

theorem atom_pos {v : Fin n → ℝ} {c : Signs n} (hc : ∑ i, sign c i * v i = 0) : 0 < atom v :=
  div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hc⟩⟩)) (by positivity)

theorem sign_not (c : Signs n) (i : Fin n) : sign (fun j => !c j) i = -sign c i := by
  change (if (!c i) = true then (1:ℝ) else -1) = -(if c i then 1 else -1)
  cases c i <;> norm_num

theorem fold_prefix (r : ℕ) (hr : 1 ≤ r) (hn : r ≤ n) (v : Fin n → ℝ) (c : Signs n)
    (hc : ∑ i, sign c i * v i = 0) : (1/2)^(r-1) ≤ atom (fold r (relative r c) v) := by
  let p : Fin n := ⟨r-1, by omega⟩
  have hp : p.val + 1 = r := Nat.sub_add_cancel hr
  have hrel (j : Fin n) : relative r c j = (c j == c p) := by
    unfold relative
    have : (∀ i : Fin n, i.val + 1 = r → c j = c i) ↔ c j = c p :=
      ⟨fun h => h p hp, fun h i hi => h.trans (congrArg c (Fin.ext (by omega)))⟩
    rw [Bool.eq_iff_iff, decide_eq_true_iff, this, beq_iff_eq]
  let g : Bool × (Fin (n-r) → Bool) → Signs n := fun x i =>
    if h : i.val < r then x.1 == c i else x.2 ⟨i.val - r, by omega⟩
  have hg : Function.Injective g := by
    rintro ⟨s, x⟩ ⟨t, y⟩ h
    have h1 : (s == c p) = (t == c p) := by
      have := congrFun h p
      simpa only [g, dite_eq_left (show p.val < r by omega)] using this
    have h2 : s = t := by
      revert h1
      cases s <;> cases t <;> cases c p <;> decide
    subst t
    refine Prod.ext rfl (funext fun k => ?_)
    have := congrFun h ⟨r + k.val, by omega⟩
    simpa only [g, dite_eq_right (show ¬ r + k.val < r by omega), Nat.add_sub_cancel_left] using this
  have hz (x) : ∑ i, sign (g x) i * fold r (relative r c) v i = 0 := by
    rw [fold_dot r p hp]
    have he : glue r p (g x) (relative r c) = fun i => x.1 == c i := by
      funext i
      unfold glue
      by_cases hi : i.val < r
      · rw [ite_eq_left hi]
        exact dite_eq_left hi
      · rw [ite_eq_right hi, hrel, show g x p = (x.1 == c p) from dite_eq_left (by omega)]
        cases x.1 <;> cases c p <;> cases c i <;> rfl
    rw [he]
    cases x.1
    · rw [show (fun i => false == c i) = fun i => !c i from funext fun i => by cases c i <;> rfl]
      rw [sum_congr rfl fun i _ => by rw [sign_not, neg_mul], sum_neg_distrib, hc, neg_zero]
    · rw [show (fun i => true == c i) = c from funext fun i => by cases c i <;> rfl]
      exact hc
  have hcard : 2 * 2^(n-r) ≤ (univ.filter fun a : Signs n =>
      ∑ i, sign a i * fold r (relative r c) v i = 0).card := by
    calc _ = (univ.image g).card := by
          rw [card_image_of_injective _ hg, card_univ, Fintype.card_prod, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin]
      _ ≤ _ := card_le_card fun a ha => by
          obtain ⟨x, -, rfl⟩ := mem_image.mp ha
          exact mem_filter.mpr ⟨mem_univ _, hz x⟩
  rw [atom, le_div_iff₀ (by positivity)]
  calc (1/2:ℝ)^(r-1) * 2^n = (1/2)^(r-1) * (2^(r-1) * (2 * 2^(n-r))) := by
        rw [← pow_succ', ← pow_add]
        congr 2
        omega
    _ = 2 * 2^(n-r) := by rw [← mul_assoc, ← mul_pow]; norm_num
    _ ≤ _ := by exact_mod_cast hcard

theorem fold_four :
    atom (fun _ : Fin 4 => (1/2:ℝ)) = 3/8 ∧
      atom (fold 2 ![true, true, true, false] (fun _ : Fin 4 => (1/2:ℝ))) = 1/2 := by
  have hs (a : Signs 4) (i : Fin 4) : sign a i = ((if a i then 1 else -1 : ℤ) : ℝ) := by
    unfold sign
    split <;> norm_num
  constructor
  · have h : (univ.filter fun a : Signs 4 => ∑ i, sign a i * (1/2:ℝ) = 0) =
        univ.filter fun a : Signs 4 => ∑ i, (if a i then 1 else -1 : ℤ) = 0 := by
      ext a
      simp only [mem_filter, mem_univ, true_and]
      rw [← sum_mul, mul_eq_zero, or_iff_left (by norm_num), sum_congr rfl fun i _ => hs a i,
        ← Int.cast_sum, Int.cast_eq_zero]
    have hc : (univ.filter fun a : Signs 4 => ∑ i, (if a i then 1 else -1 : ℤ) = 0).card = 6 := by
      decide +kernel
    rw [atom, h]
    convert (by norm_num : ((6:ℕ):ℝ) / 2^4 = 3/8) using 3
  · have hf : fold 2 ![true, true, true, false] (fun _ : Fin 4 => (1/2:ℝ)) = ![1/2, 1/2, 0, 0] := by
      funext i
      fin_cases i <;> simp [fold, sum_filter, Fin.sum_univ_four, sign]
    have h : (univ.filter fun a : Signs 4 => ∑ i, sign a i * (![1/2, 1/2, 0, 0] : Fin 4 → ℝ) i = 0) =
        univ.filter fun a : Signs 4 => (if a 0 then 1 else -1 : ℤ) + (if a 1 then 1 else -1) = 0 := by
      ext a
      simp only [mem_filter, mem_univ, true_and]
      rw [Fin.sum_univ_four, hs, hs, hs, hs, ← Int.cast_eq_zero (α := ℝ)]
      push_cast
      change _ * (1/2:ℝ) + _ * (1/2:ℝ) + _ * (0:ℝ) + _ * (0:ℝ) = 0 ↔ _
      constructor <;> intro h <;> linarith
    have hc : (univ.filter fun a : Signs 4 =>
        (if a 0 then 1 else -1 : ℤ) + (if a 1 then 1 else -1) = 0).card = 8 := by
      decide +kernel
    rw [atom, hf, h]
    convert (by norm_num : ((8:ℕ):ℝ) / 2^4 = 1/2) using 3

end FiniteMath.Boundary.Objection
end
