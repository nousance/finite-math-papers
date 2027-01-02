module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! # Sums of powers with integer coefficients, as lists

The kernel evaluates these functions on the counting tables. -/

namespace SignProjection.Spanning.Tables

/-! ## One index -/

def add : List ℤ → List ℤ → List ℤ
  | [], l => l
  | c::s, [] => c::s
  | c::s, d::t => (c+d) :: add s t

def scale (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | d::l => (c*d) :: scale c l

/-- `∑ l_j (k+j)^n`. -/
def ev (n : ℕ) : ℕ → List ℤ → ℤ
  | _, [] => 0
  | k, c::l => c * (k^n : ℕ) + ev n (k+1) l

theorem ev_add (n k : ℕ) (s t : List ℤ) : ev n k (add s t) = ev n k s + ev n k t := by
  induction s generalizing k t with
  | nil => simp [add, ev]
  | cons c s ih =>
    cases t with
    | nil => simp [add, ev]
    | cons d t => rw [add, ev, ev, ev, ih]; ring

theorem ev_scale (n k : ℕ) (c : ℤ) (l : List ℤ) : ev n k (scale c l) = c * ev n k l := by
  induction l generalizing k with
  | nil => simp [scale, ev]
  | cons d l ih => rw [scale, ev, ev, ih]; ring

/-- The signed binomial coefficients `(-1)^(b-j) binom(b,j)`. -/
def beta : ℕ → List ℤ
  | 0 => [1]
  | b+1 => add (0 :: beta b) (scale (-1) (beta b))

theorem ev_beta (n b k : ℕ) :
    ev n k (beta b) = (fwdDiff (1 : ℕ))^[b] (fun x => (x : ℤ)^n) k := by
  induction b generalizing k with
  | zero => simp [beta, ev]
  | succ b ih =>
    rw [beta, ev_add, ev_scale, ev, ih, ih, Function.iterate_succ_apply', fwdDiff]
    ring

/-! ## Two indices -/

def addRows : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], l => l
  | c::s, [] => c::s
  | c::s, d::t => add c d :: addRows s t

def outer : List ℤ → List ℤ → List (List ℤ)
  | [], _ => []
  | c::u, v => scale c v :: outer u v

/-- `∑ A_ij (k+i)^m j^n`. -/
def ev2 (m n : ℕ) : ℕ → List (List ℤ) → ℤ
  | _, [] => 0
  | k, r::A => (k^m : ℕ) * ev n 0 r + ev2 m n (k+1) A

theorem ev2_addRows (m n k : ℕ) (s t : List (List ℤ)) :
    ev2 m n k (addRows s t) = ev2 m n k s + ev2 m n k t := by
  induction s generalizing k t with
  | nil => simp [addRows, ev2]
  | cons c s ih =>
    cases t with
    | nil => simp [addRows, ev2]
    | cons d t => rw [addRows, ev2, ev2, ev2, ih, ev_add]; ring

theorem ev2_outer (m n k : ℕ) (u v : List ℤ) : ev2 m n k (outer u v) = ev m k u * ev n 0 v := by
  induction u generalizing k with
  | nil => simp [outer, ev2, ev]
  | cons c u ih => rw [outer, ev2, ev, ih, ev_scale]; ring

/-- Substitute the first exponent. -/
def atm (m : ℕ) : ℕ → List (List ℤ) → List ℤ
  | _, [] => []
  | k, r::A => add (scale (k^m : ℕ) r) (atm m (k+1) A)

theorem ev_atm (m n k : ℕ) (A : List (List ℤ)) : ev n 0 (atm m k A) = ev2 m n k A := by
  induction A generalizing k with
  | nil => simp [atm, ev, ev2]
  | cons r A ih => rw [atm, ev_add, ev_scale, ih, ev2]

/-! ## Lists of exponential terms -/

/-- `∑ c p^m j^g`. -/
def value (m g : ℕ) : List (ℤ × ℕ × ℕ) → ℤ
  | [] => 0
  | t::T => t.1 * (t.2.1^m * t.2.2^g : ℕ) + value m g T

def rowTerms (i : ℕ) : ℕ → List ℤ → List (ℤ × ℕ × ℕ)
  | _, [] => []
  | j, c::l => if c = 0 then rowTerms i (j+1) l else (c, i*j, j) :: rowTerms i (j+1) l

def terms : ℕ → List (List ℤ) → List (ℤ × ℕ × ℕ)
  | _, [] => []
  | i, r::A => rowTerms i 0 r ++ terms (i+1) A

theorem value_append (m g : ℕ) (S T : List (ℤ × ℕ × ℕ)) :
    value m g (S ++ T) = value m g S + value m g T := by
  induction S with
  | nil => simp [value]
  | cons t S ih => rw [List.cons_append, value, value, ih]; ring

theorem value_rowTerms (m g i j : ℕ) (l : List ℤ) :
    value m g (rowTerms i j l) = (i^m : ℕ) * ev (m+g) j l := by
  induction l generalizing j with
  | nil => simp [rowTerms, value, ev]
  | cons c l ih =>
    rw [rowTerms, ev]
    split
    · rename_i h; rw [ih, h]; ring
    · rw [value, ih]; push_cast; ring

theorem value_terms (m g i : ℕ) (A : List (List ℤ)) : value m g (terms i A) = ev2 m (m+g) i A := by
  induction A generalizing i with
  | nil => simp [terms, value, ev2]
  | cons r A ih => rw [terms, value_append, value_rowTerms, ih, ev2]

/-- `∑ c (j - β) p^m j^g`: the difference in `g`. -/
def grow (β : ℤ) (T : List (ℤ × ℕ × ℕ)) : List (ℤ × ℕ × ℕ) :=
  T.map fun t => (t.1 * (t.2.2 - β), t.2.1, t.2.2)

theorem value_grow (m g : ℕ) (β : ℤ) (T : List (ℤ × ℕ × ℕ)) :
    value m g (grow β T) = value m (g+1) T - β * value m g T := by
  induction T with
  | nil => simp [grow, value]
  | cons t T ih =>
    change t.1 * (t.2.2 - β) * (t.2.1^m * t.2.2^g : ℕ) + value m g (grow β T) = _
    rw [ih, value, value]; push_cast; ring

/-- Put `s m + h` for `g`, with a sign. -/
def along (σ : ℤ) (s h : ℕ) (T : List (ℤ × ℕ × ℕ)) : List (ℤ × ℕ × ℕ) :=
  T.map fun t => (σ * t.1 * (t.2.2^h : ℕ), t.2.1 * t.2.2^s, 1)

theorem value_along (m g s h : ℕ) (σ : ℤ) (T : List (ℤ × ℕ × ℕ)) :
    value m g (along σ s h T) = σ * value m (s*m+h) T := by
  induction T with
  | nil => simp [along, value]
  | cons t T ih =>
    change σ * t.1 * (t.2.2^h : ℕ) * ((t.2.1 * t.2.2^s)^m * 1^g : ℕ) + value m g (along σ s h T) = _
    rw [ih, value]; push_cast; rw [mul_pow, ← pow_mul, pow_add]; ring

/-- The negative terms and one chosen term. -/
def low (P J m g : ℕ) : List (ℤ × ℕ × ℕ) → ℤ
  | [] => 0
  | t::T => (if t.1 < 0 ∨ (t.2.1 = P ∧ t.2.2 = J) then t.1 * (t.2.1^m * t.2.2^g : ℕ) else 0) + low P J m g T

def inside (P J : ℕ) : List (ℤ × ℕ × ℕ) → Bool
  | [] => true
  | t::T => (decide (0 ≤ t.1) || (Nat.ble t.2.1 P && Nat.ble t.2.2 J)) && inside P J T

/-- One positive term that is largest in both bases outweighs all negative terms. -/
def check (P J m g : ℕ) (T : List (ℤ × ℕ × ℕ)) : Bool :=
  Nat.blt 0 P && Nat.blt 0 J && inside P J T && decide (0 < low P J m g T)

theorem low_le (P J m₀ g₀ m g : ℕ) (T : List (ℤ × ℕ × ℕ)) (h : inside P J T = true) :
    (P^m * J^g : ℕ) * low P J m₀ g₀ T ≤ value (m₀+m) (g₀+g) T := by
  induction T with
  | nil => simp [low, value]
  | cons t T ih =>
    obtain ⟨c, p, j⟩ := t
    rw [inside, Bool.and_eq_true] at h
    have ih := ih h.2
    have h := h.1
    rw [low, value]
    simp only at h ⊢
    have one : ((P^m * J^g : ℕ) : ℤ) * (if c < 0 ∨ (p = P ∧ j = J) then c * (p^m₀ * j^g₀ : ℕ) else 0) ≤
        c * (p^(m₀+m) * j^(g₀+g) : ℕ) := by
      split
      · rename_i neg
        rcases neg with neg | ⟨rfl, rfl⟩
        · rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, Nat.ble_eq] at h
          obtain ⟨hp, hj⟩ := h.resolve_left (not_le.mpr neg)
          have a : p^(m₀+m) * j^(g₀+g) ≤ (P^m * J^g) * (p^m₀ * j^g₀) := by
            rw [pow_add, pow_add]
            calc _ = (p^m * j^g) * (p^m₀ * j^g₀) := by ring
              _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left hp m)
                (Nat.pow_le_pow_left hj g))
          have a : ((p^(m₀+m) * j^(g₀+g) : ℕ) : ℤ) ≤ ((P^m * J^g : ℕ) : ℤ) * ((p^m₀ * j^g₀ : ℕ) : ℤ) := by
            exact_mod_cast a
          have := mul_le_mul_of_nonpos_left a neg.le
          linarith
        · apply le_of_eq
          push_cast
          rw [pow_add, pow_add]; ring
      · rename_i no
        rw [not_or, not_lt] at no
        rw [mul_zero]
        exact mul_nonneg no.1 (Int.natCast_nonneg _)
    rw [mul_add]
    exact add_le_add one ih

theorem check_sound {P J m₀ g₀ : ℕ} {T : List (ℤ × ℕ × ℕ)} (h : check P J m₀ g₀ T = true)
    {m g : ℕ} (hm : m₀ ≤ m) (hg : g₀ ≤ g) : 0 < value m g T := by
  rw [check, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hP, hJ⟩, ins⟩, pos⟩ := h
  have hP : 0 < P := Nat.blt_eq.mp hP
  have hJ : 0 < J := Nat.blt_eq.mp hJ
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hg
  refine lt_of_lt_of_le ?_ (low_le P J m₀ g₀ u v T ins)
  exact mul_pos (by exact_mod_cast Nat.mul_pos (Nat.pow_pos hP) (Nat.pow_pos hJ)) pos

end SignProjection.Spanning.Tables
