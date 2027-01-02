module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
The binary argument for the first two gaps below a power of two.

A disjoint star contributes a factor 1 + 2 ^ v when its center and v leaves
survive. If its center is missing, the surviving leaves contribute a power
of two. The inductive relation below models these choices, including the
possibility of deleting an entire component. The final theorem assumes the
branch decomposition after the graph has been reduced to stars. It does not
establish the existence of that decomposition.
-/

open Finset

namespace DigitPeeling

-- The elementary recursion is the one used in the cube sections proof,
-- Review.CubeSectionArityProof.Ones. Here we need general binary joins.
def wt (x : ℕ) : ℕ := (Nat.digits 2 x).count 1

@[simp] theorem wt_zero : wt 0 = 0 := by simp [wt]
@[simp] theorem wt_one : wt 1 = 1 := by decide

theorem bit (x b : ℕ) (hb : b < 2) : wt (b + 2*x) = wt x + b := by
  by_cases h : b = 0 ∧ x = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · unfold wt
    rw [Nat.digits_add 2 (by decide) b x hb (by omega)]
    interval_cases b <;> simp

theorem low_high (n a b : ℕ) (ha : a < 2^n) :
    wt (a + 2^n*b) = wt a + wt b := by
  induction n generalizing a with
  | zero =>
    have : a = 0 := by simpa using ha
    simp [this]
  | succ n ih =>
    have h := Nat.mod_lt a (by decide : 0 < 2)
    have split : wt a = wt (a/2) + a%2 := by
      simpa only [Nat.mod_add_div] using bit (a/2) (a%2) h
    rw [pow_succ] at ha
    have ha' : a / 2 < 2^n := by omega
    have e : a + 2^(n+1)*b = a%2 + 2*(a/2 + 2^n*b) := by
      rw [pow_succ, mul_add, ← add_assoc, Nat.mod_add_div]
      ring
    rw [e, bit _ _ h, ih _ ha', split]
    omega

theorem shift (n b : ℕ) : wt (2^n*b) = wt b := by
  simpa using low_high n 0 b (Nat.two_pow_pos n)

theorem succ_bound (x : ℕ) : wt (x+1) ≤ wt x + 1 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.even_or_odd' x with ⟨y, rfl | rfl⟩
    · rw [add_comm, bit _ _ (by decide)]
      have hs : wt (2*y) = wt y := by simpa using shift 1 y
      omega
    · have h := ih y (by omega)
      have h' := shift 1 (y+1)
      rw [show 2*y+1+1=2^1*(y+1) by ring, h', show 2*y+1=1+2*y by ring,
        bit _ _ (by decide)]
      omega

theorem subadd (x y : ℕ) : wt (x+y) ≤ wt x + wt y := by
  induction y using Nat.strong_induction_on generalizing x with
  | _ y ih =>
    by_cases hy : y=0
    · simp [hy]
    have rem (a : ℕ) : wt a = wt (a/2) + a%2 := by
      simpa only [Nat.mod_add_div] using bit (a/2) (a%2) (by omega)
    have h := ih (y/2) (by omega) (x/2)
    have hs := succ_bound (x/2+y/2)
    rw [rem (x+y), rem x, rem y]
    by_cases hc : x%2+y%2<2
    · rw [show (x+y)/2=x/2+y/2 by omega]
      omega
    · rw [show (x+y)/2=x/2+y/2+1 by omega]
      omega

theorem wt_run (n : ℕ) : wt (2^n-1) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : 2^(n+1)-1 = 1+2*(2^n-1) := by
      rw [pow_succ]
      have := Nat.two_pow_pos n
      omega
    rw [this, bit _ _ (by decide), ih]

theorem wt_positive {a : ℕ} (ha : 0 < a) : 0 < wt a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    have h := bit (a/2) (a%2) (by omega)
    rw [Nat.mod_add_div] at h
    by_cases hl : a%2=1
    · omega
    · have := ih (a/2) (by omega) (by omega)
      omega

/-- A shortened star after the untouched smaller stars loses half the digits. -/
theorem shortened (j v : ℕ) (h : v < j) :
    wt ((2^j-1)*(2^v+1)) = j := by
  have hv := Nat.pow_lt_pow_right (by decide : 1 < 2) h
  have hv' := Nat.two_pow_pos v
  have hj := Nat.two_pow_pos j
  let a := 2^j-1-2^v
  have borrow : a = (2^v-1) + 2^(v+1)*(2^(j-(v+1))-1) := by
    have he : 2^(v+1)*2^(j-(v+1)) = 2^j := by
      rw [← pow_add, Nat.add_sub_of_le h]
    rw [Nat.mul_sub, he, mul_one, pow_succ]
    have hhi : 2^(v+1) ≤ 2^j := Nat.pow_le_pow_right (by decide) h
    rw [pow_succ] at hhi
    unfold a
    omega
  have ha : wt a = j-1 := by
    rw [borrow, low_high _ _ _ (by rw [pow_succ];omega), wt_run, wt_run]
    omega
  have prod : (2^j-1)*(2^v+1) = a + 2^(j+v)*1 := by
    rw [mul_one, pow_add, Nat.sub_mul, one_mul, mul_add, mul_one]
    unfold a
    omega
  have low : a < 2^(j+v) :=
    lt_of_lt_of_le (show a < 2^j by unfold a; omega)
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right j v))
  rw [prod, low_high _ _ _ low, ha, wt_one]
  omega

/-- The first i components have widths 1, 2, ..., 2^(i-1).
The boolean records whether a vertex has been removed. -/
inductive Subcount : ℕ → Bool → ℕ → Prop
  | start : Subcount 0 false 1
  | dropCenter {i c n} (h : Subcount i c n) (v : ℕ) (hv : v ≤ 2^i) :
      Subcount (i+1) true (2^v*n)
  | keep {i c n} (h : Subcount i c n) :
      Subcount (i+1) c (n*(2^(2^i)+1))
  | trim {i c n} (h : Subcount i c n) (v : ℕ) (hv : v < 2^i) :
      Subcount (i+1) true (n*(2^v+1))

theorem double_run (j : ℕ) : (2^j-1)*(2^j+1) = 2^(j*2)-1 := by
  rw [Nat.sub_mul, one_mul, mul_add, mul_one, pow_mul, sq]
  omega

theorem extra_factor (n v : ℕ) : wt (n*(2^v+1)) ≤ 2*wt n := by
  rw [mul_add, mul_one, Nat.mul_comm n]
  exact (subadd _ _).trans (by rw [shift, two_mul])

/-- Binary rigidity for an arbitrary induced choice on a union of stars. -/
theorem rigidity {i : ℕ} {damaged : Bool} {n : ℕ} (h : Subcount i damaged n) :
    (damaged = false ∧ n = 2^(2^i)-1) ∨ (damaged = true ∧ 2*wt n ≤ 2^i) := by
  induction h with
  | start => exact Or.inl ⟨rfl, rfl⟩
  | @dropCenter i c n _ v _ ih =>
    refine Or.inr ⟨rfl, ?_⟩
    rw [pow_succ, shift]
    rcases ih with ⟨_, rfl⟩ | ⟨_, h⟩
    · rw [wt_run, Nat.mul_comm]
    · omega
  | @keep i c n _ ih =>
    rw [pow_succ]
    rcases ih with ⟨hd, rfl⟩ | ⟨hd, bound⟩
    · exact Or.inl ⟨hd, double_run _⟩
    · have := extra_factor n (2^i)
      exact Or.inr ⟨hd, by omega⟩
  | @trim i c n _ v hv ih =>
    refine Or.inr ⟨rfl, ?_⟩
    rw [pow_succ]
    rcases ih with ⟨_, rfl⟩ | ⟨_, bound⟩
    · rw [shortened _ _ hv, Nat.mul_comm]
    · have := extra_factor n v
      omega

theorem all_bound {i c n} (h : Subcount i c n) : wt n ≤ 2^i := by
  rcases rigidity h with ⟨_, rfl⟩ | ⟨_, h'⟩
  · exact (wt_run _).le
  · omega

theorem proper_bound {i n} (h : Subcount i true n) : 2*wt n ≤ 2^i := by
  rcases rigidity h with ⟨hn, _⟩ | ⟨_, h'⟩
  · contradiction
  · exact h'

/-- One choice of earlier centers. If possible, its two parts split on
the last center, and choosing that center removes a vertex from the stars. -/
def Branch (i m : ℕ) : Prop :=
  m = 0 ∨ ∃ a s c, Subcount i c a ∧
    (m = 2^s*a ∨ ∃ b t, Subcount i true b ∧ m = 2^s*a+2^t*b)

theorem branch_bound {i m : ℕ} (h : Branch i m) : 2*wt m ≤ 3*2^i := by
  rcases h with rfl | ⟨a,s,c,ha,h⟩
  · simp
  rcases h with rfl | ⟨b,t,hb,rfl⟩
  · rw [shift]
    have := all_bound ha
    omega
  · have hx := subadd (2^s*a) (2^t*b)
    rw [shift, shift] at hx
    have := all_bound ha
    have := proper_bound hb
    omega

theorem sum_weight {α : Type*} (s : Finset α) (f : α → ℕ) :
    wt (∑ a ∈ s, f a) ≤ ∑ a ∈ s, wt (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (subadd _ _).trans (Nat.add_le_add_left ih _)

theorem top_digits {x r s : ℕ}
    (lo : 2^s*(2^r-1) < x) (hi : x < 2^s*2^r) : r < wt x := by
  let a := x - 2^s*(2^r-1)
  have hp : 0 < a := Nat.sub_pos_of_lt lo
  have p := Nat.two_pow_pos r
  have split : x = a+2^s*(2^r-1) := (Nat.sub_add_cancel lo.le).symm
  have hfull : 2^s*2^r = 2^s*(2^r-1)+2^s := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel p]
  have ha : a < 2^s := by omega
  rw [split, low_high _ _ _ ha, wt_run]
  have := wt_positive hp
  omega

/-- The interval immediately above the second extremum cannot contain
such a sum. There are 2^j branches, and i+j=k in the application. -/
theorem excludes_gap {α : Type*} {s : Finset α} {f : α → ℕ} {i j h e : ℕ}
    (hc : s.card = 2^j) (hs : 2*h = 2^(i+j)) (hb : ∀ a ∈ s, Branch i (f a))
    (hi : (∑ a ∈ s, f a) < 2^e*2^(3*h)) :
    (∑ a ∈ s, f a) ≤ 2^e*(2^(3*h)-1) := by
  have bound := Finset.sum_le_sum (fun a ha => branch_bound (hb a ha))
  rw [← Finset.mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, hc] at bound
  have hpow : 2^j * (3 * 2^i) = 2 * (3 * h) := by
    rw [show 2 * (3 * h) = 3 * (2 * h) by ring, hs, pow_add]
    ring
  rw [hpow] at bound
  have := sum_weight s f
  by_contra! hlow
  have gap := top_digits hlow hi
  omega

end DigitPeeling
