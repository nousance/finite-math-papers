module

public import Review.CliqueMoreProof.CliqueLanguage
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
/-!
# Writing programs

Programs are combined by ordinary functions. `up` renames the variables of a program for use
under one more binding, so that no program has to be written with shifted indices by hand.
-/
namespace CliqueMore
open Finset FiniteMath.Verification.CliqueConstruction

namespace Code

def val (p : Program) (e : List ℕ) : ℕ := (p.run e).1

/-- Variables from c on are renamed. -/
def lift : ℕ → Program → Program
  | _, .number k => .number k
  | c, .var i => .var (if i < c then i else i+1)
  | c, .add x y => .add (lift c x) (lift c y)
  | c, .sub x y => .sub (lift c x) (lift c y)
  | c, .mul x y => .mul (lift c x) (lift c y)
  | c, .div x y => .div (lift c x) (lift c y)
  | c, .min x y => .min (lift c x) (lift c y)
  | c, .less x y => .less (lift c x) (lift c y)
  | c, .shift x y => .shift (lift c x) (lift c y)
  | c, .digit x y => .digit (lift c x) (lift c y)
  | c, .length x => .length (lift c x)
  | c, .choose b x y => .choose (lift c b) (lift c x) (lift c y)
  | c, .bind x y => .bind (lift c x) (lift (c+1) y)
  | c, .iterate k b x y => .iterate (lift c k) (lift c b) (lift c x) (lift (c+2) y)

theorem run_lift (p : Program) : ∀ (l : List ℕ) (x : ℕ) (e : List ℕ),
    (lift l.length p).run (l ++ x :: e) = p.run (l ++ e) := by
  induction p with
  | number k => intro l x e; rfl
  | var i =>
    intro l x e
    have : (l ++ x :: e).getD (if i < l.length then i else i+1) 0 = (l ++ e).getD i 0 := by
      simp only [List.getD_eq_getElem?_getD]
      split_ifs with h
      · rw [List.getElem?_append_left h, List.getElem?_append_left h]
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
          show i+1-l.length = (i-l.length)+1 by omega, List.getElem?_cons_succ]
    simp only [lift, Program.run, this]
  | add _ _ h1 h2 => intro l x e; simp only [lift, Program.run, h1, h2]
  | sub _ _ h1 h2 => intro l x e; simp only [lift, Program.run, h1, h2]
  | mul _ _ h1 h2 => intro l x e; simp only [lift, Program.run, h1, h2]
  | div _ _ h1 h2 => intro l x e; simp only [lift, Program.run, h1, h2]
  | min _ _ h1 h2 => intro l x e; simp only [lift, Program.run, h1, h2]
  | less _ _ h1 h2 => intro l x e; simp only [lift, Program.run, h1, h2]
  | shift _ _ h1 h2 => intro l x e; simp only [lift, Program.run, h1, h2]
  | digit _ _ h1 h2 => intro l x e; simp only [lift, Program.run, h1, h2]
  | length _ h1 => intro l x e; simp only [lift, Program.run, h1]
  | choose _ _ _ h1 h2 h3 => intro l x e; simp only [lift, Program.run, h1, h2, h3]
  | bind _ _ h1 h2 =>
    intro l x e
    have h (v : ℕ) := h2 (v :: l) x e
    simp only [List.length_cons, List.cons_append] at h
    simp only [lift, Program.run, h1, h]
  | iterate _ _ _ _ h1 h2 h3 h4 =>
    intro l x e
    have h (u v : ℕ) := h4 (u :: v :: l) x e
    simp only [List.length_cons, List.cons_append] at h
    simp only [lift, Program.run, h1, h2, h3, h]

def up (p : Program) : Program := lift 0 p

@[simp] lemma run_up (p : Program) (x : ℕ) (e : List ℕ) : (up p).run (x :: e) = p.run e :=
  run_lift p [] x e

@[simp] lemma val_up (p : Program) (x : ℕ) (e : List ℕ) : val (up p) (x :: e) = val p e := by simp [val]

instance : Add Program := ⟨.add⟩
instance : Sub Program := ⟨.sub⟩
instance : Mul Program := ⟨.mul⟩
instance : Div Program := ⟨.div⟩

variable {x y c body : Program} {e : List ℕ}

@[simp] lemma val_number (k : ℕ) : val (.number k) e = k := rfl
@[simp] lemma val_var_zero (v : ℕ) : val (.var 0) (v :: e) = v := rfl
@[simp] lemma val_var_succ (v i : ℕ) : val (.var (i+1)) (v :: e) = val (.var i) e := by
  simp [val, Program.run]
@[simp] lemma val_add : val (x+y) e = val x e + val y e := rfl
@[simp] lemma val_sub : val (x-y) e = val x e - val y e := rfl
@[simp] lemma val_mul : val (x*y) e = val x e * val y e := rfl
@[simp] lemma val_div : val (x/y) e = val x e / val y e := rfl
@[simp] lemma val_min : val (.min x y) e = min (val x e) (val y e) := rfl
@[simp] lemma val_less : val (.less x y) e = if val x e < val y e then 1 else 0 := rfl
@[simp] lemma val_shift : val (.shift x y) e = val x e * 2^val y e := rfl
@[simp] lemma val_digit : val (.digit x y) e = if (val x e).testBit (val y e) then 1 else 0 := rfl
@[simp] lemma val_length : val (.length x) e = (val x e).size := rfl
@[simp] lemma val_choose : val (.choose c x y) e = if val c e ≠ 0 then val x e else val y e := by
  unfold val
  simp only [Program.run]
  by_cases h : (c.run e).1 ≠ 0 <;> simp [h]
@[simp] lemma val_bind : val (.bind x body) e = val body (val x e :: e) := rfl

lemma val_iterate {count bound start body : Program} :
    val (.iterate count bound start body) e =
      Nat.rec (min (val start e) (val bound e))
        (fun i v => min (val body (v :: i :: e)) (val bound e)) (val count e) := by
  unfold val
  simp only [Program.run]
  suffices h : ∀ K k : ℕ, (Nat.rec (min (start.run e).1 (bound.run e).1,
      (count.run e).2 + (bound.run e).2 + (start.run e).2 + digits [K, (bound.run e).1, (start.run e).1])
      (fun i (p : ℕ × ℕ) => (min (body.run (p.1 :: i :: e)).1 (bound.run e).1,
        p.2 + (body.run (p.1 :: i :: e)).2 +
          digits [K, (bound.run e).1, i, p.1, (body.run (p.1 :: i :: e)).1])) k : ℕ × ℕ).1 =
      Nat.rec (min (start.run e).1 (bound.run e).1)
        (fun i v => min (body.run (v :: i :: e)).1 (bound.run e).1) k from h _ _
  intro K k
  induction k with
  | zero => rfl
  | succ k ih => simp only [ih]

/-- A loop computes a sequence that never exceeds the bound. -/
lemma val_loop {count bound start body : Program} (f : ℕ → ℕ) (h0 : val start e = f 0)
    (hs : ∀ i < val count e, val body (f i :: i :: e) = f (i+1))
    (hb : ∀ i ≤ val count e, f i ≤ val bound e) :
    val (.iterate count bound start body) e = f (val count e) := by
  rw [val_iterate]
  generalize val count e = k at *
  induction k with
  | zero => simpa [h0] using hb 0 le_rfl
  | succ k ih =>
    simp only
    rw [ih (fun i hi => hs i (by omega)) (fun i hi => hb i (by omega)), hs k (by omega)]
    exact min_eq_left (hb _ le_rfl)

/-- The sum of `body` over the first `count` values of its first variable. -/
def sum (count bound body : Program) : Program := .iterate count bound (.number 0) (.var 0 + up body)

lemma val_sum {count bound body : Program} :
    val (sum count bound body) e = min (∑ i ∈ range (val count e), val body (i :: e)) (val bound e) := by
  rw [sum, val_iterate]
  generalize val count e = k
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [val_add, val_var_zero, val_up, sum_range_succ] at ih ⊢
    rw [ih]
    omega

/-- One if x ≤ y. -/
def atMost (x y : Program) : Program := .number 1 - .less y x
/-- One if x = y. -/
def equal (x y : Program) : Program := .number 1 - (.less x y + .less y x)
def both (x y : Program) : Program := .choose x y (.number 0)
def either (x y : Program) : Program := .choose x (.number 1) y

/-- The value of a proposition. -/
def bit (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

lemma bit_ne {p : Prop} [Decidable p] : bit p ≠ 0 ↔ p := by unfold bit; split_ifs <;> simp_all

lemma bit_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : bit p = bit q := by
  unfold bit; simp only [h]

@[simp] lemma val_atMost : val (atMost x y) e = bit (val x e ≤ val y e) := by
  simp only [atMost, val_sub, val_number, val_less, bit]
  split_ifs <;> omega

@[simp] lemma val_equal : val (equal x y) e = bit (val x e = val y e) := by
  simp only [equal, val_sub, val_add, val_number, val_less, bit]
  split_ifs <;> omega

lemma val_less' : val (.less x y) e = bit (val x e < val y e) := rfl
lemma val_digit' : val (.digit x y) e = bit ((val x e).testBit (val y e) = true) := rfl

lemma val_both {p q : Prop} [Decidable p] [Decidable q] (h1 : val x e = bit p) (h2 : val y e = bit q) :
    val (both x y) e = bit (p ∧ q) := by
  simp only [both, val_choose, h1, h2, val_number, bit]
  split_ifs <;> simp_all

lemma val_either {p q : Prop} [Decidable p] [Decidable q] (h1 : val x e = bit p) (h2 : val y e = bit q) :
    val (either x y) e = bit (p ∨ q) := by
  simp only [either, val_choose, h1, h2, val_number, bit]
  split_ifs <;> simp_all

lemma val_not {p : Prop} [Decidable p] (h : val x e = bit p) : val (.number 1 - x) e = bit (¬p) := by
  simp only [val_sub, h, val_number, bit]
  split_ifs <;> simp_all

lemma val_if {p : Prop} [Decidable p] (h : val c e = bit p) :
    val (.choose c x y) e = if p then val x e else val y e := by
  rw [val_choose, h]
  simp only [bit_ne]

end Code
end CliqueMore
