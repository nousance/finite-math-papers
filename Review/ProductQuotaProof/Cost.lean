module

public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic

@[expose] public section

/-! # Counting operations on integers

A computation carries its value, the number of operations on integers, and the largest number
of binary digits of an integer that it forms. -/

namespace SignProjection.Quota

def Cost (α : Type) := α × ℕ × ℕ

namespace Cost

variable {α β : Type}

def value (x : Cost α) : α := x.1
def ops (x : Cost α) : ℕ := x.2.1
def digits (x : Cost α) : ℕ := x.2.2

instance : Monad Cost where
  pure a := (a, 0, 0)
  bind x f := ((f x.value).value, x.ops + (f x.value).ops, max x.digits (f x.value).digits)

@[simp] theorem value_pure (a : α) : (pure a : Cost α).value = a := rfl
@[simp] theorem ops_pure (a : α) : (pure a : Cost α).ops = 0 := rfl
@[simp] theorem digits_pure (a : α) : (pure a : Cost α).digits = 0 := rfl
@[simp] theorem value_bind (x : Cost α) (f : α → Cost β) :
    (x >>= f).value = (f x.value).value := rfl
@[simp] theorem ops_bind (x : Cost α) (f : α → Cost β) :
    (x >>= f).ops = x.ops + (f x.value).ops := rfl
@[simp] theorem digits_bind (x : Cost α) (f : α → Cost β) :
    (x >>= f).digits = max x.digits (f x.value).digits := rfl

end Cost

/-- One operation with the integer `n` as its result. -/
def integer (n : ℕ) : Cost ℕ := (n, 1, Nat.size n)

def add (a b : ℕ) : Cost ℕ := integer (a + b)
def sub (a b : ℕ) : Cost ℕ := integer (a - b)
def shift (a k : ℕ) : Cost ℕ := integer (a * 2^k)
def half (a : ℕ) : Cost ℕ := integer (a / 2)
def size (a : ℕ) : Cost ℕ := integer (Nat.size a)
def compare (a b : ℕ) : Cost Bool := (decide (a ≤ b), 1, 0)

section
variable (a b k D : ℕ)
@[simp] theorem value_add : (add a b).value = a + b := rfl
@[simp] theorem value_sub : (sub a b).value = a - b := rfl
@[simp] theorem value_shift : (shift a k).value = a * 2^k := rfl
@[simp] theorem value_half : (half a).value = a / 2 := rfl
@[simp] theorem value_size : (size a).value = Nat.size a := rfl
@[simp] theorem value_compare : (compare a b).value = decide (a ≤ b) := rfl
@[simp] theorem ops_add : (add a b).ops = 1 := rfl
@[simp] theorem ops_sub : (sub a b).ops = 1 := rfl
@[simp] theorem ops_shift : (shift a k).ops = 1 := rfl
@[simp] theorem ops_half : (half a).ops = 1 := rfl
@[simp] theorem ops_size : (size a).ops = 1 := rfl
@[simp] theorem ops_compare : (compare a b).ops = 1 := rfl
@[simp] theorem digits_add : (add a b).digits ≤ D ↔ a + b < 2^D := Nat.size_le
@[simp] theorem digits_sub : (sub a b).digits ≤ D ↔ a - b < 2^D := Nat.size_le
@[simp] theorem digits_shift : (shift a k).digits ≤ D ↔ a * 2^k < 2^D := Nat.size_le
@[simp] theorem digits_half : (half a).digits ≤ D ↔ a / 2 < 2^D := Nat.size_le
@[simp] theorem digits_size : (size a).digits ≤ D ↔ Nat.size a < 2^D := Nat.size_le
@[simp] theorem digits_compare : (compare a b).digits = 0 := rfl
end

/-- The larger one of two values, with data. -/
def better {α : Type} (p q : ℕ × α) : Cost (ℕ × α) := do
  if ← compare q.1 p.1 then pure p else pure q

@[simp] theorem value_better {α : Type} (p q : ℕ × α) :
    (better p q).value = if q.1 ≤ p.1 then p else q := by
  by_cases h : q.1 ≤ p.1 <;> simp [better, h]

@[simp] theorem ops_better {α : Type} (p q : ℕ × α) : (better p q).ops = 1 := by
  by_cases h : q.1 ≤ p.1 <;> simp [better, h]

@[simp] theorem digits_better {α : Type} (p q : ℕ × α) : (better p q).digits = 0 := by
  by_cases h : q.1 ≤ p.1 <;> simp [better, h]

/-- The smaller one of two integers. -/
def least (a b : ℕ) : Cost ℕ := do
  if ← compare a b then pure a else pure b

@[simp] theorem value_least (a b : ℕ) : (least a b).value = min a b := by
  by_cases h : a ≤ b
  · simp [least, h]
  · simp [least, h, min_eq_right (by omega : b ≤ a)]

@[simp] theorem ops_least (a b : ℕ) : (least a b).ops = 1 := by
  by_cases h : a ≤ b <;> simp [least, h]

@[simp] theorem digits_least (a b : ℕ) : (least a b).digits = 0 := by
  by_cases h : a ≤ b <;> simp [least, h]

end SignProjection.Quota
