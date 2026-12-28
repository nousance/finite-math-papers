module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-! # The programming language and its running time

These are the definitions of the statement file `CliqueConstruction`. -/

namespace FiniteMath.Verification.CliqueConstruction

/-- A small programming language. All values are natural numbers. A program reads its
variables from a list, and `var i` is entry `i` of the list, or zero beyond its end. -/
inductive Program
  | number (c : ℕ)
  | var (i : ℕ)
  | add (x y : Program)
  | sub (x y : Program)
  | mul (x y : Program)
  | div (x y : Program)
  | min (x y : Program)
  /-- One if `x < y`, otherwise zero. -/
  | less (x y : Program)
  /-- The product of `x` and `2^y`. -/
  | shift (x y : Program)
  /-- The binary digit of `x` at place `y`. -/
  | digit (x y : Program)
  /-- The number of binary digits. -/
  | length (x : Program)
  /-- The value of `x` if `c` is not zero, otherwise that of `y`. -/
  | choose (c x y : Program)
  /-- Run `body` with the value of `x` put in front of the list. -/
  | bind (x body : Program)
  /-- Start with `start` and replace the current value `count` times by that of `body`.
  Here `body` finds the current value and the number of rounds done in front of the list.
  A value above `bound` is replaced by `bound`. -/
  | iterate (count bound start body : Program)

/-- One plus the total number of binary digits. -/
def digits (values : List ℕ) : ℕ := 1 + (values.map Nat.size).sum

/-- The value of a program and its running time. An operation costs one plus the number of
binary digits of the numbers that it reads, and for `shift` also of the result. Multiplication
and division cost the square of this. A round of `iterate` costs one plus the digits of `count`,
of `bound`, of the round number and of the old and new values, besides the time for `body`. -/
def Program.run : Program → List ℕ → ℕ × ℕ
  | number c, _ => (c, digits [c])
  | var i, e => (e.getD i 0, digits [e.getD i 0])
  | add x y, e =>
    let a := x.run e
    let b := y.run e
    (a.1 + b.1, a.2 + b.2 + digits [a.1, b.1])
  | sub x y, e =>
    let a := x.run e
    let b := y.run e
    (a.1 - b.1, a.2 + b.2 + digits [a.1, b.1])
  | mul x y, e =>
    let a := x.run e
    let b := y.run e
    (a.1 * b.1, a.2 + b.2 + digits [a.1, b.1]^2)
  | div x y, e =>
    let a := x.run e
    let b := y.run e
    (a.1 / b.1, a.2 + b.2 + digits [a.1, b.1]^2)
  | min x y, e =>
    let a := x.run e
    let b := y.run e
    (Min.min a.1 b.1, a.2 + b.2 + digits [a.1, b.1])
  | less x y, e =>
    let a := x.run e
    let b := y.run e
    (if a.1 < b.1 then 1 else 0, a.2 + b.2 + digits [a.1, b.1])
  | shift x y, e =>
    let a := x.run e
    let b := y.run e
    (a.1 * 2^b.1, a.2 + b.2 + digits [a.1, b.1, a.1 * 2^b.1])
  | digit x y, e =>
    let a := x.run e
    let b := y.run e
    (if a.1.testBit b.1 then 1 else 0, a.2 + b.2 + digits [a.1, b.1])
  | length x, e =>
    let a := x.run e
    (a.1.size, a.2 + digits [a.1])
  | choose c x y, e =>
    let a := c.run e
    let b := if a.1 ≠ 0 then x.run e else y.run e
    (b.1, a.2 + b.2 + digits [a.1, b.1])
  | bind x body, e =>
    let a := x.run e
    let b := body.run (a.1 :: e)
    (b.1, a.2 + b.2 + digits [a.1, b.1])
  | iterate count bound start body, e =>
    let k := count.run e
    let m := bound.run e
    let a := start.run e
    let first := (Min.min a.1 m.1, k.2 + m.2 + a.2 + digits [k.1, m.1, a.1])
    let round := fun i (p : ℕ × ℕ) =>
      let b := body.run (p.1 :: i :: e)
      (Min.min b.1 m.1, p.2 + b.2 + digits [k.1, m.1, i, p.1, b.1])
    Nat.rec first round k.1

end FiniteMath.Verification.CliqueConstruction
