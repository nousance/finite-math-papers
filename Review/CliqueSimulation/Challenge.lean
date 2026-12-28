module

public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! # The small language on a Turing machine

The statement file `CliqueConstruction` defines a small language of integer arithmetic in which
every operation is charged for the binary digits of its numbers. Here every program of this
language is run by a Turing machine in Mathlib's sense, with polynomial loss of time. The
definition of the language is repeated without a change. -/

noncomputable section
namespace FiniteMath.Verification.CliqueConstruction

open Computability Turing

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

/-- Numbers as the input of a machine: the binary digits of each, lowest first, and a separator. -/
def tape (e : List ℕ) : List (Option Bool) := e.flatMap fun a => (encodeNat a).map some ++ [none]

/-- For every program and every number k of variables there is a machine that turns the values of the
variables into the value of the program. Its time is polynomial in the time of the program and the
length of the input. -/
theorem simulation (p : Program) (k : ℕ) : ∃ (M : TM2ComputableAux (Option Bool) Bool) (time : Polynomial ℕ),
    ∀ e : List ℕ, e.length = k →
      Nonempty (TM2OutputsInTime M.tm ((tape e).map M.inputAlphabet.symm)
        (some ((encodeNat (p.run e).1).map M.outputAlphabet.symm)) (time.eval ((p.run e).2 + (tape e).length))) := by
  sorry

end FiniteMath.Verification.CliqueConstruction
