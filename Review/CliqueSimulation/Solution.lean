module

public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Nat.Size
public import Review.CliqueMachineProof.MachineSimulate

@[expose] public section

/-! # The small language on a Turing machine

The statement file `CliqueConstruction` defines a small language of integer arithmetic in which
every operation is charged for the binary digits of its numbers. Here every program of this
language is run by a Turing machine in Mathlib's sense, with polynomial loss of time. The
definition of the language is repeated without a change. -/

noncomputable section
namespace FiniteMath.Verification.CliqueConstruction

open Computability Turing

/-- Numbers as the input of a machine: the binary digits of each, lowest first, and a separator. -/
def tape (e : List ℕ) : List (Option Bool) := e.flatMap fun a => (encodeNat a).map some ++ [none]

/-- For every program and every number k of variables there is a machine that turns the values of the
variables into the value of the program. Its time is polynomial in the time of the program and the
length of the input. -/
theorem simulation (p : Program) (k : ℕ) : ∃ (M : TM2ComputableAux (Option Bool) Bool) (time : Polynomial ℕ),
    ∀ e : List ℕ, e.length = k →
      Nonempty (TM2OutputsInTime M.tm ((tape e).map M.inputAlphabet.symm)
        (some ((encodeNat (p.run e).1).map M.outputAlphabet.symm)) (time.eval ((p.run e).2 + (tape e).length))) :=
  _root_.CliqueMachine.simulate p k

#print axioms simulation

end FiniteMath.Verification.CliqueConstruction
