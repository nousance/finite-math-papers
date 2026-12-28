module

public import Review.CliqueTopologyProof.RangesDefs

@[expose] public section

/-! # Certificates for the ranges with a point budget

The functions run in the kernel. A row has the first and the last `z` that it serves and the blocks of a
plan. The empty list stands for the construction without a plan. -/

namespace CliqueTopology.Budget

/-- An upper bound for the cost of a window, with equality from width 1 on. -/
def cost (w : ℕ) : ℕ := (4*w+12)/9

/-- The least `n` with `z ≤ r·n` and `n ≥ n₀` for one of the columns `(n₀, r)` of the table. -/
def least (z : ℕ) : ℕ :=
  bif Nat.blt (99*50808) (100*z) then max 50809 ((200*z+198)/199) else
  bif Nat.blt (49*22152) (50*z) then max 22153 ((100*z+98)/99) else
  bif Nat.blt (19*9790) (20*z) then max 9791 ((50*z+48)/49) else
  bif Nat.blt (9*3209) (10*z) then max 3210 ((20*z+18)/19) else
  bif Nat.blt (4*1252) (5*z) then max 1253 ((10*z+8)/9) else
  bif Nat.blt (3*467) (4*z) then max 468 ((5*z+3)/4) else
  bif Nat.blt (7*356) (10*z) then max 357 ((4*z+2)/3) else
  bif Nat.blt (2*215) (3*z) then max 216 ((10*z+6)/7) else max 10 ((3*z+1)/2)

/-- The lower bound for `n`, for the `k` values of `z` from `first` on. Here `x = X + 5`. -/
def room (first x b : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => Nat.ble (first+k+x+cost (first+k-b)) (least (first+k)) && room first x b k

/-- The second table: every `y` with `n < y < 2^E` occurs, for each pair `(n, E)`. -/
def pairs : List (ℕ × ℕ) := [(512, 412), (1024, 909), (1153, 1036), (2048, 1907), (4096, 3926),
  (8192, 8008), (16384, 16182), (65536, 65292)]

/-- The lower bound for the numbers `n` of the second table. -/
def special (first last x b : ℕ) (p : ℕ × ℕ) : Bool :=
  let z := min last (p.2-1)
  Nat.blt z first || Nat.ble (2*z) p.1 || Nat.ble (z+x+cost (z-b)) p.1

/-- The row serves all pairs `(n, z)` of both tables with `first ≤ z ≤ last` and `n < 2z`. -/
def good (p : ℕ × ℕ × List (ℕ × ℕ × ℕ)) : Bool :=
  match p.2.2 with
  | [] => room p.1 0 0 (p.2.1+1-p.1) && pairs.all (special p.1 p.2.1 0 0)
  | (_ :: _) => match Ranges.numbers p.2.2 with
    | none => false
    | some (b, top, U, X) =>
      Nat.ble (top+2) p.1 && Nat.ble U (2^(p.1-2)) && Nat.ble (p.1+1) (X+2^(p.1-1-b)) &&
        room p.1 (X+5) (b+2) (p.2.1+1-p.1) && pairs.all (special p.1 p.2.1 (X+5) (b+2))

end CliqueTopology.Budget
