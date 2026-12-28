module

public import Review.CliqueMoreProof.CliqueRows

@[expose] public section
/-!
# Building a graph from a list of blocks

The core consists of the first m numbers. For each further vertex we give the number whose
binary digits are its smaller neighbours. Nothing has to be proved about this function, since the
resulting graph is evaluated.
-/
namespace CliqueMore

/-- Ones at the first k places. -/
def full (k : ℕ) : ℕ := 2^k-1

/-- The data vertices r < q whose address contains slot j. The slots are the l positions and then
g pairs of checks. -/
def visible (l j : ℕ) : ℕ := (List.range (2^l)).foldl (fun acc r =>
  let zeros := ((List.range l).filter fun i => !r.testBit i).length
  if (if j < l then !r.testBit j else zeros.testBit ((j-l)/2) == ((j-l)%2 == 1)) then acc + 2^r else acc) 0

/-- The rows of one block (a, l, t, g) whose first vertex is e. The data are the digits of w. -/
def blockRows (e w : ℕ) (b : ℕ × ℕ × ℕ × ℕ) : List ℕ :=
  let (a, l, t, g) := b
  let q := 2^l
  let start := a-g+(t-1)*q
  let slots := l+2*g
  let witness := q-1+2*g
  ((List.range slots).map fun j =>
    let own := if j < l then full (2^j)*2^(2^j-1) else 2^(q-1+(j-l))
    full start + (full witness - own)*2^start + visible l j*2^(start+witness) + full j*2^e) ++
  (List.range t).map fun i =>
    full (a-g+i*q) + full witness*2^start + (w/2^(a+i*q)%2^q)*2^(start+witness) + full slots*2^e

/-- All rows of the blocks, where the first new vertex is e. -/
def blocksRows (w : ℕ) : ℕ → List (ℕ × ℕ × ℕ × ℕ) → List ℕ
  | _, [] => []
  | e, b :: l => blockRows e w b ++ blocksRows w (e+(b.2.1+2*b.2.2.2+b.2.2.1)) l

/-- One vertex with i neighbours in the core for each digit one of d at a place i < k. -/
def digitRows (d k : ℕ) : List ℕ := ((List.range k).filter fun i => d.testBit i).map full

/-- Put a list of numbers below 2^w into one number. -/
def packRows (w : ℕ) (rows : List ℕ) : ℕ := rows.foldr (fun r acc => r+2^w*acc) 0

/-- Read a row again. The core vertices are pairwise adjacent. -/
def readRow (m w R v : ℕ) : ℕ :=
  bif Nat.blt v m then Nat.sub (Nat.pow 2 v) 1 else
    Nat.mod (Nat.shiftRight R (Nat.mul w (Nat.sub v m))) (Nat.pow 2 w)

end CliqueMore
