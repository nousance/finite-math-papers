module

public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
/-!
# The construction as functions of natural numbers

The core consists of the vertices below m. A block has t selectors, 2^ℓ addresses and
g pairs of checks, and begins at place a. Its vertices are numbered from zero: the ℓ positions,
the 2g checks, then the selectors. The bits of all blocks and of the g lowest vertices
form one word w.
-/
namespace CliqueMore
open Finset

/-- Logarithm of the number of addresses in round h, and the number of selectors when the
round starts at place a. The number zero means that there is no block. -/
def wide (N s h : ℕ) : ℕ := N - (s*(h+1)+2)

def count (N s g m h a : ℕ) : ℕ :=
  if s*(h+1)+2 ≤ N ∧ g ≤ 2^wide N s h ∧ 4*2^wide N s h < m-a then (m-a)/2^wide N s h - 2 else 0

/-- First place that is not covered by the first h rounds. -/
def place (N s g m : ℕ) : ℕ → ℕ
  | 0 => g
  | h+1 => place N s g m h + count N s g m h (place N s g m h) * 2^wide N s h

def rows (N s g m h : ℕ) : ℕ := count N s g m h (place N s g m h)

/-- Number of vertices of a block, and of all blocks before round h. -/
def weight (N s g m h : ℕ) : ℕ :=
  if rows N s g m h = 0 then 0 else wide N s h + 2*g + rows N s g m h

def before (N s g m h : ℕ) : ℕ := ∑ i ∈ range h, weight N s g m i

def zeros (ℓ r : ℕ) : ℕ := ∑ x ∈ range ℓ, if r.testBit x then 0 else 1

def address (ℓ r x : ℕ) : Bool :=
  if x < ℓ then !r.testBit x else (zeros ℓ r).testBit ((x-ℓ)/2) == decide ((x-ℓ)%2 = 1)

/-- Is core vertex d adjacent to vertex x of the block? -/
def link (w g a ℓ t d x : ℕ) : Bool :=
  let o := a - g + (t-1)*2^ℓ
  let e := d - o + 1
  let r := e - (2^ℓ + 2*g)
  if d < o then decide (x < ℓ+2*g) || decide (d < a - g + (x-(ℓ+2*g))*2^ℓ)
  else if e < 2^ℓ + 2*g then
    decide (ℓ+2*g ≤ x) || decide (x ≠ if e < 2^ℓ then e.size-1 else ℓ + (e-2^ℓ))
  else if r < 2^ℓ then
    if x < ℓ+2*g then address ℓ r x else w.testBit (a + (x-(ℓ+2*g))*2^ℓ + r)
  else false

/-- Number of core vertices adjacent to selector i, or to no selector if i = t, and to all
positions and checks in the set with binary digits T. -/
def seen (w g m a ℓ t i T : ℕ) : ℕ :=
  #{d ∈ range m | (i = t ∨ link w g a ℓ t d (ℓ+2*g+i)) ∧
    ∀ x < ℓ+2*g, T.testBit x → link w g a ℓ t d x}

/-- Number of cliques that meet the block. -/
def added (w g m a ℓ t : ℕ) : ℕ :=
  if t = 0 then 0 else (∑ i ∈ range (t+1), ∑ T ∈ range (2^(ℓ+2*g)), 2^seen w g m a ℓ t i T) - 2^m

def total (N s g m w : ℕ) : ℕ :=
  (∑ j ∈ range g, 2^(j + if w.testBit j then 1 else 0)) +
    ∑ h ∈ range N, added w g m (place N s g m h) (wide N s h) (rows N s g m h)

/-- Correct one digit after another, from the lowest. -/
def word (N s g m y : ℕ) : ℕ → ℕ
  | 0 => 0
  | p+1 => let w := word N s g m y p
    if (total N s g m w).testBit p = y.testBit p then w else w + 2^p

/-- What remains for the vertices attached to the core alone, minus their number, plus one. -/
def rest (b m x : ℕ) : ℕ → ℕ
  | 0 => x
  | j+1 => rest b m x j - 2^min (m+j-b) ((rest b m x j).size-1) + 1

def degree (b m x j : ℕ) : ℕ := b + min (m+j-b) ((rest b m x j).size-1)

/-- Adjacency of u and v for v < u. First the core, then f vertices attached to an initial
segment, then g vertices for the lowest places, then the blocks. -/
def edge (N s g m b w x f u v : ℕ) : Bool :=
  if u < m then true
  else if u < m+f then decide (v < degree b m x (u-m))
  else if u < m+f+g then decide (v < (u-(m+f)) + if w.testBit (u-(m+f)) then 1 else 0)
  else decide (∃ h ∈ range N, before N s g m h ≤ u-(m+f+g) ∧
    u-(m+f+g) < before N s g m h + weight N s g m h ∧
    if v < m then link w g (place N s g m h) (wide N s h) (rows N s g m h) v
        (u-(m+f+g) - before N s g m h)
      else m+f+g+before N s g m h ≤ v ∧ v < m+f+g+before N s g m h + (wide N s h + 2*g))

/-- The number of free vertices, and the start value for `rest`. -/
def free (n N s g m : ℕ) : ℕ := n - (m + g + before N s g m N)

def excess (y b m c f : ℕ) : ℕ := (y - (2^m + c)) / 2^b - (f-1)

/-- Adjacency for all pairs, for given parameters. -/
def matrix (n y N s g m u v : ℕ) : Bool :=
  let b := place N s g m N
  let w := word N s g m y b
  let f := free n N s g m
  let x := excess y b m (total N s g m w) f
  if v < u then edge N s g m b w x f u v else if u < v then edge N s g m b w x f v u else false

end CliqueMore
