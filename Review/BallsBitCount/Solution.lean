module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Size
public import Review.BallsBitCountProof.Cost
public import Review.BallsBitCountProof.Correct

@[expose] public section

/-! # The number of bit operations of the search

Companion to Paper 8, The largest rank balls in regular binary matrices, Corollary 6.3, first sentence. The program
`search` below computes M(n, d) and a maximizing center. It is written with the eight operations add, sub, mul, div,
mod, eq, le and bit, and it carries the number of bit operations along. An operation on numbers with s bits in all is
charged (s + 1)². -/

noncomputable section
namespace FiniteMath.Verification.BallsBitCount
open Finset
open scoped Classical

abbrev Table (n : ℕ) := Fin n → Fin n → Bool

def row {n : ℕ} (X : Table n) (i : Fin n) : Finset (Fin n) := univ.filter (fun j => X i j = true)
def col {n : ℕ} (X : Table n) (j : Fin n) : Finset (Fin n) := univ.filter (fun i => X i j = true)

/-- Every line sum is d. -/
def Regular {n : ℕ} (X : Table n) (d : ℕ) : Prop :=
  (∀ i, (row X i).card = d) ∧ (∀ j, (col X j).card = d)

def difference {n : ℕ} (Y X : Table n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if Y i j then (1 : ℝ) else 0) - if X i j then (1 : ℝ) else 0

/-- B_r(X): the tables with the individual line sums of X at rank distance at most r from X. -/
def ball {n : ℕ} (r : ℕ) (X : Table n) : ℕ :=
  #{Y : Table n | (∀ i, #{j | Y i j = true} = #{j | X i j = true}) ∧
    (∀ j, #{i | Y i j = true} = #{i | X i j = true}) ∧ (difference Y X).rank ≤ r}

/-- M(n, d), the largest ball of radius one. -/
def M (n d : ℕ) : ℕ := (univ.filter fun X : Table n => Regular X d).sup fun X => ball 1 X

/-- t full blocks of side d along the diagonal, then the remainder Y, and zeros elsewhere. -/
def withBlocks (d t : ℕ) {m : ℕ} (Y : Table m) : Table (t * d + m) := fun i j =>
  Fin.addCases (fun a => Fin.addCases (fun b => decide (a.val / d = b.val / d)) (fun _ => false) j)
    (fun a => Fin.addCases (fun _ => false) (fun b => Y a b) j) i

/-- A value together with the number of bit operations spent on it. -/
def Run (α : Type) : Type := α × ℕ
def Run.val {α : Type} (x : Run α) : α := Prod.fst x
def Run.cost {α : Type} (x : Run α) : ℕ := Prod.snd x

/-- Doing nothing is free, and the costs of consecutive steps add up. -/
instance : Monad Run where
  pure a := (a, 0)
  bind x f := ((f x.val).val, x.cost + (f x.val).cost)

/-- The operations on two natural numbers. -/
def Op : Type := ℕ → ℕ → ℕ
def Op.add : Op := fun a b => a + b
def Op.sub : Op := fun a b => a - b
def Op.mul : Op := fun a b => a * b
def Op.div : Op := fun a b => a / b
def Op.mod : Op := fun a b => a % b
/-- Comparisons give 1 for true and 0 for false. -/
def Op.eq : Op := fun a b => if a = b then 1 else 0
def Op.le : Op := fun a b => if a ≤ b then 1 else 0
/-- Bit number b of a. -/
def Op.bit : Op := fun a b => (a.testBit b).toNat

/-- One operation costs the square of the total bit length plus one, as the schoolbook methods do up to a constant. -/
def op (o : Op) (a b : ℕ) : Run ℕ := (o a b, (a.size + b.size + 1) ^ 2)

/-- The sum of f 0, ..., f (N - 1), with the cost of the counter. -/
def sum : ℕ → (ℕ → Run ℕ) → Run ℕ
  | 0, _ => pure 0
  | k + 1, f => do
    let s ← sum k f
    let x ← f k
    let _ ← op .add k 1
    op .add s x

/-- 2^m by doubling. -/
def pow2 : ℕ → Run ℕ
  | 0 => pure 1
  | k + 1 => do
    let p ← pow2 k
    let _ ← op .add k 1
    op .mul p 2

/-- The number of elements of a subset A of {0, ..., m - 1}, given by its bits. -/
def size (m A : ℕ) : Run ℕ := sum m fun i => op .bit A i

/-- The entry (i, j) of the square of order m whose entries are the bits of y, row by row. -/
def cell (m y i j : ℕ) : Run ℕ := do
  let a ← op .mul m i
  let k ← op .add a j
  op .bit y k

/-- Tests whether every line sum is d. -/
def regular (m y d : ℕ) : Run ℕ := do
  let r ← sum m fun i => do
    let s ← sum m fun j => cell m y i j
    op .eq s d
  let c ← sum m fun j => do
    let s ← sum m fun i => cell m y i j
    op .eq s d
  let s ← op .add r c
  let t ← op .add m m
  op .eq s t

/-- Selected cells with the wrong bit. -/
def wrong (m y A B C D : ℕ) : Run ℕ := sum m fun i => sum m fun j => do
  let a ← op .bit A i
  let b ← op .bit B i
  let c ← op .bit C j
  let e ← op .bit D j
  let x ← cell m y i j
  let ac ← op .mul a c
  let be ← op .mul b e
  let p ← op .add ac be
  let ae ← op .mul a e
  let bc ← op .mul b c
  let q ← op .add ae bc
  let x' ← op .sub 1 x
  let u ← op .mul p x'
  let v ← op .mul q x
  op .add u v

/-- Tests whether A, B (rows) and C, D (columns) are nonempty, #A = #B, #C = #D, with ones on A × C and B × D and zeros on
A × D and B × C. -/
def isMove (m y A B C D : ℕ) : Run ℕ := do
  let a ← size m A
  let b ← size m B
  let c ← size m C
  let e ← size m D
  let u ← op .eq a b
  let v ← op .eq c e
  let s ← op .le 1 a
  let t ← op .le 1 c
  let w ← wrong m y A B C D
  let z ← op .eq w 0
  let uv ← op .mul u v
  let st ← op .mul s t
  let p ← op .mul uv st
  op .mul p z

/-- The number of changes of rank one: all quadruples of subsets, each change being found twice. -/
def moves (m y : ℕ) : Run ℕ := do
  let N ← pow2 m
  let s ← sum N fun A => sum N fun B => sum N fun C => sum N fun D => isMove m y A B C D
  op .div s 2

/-- The binomial coefficient, by counting subsets. -/
def choose (d k : ℕ) : Run ℕ := do
  let N ← pow2 d
  sum N fun A => do
    let a ← size d A
    op .eq a k

/-- The weight binom(d, a) binom(d, b) of I × J if it is a nonempty all-one rectangle, and 0 otherwise. -/
def rectangle (m y d I J : ℕ) : Run ℕ := do
  let a ← size m I
  let b ← size m J
  let s ← op .le 1 a
  let t ← op .le 1 b
  let w ← wrong m y I 0 J 0
  let z ← op .eq w 0
  let f ← choose d a
  let g ← choose d b
  let st ← op .mul s t
  let p ← op .mul st z
  let fg ← op .mul f g
  op .mul p fg

/-- F_Y in (11). -/
def rectangles (m y d : ℕ) : Run ℕ := do
  let N ← pow2 m
  sum N fun I => sum N fun J => rectangle m y d I J

/-- The size of the ball for (n - m)/d full blocks and the remainder y, by (11). -/
def value (n d m y : ℕ) : Run ℕ := do
  let r ← op .sub n m
  let t ← op .div r d
  let t' ← op .sub t 1
  let tt ← op .mul t t'
  let pairs ← op .div tt 2
  let e ← op .add d d
  let c ← choose e d
  let h ← op .sub c 1
  let hh ← op .mul h h
  let x ← op .mul pairs hh
  let f ← rectangles m y d
  let tf ← op .mul t f
  let v ← moves m y
  let s ← op .add x tf
  let s' ← op .add s v
  op .add s' 1

/-- The best of f 0, ..., f (N - 1), compared by the first entry. -/
def scan : ℕ → (ℕ → Run (ℕ × ℕ × ℕ)) → Run (ℕ × ℕ × ℕ)
  | 0, _ => pure (0, 0, 0)
  | k + 1, f => do
    let b ← scan k f
    let x ← f k
    let _ ← op .add k 1
    let c ← op .le b.1 x.1
    pure (if c = 1 then x else b)

/-- The search: all squares of all orders m < 100 d with m ≤ n and m ≡ n modulo d. The answer consists of the value, the order m
and the code y of the remainder. -/
def search (n d : ℕ) : Run (ℕ × ℕ × ℕ) := do
  let N ← op .mul 100 d
  scan N fun m => do
    let a ← op .le m n
    let r ← op .sub n m
    let q ← op .mod r d
    let z ← op .eq q 0
    let g ← op .mul a z
    if g = 1 then do
      let mm ← op .mul m m
      let K ← pow2 mm
      scan K fun y => do
        let reg ← regular m y d
        if reg = 1 then do
          let v ← value n d m y
          pure (v, m, y)
        else pure (0, 0, 0)
    else pure (0, 0, 0)

/-- The square of order m coded by the bits of y. -/
def decoded (m y : ℕ) : Table m := fun i j => y.testBit (m * i + j)

/-- The search finds M(n, d) and a center attaining it: t full blocks and the square coded by y. -/
theorem search_correct {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) : ∃ t : ℕ,
    n = t * d + (search n d).val.2.1 ∧ Regular (decoded (search n d).val.2.1 (search n d).val.2.2) d ∧
      (search n d).val.1 = M n d ∧
      M n d = ball 1 (withBlocks d t (decoded (search n d).val.2.1 (search n d).val.2.2)) := by
  have w : @withBlocks = @BallsFin.withBlocks := by
    funext d t m Y; exact BallsFin.wb_eq d t Y
  have e1 : sum = BallsBits.sum := by
    funext N f
    induction N with
    | zero => rfl
    | succ k ih =>
      exact congrArg (fun s : BallsBits.Run ℕ => (do
        let s ← s
        let x ← (f k : BallsBits.Run ℕ)
        let _ ← BallsBits.op .add k 1
        BallsBits.op .add s x : BallsBits.Run ℕ)) ih
  have e2 : pow2 = BallsBits.pow2 := by
    funext N
    induction N with
    | zero => rfl
    | succ k ih =>
      exact congrArg (fun s : BallsBits.Run ℕ => (do
        let p ← s
        let _ ← BallsBits.op .add k 1
        BallsBits.op .mul p 2 : BallsBits.Run ℕ)) ih
  have e3 : scan = BallsBits.scan := by
    funext N f
    induction N with
    | zero => rfl
    | succ k ih =>
      exact congrArg (fun s : BallsBits.Run (ℕ × ℕ × ℕ) => (do
        let b ← s
        let x ← (f k : BallsBits.Run (ℕ × ℕ × ℕ))
        let _ ← BallsBits.op .add k 1
        let c ← BallsBits.op .le b.1 x.1
        pure (if c = 1 then x else b) : BallsBits.Run (ℕ × ℕ × ℕ))) ih
  have e4 : size = BallsBits.size := by unfold size BallsBits.size; rw [e1]; rfl
  have e5 : cell = BallsBits.cell := rfl
  have e6 : regular = BallsBits.regular := by unfold regular BallsBits.regular; rw [e1, e5]; rfl
  have e7 : wrong = BallsBits.wrong := by unfold wrong BallsBits.wrong; rw [e1, e5]; rfl
  have e8 : isMove = BallsBits.isMove := by unfold isMove BallsBits.isMove; rw [e4, e7]; rfl
  have e9 : moves = BallsBits.moves := by unfold moves BallsBits.moves; rw [e1, e2, e8]; rfl
  have e10 : choose = BallsBits.choose := by unfold choose BallsBits.choose; rw [e1, e2, e4]; rfl
  have e11 : rectangle = BallsBits.rectangle := by unfold rectangle BallsBits.rectangle; rw [e4, e7, e10]; rfl
  have e12 : rectangles = BallsBits.rectangles := by unfold rectangles BallsBits.rectangles; rw [e1, e2, e11]; rfl
  have e13 : value = BallsBits.value := by unfold value BallsBits.value; rw [e9, e10, e12]; rfl
  have e : search = BallsBits.search := by unfold search BallsBits.search; rw [e2, e3, e6, e13]; rfl
  rw [w, e]
  exact BallsBits.search_correct hd hn

/-- It takes 2^(O(d²)) (log n)^(O(1)) bit operations. Here n.size is the bit length of n. -/
theorem search_cost : ∃ k : ℕ, ∀ n d : ℕ, 1 ≤ d → (search n d).cost ≤ 2 ^ (k * d ^ 2) * (n.size + 1) ^ 2 := by
  have e1 : sum = BallsBits.sum := by
    funext N f
    induction N with
    | zero => rfl
    | succ k ih =>
      exact congrArg (fun s : BallsBits.Run ℕ => (do
        let s ← s
        let x ← (f k : BallsBits.Run ℕ)
        let _ ← BallsBits.op .add k 1
        BallsBits.op .add s x : BallsBits.Run ℕ)) ih
  have e2 : pow2 = BallsBits.pow2 := by
    funext N
    induction N with
    | zero => rfl
    | succ k ih =>
      exact congrArg (fun s : BallsBits.Run ℕ => (do
        let p ← s
        let _ ← BallsBits.op .add k 1
        BallsBits.op .mul p 2 : BallsBits.Run ℕ)) ih
  have e3 : scan = BallsBits.scan := by
    funext N f
    induction N with
    | zero => rfl
    | succ k ih =>
      exact congrArg (fun s : BallsBits.Run (ℕ × ℕ × ℕ) => (do
        let b ← s
        let x ← (f k : BallsBits.Run (ℕ × ℕ × ℕ))
        let _ ← BallsBits.op .add k 1
        let c ← BallsBits.op .le b.1 x.1
        pure (if c = 1 then x else b) : BallsBits.Run (ℕ × ℕ × ℕ))) ih
  have e4 : size = BallsBits.size := by unfold size BallsBits.size; rw [e1]; rfl
  have e5 : cell = BallsBits.cell := rfl
  have e6 : regular = BallsBits.regular := by unfold regular BallsBits.regular; rw [e1, e5]; rfl
  have e7 : wrong = BallsBits.wrong := by unfold wrong BallsBits.wrong; rw [e1, e5]; rfl
  have e8 : isMove = BallsBits.isMove := by unfold isMove BallsBits.isMove; rw [e4, e7]; rfl
  have e9 : moves = BallsBits.moves := by unfold moves BallsBits.moves; rw [e1, e2, e8]; rfl
  have e10 : choose = BallsBits.choose := by unfold choose BallsBits.choose; rw [e1, e2, e4]; rfl
  have e11 : rectangle = BallsBits.rectangle := by unfold rectangle BallsBits.rectangle; rw [e4, e7, e10]; rfl
  have e12 : rectangles = BallsBits.rectangles := by unfold rectangles BallsBits.rectangles; rw [e1, e2, e11]; rfl
  have e13 : value = BallsBits.value := by unfold value BallsBits.value; rw [e9, e10, e12]; rfl
  have e : search = BallsBits.search := by unfold search BallsBits.search; rw [e2, e3, e6, e13]; rfl
  rw [e]
  exact BallsBits.search_cost

end FiniteMath.Verification.BallsBitCount
