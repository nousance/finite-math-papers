module

public import Review.BinaryProductProof.GrowCheck

@[expose] public section

/-! # Certificates for the recurrence of the numbers `L_a` and for the final sum

The numbers `L_0, L_1, …` of one representative are the digits of one number to the base `2^64`. A tree
collects the sum of these numbers over all pairs of a representative and a point that lead to each
representative. -/

noncomputable section
namespace SignProjection.Grow.Six

inductive Bank where
  | leaf : Nat → Bank
  | node : Bank → Bank → Bank

/-- Continue with an evaluated number. -/
def force {A : Type} (x : Nat) (f : Nat → A) : A := @Nat.rec (fun _ => A) (f 0) (fun n _ => f (Nat.succ n)) x

/-- Add `v` at place `i` of a tree of depth `k` and continue with the result. -/
def put (k i v : Nat) : Bank → (Bank → Bool) → Bool :=
  @Nat.rec (fun _ => Bank → (Bank → Bool) → Bool)
    (fun t f => @Bank.rec (fun _ => Bool) (fun n => force (Nat.add n v) fun n => f (.leaf n)) (fun a b _ _ => f (.node a b)) t)
    (fun k g t f => @Bank.rec (fun _ => Bool) (fun n => f (.leaf n))
      (fun a b _ _ => cond (has i k) (g b fun b => f (.node a b)) (g a fun a => f (.node a b))) t) k

def look (k i : Nat) : Bank → Nat :=
  @Nat.rec (fun _ => Bank → Nat) (fun t => @Bank.rec (fun _ => Nat) (fun n => n) (fun _ _ _ _ => 0) t)
    (fun k g t => @Bank.rec (fun _ => Nat) (fun _ => 0) (fun a b _ _ => cond (has i k) (g b) (g a)) t) k

def blank : Nat → Bank
  | 0 => .leaf 0
  | k+1 => .node (blank k) (blank k)

/-- The number with digits `l` to the base `2^s`. -/
def pack (s : Nat) (l : List Nat) : Nat :=
  @List.rec Nat (fun _ => Nat) 0 (fun a _ r => Nat.add a (Nat.shiftLeft r s)) l

/-- Digit `a` is multiplied by `n + a`. -/
def packTimes (s : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | n, a::l => Nat.add (Nat.mul n a) (Nat.shiftLeft (packTimes s (Nat.succ n) l) s)

def putAll (v : Nat) (l : List Nat) : Bank → (Bank → Bool) → Bool :=
  @List.rec Nat (fun _ => Bank → (Bank → Bool) → Bool) (fun t f => f t)
    (fun m _ g t f => put 11 (target m) v t fun t => g t f) l

/-- Send the numbers of each representative to the next ones. -/
def gather (l : List Rep) : Bank → (Bank → Bool) → Bool :=
  @List.rec Rep (fun _ => Bank → (Bank → Bool) → Bool) (fun t f => f t)
    (fun r _ g t f => force (pack 64 r.row) fun v => putAll v r.moves t fun t => g t f) l

def bounded (s : Nat) (l : List Nat) : Bool :=
  @List.rec Nat (fun _ => Bool) true (fun a _ r => Nat.blt a (Nat.shiftLeft 1 s) && r) l

/-- `(a+1) L_{a+1} + a L_a = n L_a + (the sum over the pairs that lead here)`, for all `a` at once. -/
def balance (t : Bank) (i : Nat) (r : Rep) : Bool :=
  Nat.beq (Nat.add (packTimes 64 0 r.row) (Nat.shiftLeft (packTimes 64 0 r.row) 64))
    (Nat.shiftLeft (Nat.add (Nat.mul (Nat.sub 32 r.moves.length) (pack 64 r.row)) (look 11 i t)) 64) &&
  (Nat.beq (r.row.headD 0) (cond (Nat.beq i 0) 1 0) && (bounded 40 r.row && (Nat.ble r.row.length 33 && Nat.ble r.moves.length 32)))

def balanced (t : Bank) (l : List Rep) : Nat → Bool :=
  @List.rec Rep (fun _ => Nat → Bool) (fun _ => true) (fun r _ g i => balance t i r && g (Nat.succ i)) l

theorem next_part {i k : Nat} {l m : List Rep} (len : l.length = k) (h1 : allOk i l = true) (h2 : allOk (i+k) m = true) :
    allOk i (l ++ m) = true := by
  subst len
  induction l generalizing i with
  | nil => exact h2
  | cons r l ih =>
    rw [List.cons_append, allOk, Bool.and_eq_true, Bool.and_eq_true]
    rw [allOk, Bool.and_eq_true, Bool.and_eq_true] at h1
    exact ⟨h1.1, h1.2.1, ih h1.2.2 (by rw [List.length_cons, show i + (l.length+1) = i.succ + l.length by omega] at h2; exact h2)⟩

/-! ## The final sum -/

/-- The sum of the products of the packed rows of all representatives with `q` forms. -/
def joint (q : Nat) (l : List Rep) : Nat → (Nat → Bool) → Bool :=
  @List.rec Rep (fun _ => Nat → (Nat → Bool) → Bool) (fun s f => f s)
    (fun r _ g s f => cond (Nat.beq (Nat.add r.col.length 5) q)
      (force (Nat.add s (Nat.mul (pack 4320 r.row) (pack 160 r.col))) fun s => g s f) (g s f)) l

def factorials : Nat → Nat
  | 0 => 1
  | n+1 => Nat.mul (Nat.succ n) (factorials n)

/-- The entries of the table: `a`, `b`, `q` and `J_5(a,b,q)`. -/
def entries (q : Nat) (l : List (Nat × Nat × Nat × Nat)) : Nat → (Nat → Bool) → Bool :=
  @List.rec (Nat × Nat × Nat × Nat) (fun _ => Nat → (Nat → Bool) → Bool) (fun s f => f s)
    (fun e _ g s f => cond (Nat.beq e.2.2.1 q)
      (force (Nat.add s (Nat.shiftLeft (Nat.div (Nat.mul 23040 e.2.2.2) (factorials e.1))
        (Nat.add (Nat.mul 4320 e.1) (Nat.mul 160 (Nat.sub e.2.1 6))))) fun s => g s f) (g s f)) l

/-- All entries are whole after the division, small and in the range of the digits. -/
def entriesOk (l : List (Nat × Nat × Nat × Nat)) : Bool :=
  @List.rec (Nat × Nat × Nat × Nat) (fun _ => Bool) true
    (fun e _ r => Nat.beq (Nat.mul (Nat.div (Nat.mul 23040 e.2.2.2) (factorials e.1)) (factorials e.1)) (Nat.mul 23040 e.2.2.2) &&
      (Nat.blt (Nat.div (Nat.mul 23040 e.2.2.2) (factorials e.1)) (Nat.shiftLeft 1 144) &&
      (Nat.blt e.1 33 && (Nat.ble 6 e.2.1 && (Nat.blt e.2.1 33 && (Nat.blt e.2.2.1 33 && r)))))) l

/-- The rows are short and small, and the number of forms is at most 32. -/
def shortCols (l : List Rep) : Bool :=
  @List.rec Rep (fun _ => Bool) true (fun r _ g => bounded 100 r.col && (Nat.ble r.col.length 27 && g)) l

end SignProjection.Grow.Six
