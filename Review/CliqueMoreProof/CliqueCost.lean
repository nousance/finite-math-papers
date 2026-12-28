module

public import Review.CliqueMoreProof.CliqueLanguage
public import Mathlib.Data.List.Forall2
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
/-!
# A computed bound for the running time

For each part of a program we compute a bound c n^a s^b, where s is the number of binary digits
of n, for its value or for the number of digits of its value, and for its running time. The
bounds of a fixed program are obtained by evaluation.
-/
namespace CliqueMore
open FiniteMath.Verification.CliqueConstruction

namespace Cost

/-- The bound c n^a s^b. -/
structure Mono where
  c : ℕ
  a : ℕ
  b : ℕ
deriving DecidableEq

def Mono.at (m : Mono) (n : ℕ) : ℕ := m.c * n^m.a * n.size^m.b

def Mono.add (x y : Mono) : Mono := ⟨x.c+y.c, max x.a y.a, max x.b y.b⟩
def Mono.mul (x y : Mono) : Mono := ⟨x.c*y.c, x.a+y.a, x.b+y.b⟩
def Mono.join (x y : Mono) : Mono := ⟨max x.c y.c, max x.a y.a, max x.b y.b⟩

/-- A bound for a value, or only for its number of digits. -/
inductive Bound
  | small (m : Mono)
  | big (m : Mono)
deriving DecidableEq

def Bound.bits : Bound → Mono
  | small m => ⟨m.c.log2+1+m.a+m.b, 0, 1⟩
  | big m => m

def Bound.Holds (n v : ℕ) : Bound → Prop
  | small m => v ≤ m.at n
  | big m => v.size ≤ m.at n

variable {n v w : ℕ} {x y : Mono} {A B : Bound}

section
variable (hn : 0 < n)
include hn

lemma size_pos : 0 < n.size := Nat.size_pos.mpr hn

lemma at_mono (h1 : x.c ≤ y.c) (h2 : x.a ≤ y.a) (h3 : x.b ≤ y.b) : x.at n ≤ y.at n :=
  Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.pow_le_pow_right hn h2)) (Nat.pow_le_pow_right (size_pos hn) h3)

lemma at_add : x.at n + y.at n ≤ (x.add y).at n := by
  have h1 : x.at n ≤ (⟨x.c, max x.a y.a, max x.b y.b⟩ : Mono).at n :=
    at_mono hn le_rfl (le_max_left _ _) (le_max_left _ _)
  have h2 : y.at n ≤ (⟨y.c, max x.a y.a, max x.b y.b⟩ : Mono).at n :=
    at_mono hn le_rfl (le_max_right _ _) (le_max_right _ _)
  refine (Nat.add_le_add h1 h2).trans_eq ?_
  simp only [Mono.at, Mono.add]; ring

lemma join_left : x.at n ≤ (x.join y).at n :=
  at_mono hn (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)

lemma join_right : y.at n ≤ (x.join y).at n :=
  at_mono hn (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)

omit hn in
lemma at_mul : (x.mul y).at n = x.at n * y.at n := by simp only [Mono.at, Mono.mul]; ring

omit hn in
lemma size_mul (a b : ℕ) : (a*b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self a) (Nat.lt_size_self b).le (Nat.two_pow_pos _)

omit hn in
lemma size_pow_le (a k : ℕ) : (a^k).size ≤ k*a.size + 1 := by
  rw [Nat.size_le, pow_succ, mul_comm k, pow_mul]
  have := Nat.pow_le_pow_left (Nat.lt_size_self a).le k
  have := Nat.two_pow_pos a.size
  have := Nat.pow_pos (n := k) this
  omega

omit hn in
lemma size_le_self (a : ℕ) : a.size ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self

/-- The digits of a value below c n^a s^b. -/
lemma size_at (m : Mono) : (m.at n).size ≤ (Bound.small m).bits.at n := by
  obtain ⟨c, a, b⟩ := m
  have hs := size_pos hn
  simp only [Mono.at, Bound.bits, pow_zero, pow_one, mul_one]
  have key : ∀ (a u : ℕ), 0 < u.size → u.size ≤ n.size → ∀ x : ℕ, (x*u^a).size ≤ x.size + a*n.size := by
    intro a u h0 hu x
    rw [Nat.size_le, pow_add]
    have h1 : u^a ≤ 2^(a*n.size) := by
      rw [mul_comm a, pow_mul]
      exact Nat.pow_le_pow_left ((Nat.lt_size_self u).le.trans (Nat.pow_le_pow_right (by decide) hu)) a
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self x) h1 (Nat.two_pow_pos _)
  have h1 := key a n hs le_rfl c
  have h2 := key b n.size (size_pos hs) (size_le_self _) (c*n^a)
  have h3 : (c.log2+1) ≤ (c.log2+1)*n.size := Nat.le_mul_of_pos_right _ hs
  have h4 : c.size ≤ c.log2+1 := Nat.size_le.mpr Nat.lt_log2_self
  rw [add_mul (c.log2+1+a), add_mul (c.log2+1)]
  omega

lemma Bound.Holds.bits (h : A.Holds n v) : v.size ≤ A.bits.at n := by
  cases A with
  | small m => exact (Nat.size_le_size h).trans (size_at hn m)
  | big m => exact h

omit hn in
lemma Bound.Holds.mono (h : A.Holds n v) (hw : w ≤ v) : A.Holds n w := by
  cases A with
  | small m => exact hw.trans h
  | big m => exact (Nat.size_le_size hw).trans h

end

/-! ## Bounds for the operations -/

def add : Bound → Bound → Bound
  | .small x, .small y => .small (x.add y)
  | A, B => .big ((A.bits.add B.bits).add ⟨1, 0, 0⟩)

def mul : Bound → Bound → Bound
  | .small x, .small y => .small (x.mul y)
  | A, B => .big (A.bits.add B.bits)

def meet : Bound → Bound → Bound
  | .small x, .small y => if y.a < x.a then .small y else .small x
  | .small x, .big _ => .small x
  | _, .small y => .small y
  | .big x, .big _ => .big x

def join : Bound → Bound → Bound
  | .small x, .small y => .small (x.join y)
  | A, B => .big (A.bits.join B.bits)

lemma size_add (a b : ℕ) : (a+b).size ≤ a.size + b.size + 1 := by
  rw [Nat.size_le, pow_succ, pow_add]
  have h1 := Nat.lt_size_self a
  have h2 := Nat.lt_size_self b
  have h3 := Nat.le_mul_of_pos_right (2^a.size) (Nat.two_pow_pos b.size)
  have h4 := Nat.le_mul_of_pos_left (2^b.size) (Nat.two_pow_pos a.size)
  omega

lemma holds_add (hn : 0 < n) (h1 : A.Holds n v) (h2 : B.Holds n w) : (add A B).Holds n (v+w) := by
  have general : (Bound.big ((A.bits.add B.bits).add ⟨1, 0, 0⟩)).Holds n (v+w) := by
    have := at_add hn (x := A.bits) (y := B.bits)
    have := at_add hn (x := A.bits.add B.bits) (y := ⟨1, 0, 0⟩)
    have := size_add v w
    have := h1.bits hn
    have := h2.bits hn
    simp only [Bound.Holds]
    simp only [Mono.at, pow_zero, mul_one] at *
    omega
  cases A <;> cases B <;> first | exact general | exact (Nat.add_le_add h1 h2).trans (at_add hn)

lemma holds_mul (hn : 0 < n) (h1 : A.Holds n v) (h2 : B.Holds n w) : (mul A B).Holds n (v*w) := by
  have general : (Bound.big (A.bits.add B.bits)).Holds n (v*w) :=
    ((size_mul v w).trans (Nat.add_le_add (h1.bits hn) (h2.bits hn))).trans (at_add hn)
  cases A <;> cases B <;> first | exact general | exact (Nat.mul_le_mul h1 h2).trans at_mul.ge

lemma holds_meet (h1 : A.Holds n v) (h2 : B.Holds n w) : (meet A B).Holds n (min v w) := by
  cases A <;> cases B <;> simp only [meet] <;> (try split_ifs) <;> first
    | exact Bound.Holds.mono (A := .small _) h1 (min_le_left _ _)
    | exact Bound.Holds.mono (A := .small _) h2 (min_le_right _ _)
    | exact Bound.Holds.mono (A := .big _) h1 (min_le_left _ _)

lemma holds_join_left (hn : 0 < n) (h1 : A.Holds n v) : (join A B).Holds n v := by
  have general : (Bound.big (A.bits.join B.bits)).Holds n v := (h1.bits hn).trans (join_left hn)
  cases A <;> cases B <;> first | exact general | exact h1.trans (join_left hn)

lemma holds_join_right (hn : 0 < n) (h1 : B.Holds n v) : (join A B).Holds n v := by
  have general : (Bound.big (A.bits.join B.bits)).Holds n v := (h1.bits hn).trans (join_right hn)
  cases A <;> cases B <;> first | exact general | exact h1.trans (join_right hn)

/-- A bound for `digits`. -/
def work (l : List Bound) : Mono := l.foldr (fun A m => A.bits.add m) ⟨1, 0, 0⟩

lemma work_le (hn : 0 < n) {l : List ℕ} {L : List Bound} (h : List.Forall₂ (fun v A => A.Holds n v) l L) :
    digits l ≤ (work L).at n := by
  induction h with
  | nil => simp [digits, work, Mono.at]
  | cons h1 _ ih =>
    have := h1.bits hn
    simp only [digits, List.map_cons, List.sum_cons] at ih ⊢
    refine le_trans ?_ (at_add hn)
    unfold work at ih
    omega

/-- The bounds for the value and the time, or nothing if the method fails. -/
def analyze : Program → List Bound → Option (Bound × Mono)
  | .number c, _ => some (.small ⟨c, 0, 0⟩, work [.small ⟨c, 0, 0⟩])
  | .var i, e => (e[i]?).map fun A => (A, work [A])
  | .add x y, e => (analyze x e).bind fun a => (analyze y e).map fun b =>
      (add a.1 b.1, (a.2.add b.2).add (work [a.1, b.1]))
  | .sub x y, e => (analyze x e).bind fun a => (analyze y e).map fun b =>
      (a.1, (a.2.add b.2).add (work [a.1, b.1]))
  | .mul x y, e => (analyze x e).bind fun a => (analyze y e).map fun b =>
      (mul a.1 b.1, (a.2.add b.2).add ((work [a.1, b.1]).mul (work [a.1, b.1])))
  | .div x y, e => (analyze x e).bind fun a => (analyze y e).map fun b =>
      (a.1, (a.2.add b.2).add ((work [a.1, b.1]).mul (work [a.1, b.1])))
  | .min x y, e => (analyze x e).bind fun a => (analyze y e).map fun b =>
      (meet a.1 b.1, (a.2.add b.2).add (work [a.1, b.1]))
  | .less x y, e => (analyze x e).bind fun a => (analyze y e).map fun b =>
      (.small ⟨1, 0, 0⟩, (a.2.add b.2).add (work [a.1, b.1]))
  | .shift x y, e => (analyze x e).bind fun a => (analyze y e).bind fun b =>
      match b.1 with
      | .small m => some (.big (a.1.bits.add m),
          (a.2.add b.2).add (work [a.1, b.1, .big (a.1.bits.add m)]))
      | .big _ => none
  | .digit x y, e => (analyze x e).bind fun a => (analyze y e).map fun b =>
      (.small ⟨1, 0, 0⟩, (a.2.add b.2).add (work [a.1, b.1]))
  | .length x, e => (analyze x e).map fun a => (.small a.1.bits, a.2.add (work [a.1]))
  | .choose c x y, e => (analyze c e).bind fun a => (analyze x e).bind fun b => (analyze y e).map fun d =>
      (join b.1 d.1, (a.2.add (b.2.join d.2)).add (work [a.1, join b.1 d.1]))
  | .bind x body, e => (analyze x e).bind fun a => (analyze body (a.1 :: e)).map fun b =>
      (b.1, (a.2.add b.2).add (work [a.1, b.1]))
  | .iterate count bound start body, e =>
      (analyze count e).bind fun k => (analyze bound e).bind fun m => (analyze start e).bind fun a =>
      match k.1 with
      | .small r => (analyze body (m.1 :: .small r :: e)).map fun b =>
          (m.1, (((k.2.add m.2).add a.2).add (work [k.1, m.1, a.1])).add
            (r.mul (b.2.add (work [k.1, m.1, .small r, m.1, b.1]))))
      | .big _ => none

theorem sound (hn : 0 < n) (p : Program) : ∀ {e : List ℕ} {E : List Bound} {r : Bound × Mono},
    List.Forall₂ (fun v A => A.Holds n v) e E → analyze p E = some r →
    r.1.Holds n (p.run e).1 ∧ (p.run e).2 ≤ r.2.at n := by
  have two {v w : ℕ} {A B : Bound} (h1 : A.Holds n v) (h2 : B.Holds n w) :
      digits [v, w] ≤ (work [A, B]).at n := work_le hn (.cons h1 (.cons h2 .nil))
  have three {s t u : ℕ} {x y z : Mono} (h1 : s ≤ x.at n) (h2 : t ≤ y.at n) (h3 : u ≤ z.at n) :
      s + t + u ≤ ((x.add y).add z).at n := by
    have := at_add hn (x := x) (y := y)
    have := at_add hn (x := x.add y) (y := z)
    omega
  have one {b : Prop} [Decidable b] : (Bound.small ⟨1, 0, 0⟩).Holds n (if b then 1 else 0) := by
    simp only [Bound.Holds, Mono.at]; split_ifs <;> simp
  induction p with
  | number c =>
    intro e E r _ h
    obtain rfl := Option.some.inj h
    have : (Bound.small ⟨c, 0, 0⟩).Holds n c := by simp [Bound.Holds, Mono.at]
    exact ⟨this, work_le hn (.cons this .nil)⟩
  | var i =>
    intro e E r he h
    simp only [analyze, Option.map_eq_some_iff] at h
    obtain ⟨A, hA, rfl⟩ := h
    have : A.Holds n (e.getD i 0) := by
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hA
      have hi' : i < e.length := he.length_eq ▸ hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
      exact he.get hi' hi
    exact ⟨this, work_le hn (.cons this .nil)⟩
  | add x y h1 h2 =>
    intro e E r he h
    simp only [analyze, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨a1, a2⟩ := h1 he ha
    obtain ⟨b1, b2⟩ := h2 he hb
    exact ⟨holds_add hn a1 b1, three a2 b2 (two a1 b1)⟩
  | sub x y h1 h2 =>
    intro e E r he h
    simp only [analyze, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨a1, a2⟩ := h1 he ha
    obtain ⟨b1, b2⟩ := h2 he hb
    exact ⟨a1.mono (Nat.sub_le _ _), three a2 b2 (two a1 b1)⟩
  | mul x y h1 h2 =>
    intro e E r he h
    simp only [analyze, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨a1, a2⟩ := h1 he ha
    obtain ⟨b1, b2⟩ := h2 he hb
    exact ⟨holds_mul hn a1 b1, three a2 b2 (by
      rw [at_mul, ← pow_two]; exact Nat.pow_le_pow_left (two a1 b1) 2)⟩
  | div x y h1 h2 =>
    intro e E r he h
    simp only [analyze, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨a1, a2⟩ := h1 he ha
    obtain ⟨b1, b2⟩ := h2 he hb
    exact ⟨a1.mono (Nat.div_le_self _ _), three a2 b2 (by
      rw [at_mul, ← pow_two]; exact Nat.pow_le_pow_left (two a1 b1) 2)⟩
  | min x y h1 h2 =>
    intro e E r he h
    simp only [analyze, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨a1, a2⟩ := h1 he ha
    obtain ⟨b1, b2⟩ := h2 he hb
    exact ⟨holds_meet a1 b1, three a2 b2 (two a1 b1)⟩
  | less x y h1 h2 =>
    intro e E r he h
    simp only [analyze, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨a1, a2⟩ := h1 he ha
    obtain ⟨b1, b2⟩ := h2 he hb
    exact ⟨one, three a2 b2 (two a1 b1)⟩
  | shift x y h1 h2 =>
    intro e E r he h
    simp only [analyze, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, ⟨B, bc⟩, hb, h⟩ := h
    obtain ⟨a1, a2⟩ := h1 he ha
    obtain ⟨b1, b2⟩ := h2 he hb
    cases B with
    | big m => exact absurd h (by simp)
    | small m =>
      obtain rfl := Option.some.inj h
      have b1' : (y.run e).1 ≤ m.at n := b1
      have hv : (Bound.big (a.1.bits.add m)).Holds n ((x.run e).1 * 2^(y.run e).1) := by
        refine le_trans ?_ (at_add hn)
        refine le_trans ?_ (Nat.add_le_add (a1.bits hn) b1')
        rw [Nat.size_le, pow_add]
        exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (Nat.two_pow_pos _)
      exact ⟨hv, three a2 b2 (work_le hn (.cons a1 (.cons b1 (.cons hv .nil))))⟩
  | digit x y h1 h2 =>
    intro e E r he h
    simp only [analyze, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨a1, a2⟩ := h1 he ha
    obtain ⟨b1, b2⟩ := h2 he hb
    exact ⟨one, three a2 b2 (two a1 b1)⟩
  | length x h1 =>
    intro e E r he h
    simp only [analyze, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    obtain ⟨a1, a2⟩ := h1 he ha
    exact ⟨a1.bits hn, (Nat.add_le_add a2 (work_le hn (.cons a1 .nil))).trans (at_add hn)⟩
  | choose c x y h1 h2 h3 =>
    intro e E r he h
    simp only [analyze, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, d, hd, rfl⟩ := h
    obtain ⟨a1, a2⟩ := h1 he ha
    obtain ⟨b1, b2⟩ := h2 he hb
    obtain ⟨d1, d2⟩ := h3 he hd
    simp only [Program.run]
    by_cases hc : (c.run e).1 ≠ 0
    · have hv := holds_join_left (B := d.1) hn b1
      simp only [if_pos hc]
      exact ⟨hv, three a2 (b2.trans (join_left hn)) (two a1 hv)⟩
    · have hv := holds_join_right (A := b.1) hn d1
      simp only [if_neg hc]
      exact ⟨hv, three a2 (d2.trans (join_right hn)) (two a1 hv)⟩
  | bind x body h1 h2 =>
    intro e E r he h
    simp only [analyze, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨a1, a2⟩ := h1 he ha
    obtain ⟨b1, b2⟩ := h2 (.cons a1 he) hb
    exact ⟨b1, three a2 b2 (two a1 b1)⟩
  | iterate count bound start body h1 h2 h3 h4 =>
    intro e E r he h
    simp only [analyze, Option.bind_eq_some_iff] at h
    obtain ⟨⟨K, kc⟩, hk, m, hm, a, ha, h⟩ := h
    obtain ⟨k1, k2⟩ := h1 he hk
    obtain ⟨m1, m2⟩ := h2 he hm
    obtain ⟨a1, a2⟩ := h3 he ha
    cases K with
    | big m => exact absurd h (by simp)
    | small R =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨b, hb, rfl⟩ := h
      have k1' : (count.run e).1 ≤ R.at n := k1
      simp only [Program.run]
      set k := (count.run e).1 with hkdef
      set M := (bound.run e).1
      set first := (count.run e).2 + (bound.run e).2 + (start.run e).2 + digits [k, M, (start.run e).1] with hfirst
      set round := (b.2.add (work [.small R, m.1, .small R, m.1, b.1])).at n with hround
      have start_le : first ≤ (((kc.add m.2).add a.2).add (work [.small R, m.1, a.1])).at n := by
        have e1 := three k2 m2 a2
        have e2 := work_le hn (.cons k1 (.cons m1 (.cons a1 .nil)))
        exact (Nat.add_le_add e1 e2).trans (at_add hn)
      have loop : ∀ j ≤ k, ∀ q : ℕ × ℕ, q = Nat.rec (min (start.run e).1 M, first)
          (fun i (p : ℕ × ℕ) => (min (body.run (p.1 :: i :: e)).1 M,
            p.2 + (body.run (p.1 :: i :: e)).2 + digits [k, M, i, p.1, (body.run (p.1 :: i :: e)).1])) j →
          m.1.Holds n q.1 ∧ q.2 ≤ first + j*round := by
        intro j hj
        induction j with
        | zero => rintro q rfl; exact ⟨m1.mono (min_le_right _ _), by simp⟩
        | succ j ih =>
          rintro q rfl
          obtain ⟨q1, q2⟩ := ih (by omega) _ rfl
          generalize hq : (Nat.rec (min (start.run e).1 M, first)
            (fun i (p : ℕ × ℕ) => (min (body.run (p.1 :: i :: e)).1 M,
              p.2 + (body.run (p.1 :: i :: e)).2 + digits [k, M, i, p.1, (body.run (p.1 :: i :: e)).1])) j : ℕ × ℕ) = q at q1 q2
          have i1 : (Bound.small R).Holds n j := (show j ≤ k by omega).trans k1'
          obtain ⟨b1, b2⟩ := h4 (e := q.1 :: j :: e) (.cons q1 (.cons i1 he)) hb
          have e1 := work_le hn (.cons k1 (.cons m1 (.cons i1 (.cons q1 (.cons b1 .nil)))))
          have e2 : _ ≤ round := (Nat.add_le_add b2 e1).trans (at_add hn)
          simp only [hq]
          refine ⟨m1.mono (min_le_right _ _), ?_⟩
          rw [add_one_mul]
          omega
      obtain ⟨l1, l2⟩ := loop k le_rfl _ rfl
      refine ⟨l1, l2.trans (le_trans ?_ (at_add hn))⟩
      rw [at_mul]
      exact Nat.add_le_add start_le (Nat.mul_le_mul_right _ k1')

end Cost
end CliqueMore
