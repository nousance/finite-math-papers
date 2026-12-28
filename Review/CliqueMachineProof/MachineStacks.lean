module

public import Review.CliqueMachineProof.MachineCommand
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Size
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
/-!
# Stacks of numbers

The machine has an input stack, an output stack, two stacks of numbers and five auxiliary stacks
of binary digits. A number is a list of its digits, lowest digit on top, followed by a separator.
-/
namespace CliqueMachine
open Function (update)

inductive Reg
  /-- input -/
  | I
  /-- output -/
  | O
  /-- numbers -/
  | V
  /-- numbers put aside -/
  | W
  | X | Y | Z | C | D
deriving DecidableEq, Fintype

abbrev Sym : Reg → Type
  | .I => Bool ⊕ Bool
  | .O => Bool
  | .V => Option Bool
  | .W => Option Bool
  | .X => Bool
  | .Y => Bool
  | .Z => Bool
  | .C => Bool
  | .D => Bool

instance : ∀ k, Fintype (Sym k)
  | .I => inferInstanceAs (Fintype (Bool ⊕ Bool))
  | .O => inferInstanceAs (Fintype Bool)
  | .V => inferInstanceAs (Fintype (Option Bool))
  | .W => inferInstanceAs (Fintype (Option Bool))
  | .X => inferInstanceAs (Fintype Bool)
  | .Y => inferInstanceAs (Fintype Bool)
  | .Z => inferInstanceAs (Fintype Bool)
  | .C => inferInstanceAs (Fintype Bool)
  | .D => inferInstanceAs (Fintype Bool)

abbrev Com := Cmd Sym

def st (i : List (Bool ⊕ Bool)) (o : List Bool) (v w : List (Option Bool)) (x y z c d : List Bool) : Stacks Sym
  | .I => i
  | .O => o
  | .V => v
  | .W => w
  | .X => x
  | .Y => y
  | .Z => z
  | .C => c
  | .D => d

section
variable {i i' : List (Bool ⊕ Bool)} {o o' : List Bool} {v v' w w' : List (Option Bool)}
  {x x' y y' z z' c c' d d' : List Bool}

@[simp] lemma st_I : st i o v w x y z c d .I = i := rfl
@[simp] lemma st_O : st i o v w x y z c d .O = o := rfl
@[simp] lemma st_V : st i o v w x y z c d .V = v := rfl
@[simp] lemma st_W : st i o v w x y z c d .W = w := rfl
@[simp] lemma st_X : st i o v w x y z c d .X = x := rfl
@[simp] lemma st_Y : st i o v w x y z c d .Y = y := rfl
@[simp] lemma st_Z : st i o v w x y z c d .Z = z := rfl
@[simp] lemma st_C : st i o v w x y z c d .C = c := rfl
@[simp] lemma st_D : st i o v w x y z c d .D = d := rfl

@[simp] lemma up_I : update (st i o v w x y z c d) .I i' = st i' o v w x y z c d := by
  funext k; cases k <;> rfl
@[simp] lemma up_O : update (st i o v w x y z c d) .O o' = st i o' v w x y z c d := by
  funext k; cases k <;> rfl
@[simp] lemma up_V : update (st i o v w x y z c d) .V v' = st i o v' w x y z c d := by
  funext k; cases k <;> rfl
@[simp] lemma up_W : update (st i o v w x y z c d) .W w' = st i o v w' x y z c d := by
  funext k; cases k <;> rfl
@[simp] lemma up_X : update (st i o v w x y z c d) .X x' = st i o v w x' y z c d := by
  funext k; cases k <;> rfl
@[simp] lemma up_Y : update (st i o v w x y z c d) .Y y' = st i o v w x y' z c d := by
  funext k; cases k <;> rfl
@[simp] lemma up_Z : update (st i o v w x y z c d) .Z z' = st i o v w x y z' c d := by
  funext k; cases k <;> rfl
@[simp] lemma up_C : update (st i o v w x y z c d) .C c' = st i o v w x y z c' d := by
  funext k; cases k <;> rfl
@[simp] lemma up_D : update (st i o v w x y z c d) .D d' = st i o v w x y z c d' := by
  funext k; cases k <;> rfl
end

/-- Calculate the next position. -/
macro "tidy" : tactic => `(tactic| simp only [up_I, up_O, up_V, up_W, up_X, up_Y, up_Z, up_C, up_D, st_I, st_O,
  st_V, st_W, st_X, st_Y, st_Z, st_C, st_D, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil])

/-! ## Moving symbols -/

/-- Move symbols from k to k' as long as φ allows it. This reverses their order. -/
def pour (k k' : Reg) (φ : Sym k → Option (Sym k')) : Com :=
  .loop k (fun o => (o.bind φ).isSome) (.pop k fun o => match o.bind φ with
    | some b => .push k' b
    | none => .skip)

lemma pour_does {k k' : Reg} (hk : k ≠ k') {φ : Sym k → Option (Sym k')} (l : List (Sym k')) :
    ∀ {m r : List (Sym k)} {S : Stacks Sym}, m.map φ = l.map some → S k = m ++ r → r.head?.bind φ = none →
      Does (pour k k' φ) S (update (update S k r) k' (l.reverse ++ S k')) (3*l.length+1) := by
  induction l with
  | nil =>
    intro m r S hm hS hr
    obtain rfl : m = [] := by simpa using hm
    have : update (update S k r) k' (([] : List (Sym k')).reverse ++ S k') = S := by
      rw [show r = S k by simpa using hS.symm]; simp
    rw [this]
    exact .stop (by rw [hS]; simp [hr])
  | cons b l ih =>
    intro m r S hm hS hr
    obtain ⟨a, m, rfl⟩ : ∃ a m', m = a :: m' := by
      cases m with
      | nil => simp at hm
      | cons a m => exact ⟨a, m, rfl⟩
    simp only [List.map_cons, List.cons.injEq] at hm
    have h1 : Does (.pop k fun o => match o.bind φ with
        | some b => .push k' b
        | none => .skip) S (update (update S k (m ++ r)) k' (b :: S k')) 2 := by
      refine .pop (o := some a) (by rw [hS]; rfl) rfl ?_
      simp only [Option.bind_some, hm.1]
      refine .push ?_
      rw [hS, Function.update_of_ne hk.symm]; rfl
    have h2 := ih (S := update (update S k (m ++ r)) k' (b :: S k')) hm.2
      (by rw [Function.update_of_ne hk, Function.update_self]) hr
    have h3 := (Does.again (p := fun o => (o.bind φ).isSome) (by rw [hS]; simp [hm.1]) h1 h2).mono
      (U := 3*(b :: l).length+1) (by simp only [List.length_cons]; omega)
    refine Eq.mp (congrArg (fun S' => Does _ S S' _) ?_) h3
    rw [Function.update_comm hk.symm, Function.update_idem, Function.update_idem, Function.update_self]
    simp

/-- Empty a stack. -/
def clear (k : Reg) : Com := .loop k Option.isSome (.pop k fun _ => .skip)

lemma clear_does {k : Reg} (l : List (Sym k)) : ∀ {S : Stacks Sym}, S k = l →
    Does (clear k) S (update S k []) (3*l.length+1) := by
  induction l with
  | nil =>
    intro S hS
    have h : Does (clear k) S S 1 := .stop (by rw [hS]; rfl)
    rw [← hS, Function.update_eq_self]
    exact h.mono (by omega)
  | cons a l ih =>
    intro S hS
    have h1 : Does (.pop k fun _ => .skip) S (update S k l) 2 := .pop rfl (by rw [hS]; rfl) .skip
    have h2 := ih (S := update S k l) (Function.update_self ..)
    rw [Function.update_idem] at h2
    refine (Does.again (by rw [hS]; rfl) h1 h2).mono ?_
    simp only [List.length_cons]; omega

/-! ## Numbers -/

/-- A stack of numbers. -/
def enc : List ℕ → List (Option Bool)
  | [] => []
  | a :: L => a.bits.map some ++ none :: enc L

/-- The same in reverse, as it lies on the second stack. -/
def encW : List ℕ → List (Option Bool)
  | [] => []
  | a :: L => none :: (a.bits.reverse.map some ++ encW L)

/-- The number of symbols. -/
def wt (L : List ℕ) : ℕ := (L.map fun a => a.size+1).sum

@[simp] lemma wt_nil : wt [] = 0 := rfl
@[simp] lemma wt_cons (a : ℕ) (L : List ℕ) : wt (a :: L) = a.size + 1 + wt L := by simp [wt]

lemma bits_length (a : ℕ) : a.bits.length = a.size := Nat.size_eq_bits_len a

lemma bits_two_mul {a : ℕ} (b : Bool) (h : a ≠ 0 ∨ b = true) : (2*a+b.toNat).bits = b :: a.bits := by
  cases b with
  | false => simpa using Nat.bit0_bits a (by simpa using h)
  | true => simp

lemma bits_pos {a : ℕ} (h : a ≠ 0) : a.bits = decide (a%2 = 1) :: (a/2).bits := by
  conv_lhs => rw [show a = 2*(a/2) + (decide (a%2 = 1)).toNat by
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h] <;> omega]
  refine bits_two_mul _ ?_
  rcases Nat.mod_two_eq_zero_or_one a with h' | h'
  · left; omega
  · right; simp [h']

@[simp] lemma bits_zero : (0:ℕ).bits = [] := Nat.zero_bits

/-- The value of digits, lowest first. -/
def low : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2*low l

/-- The value of digits, highest first, put after the number m. -/
def high (l : List Bool) (m : ℕ) : ℕ := l.foldl (fun m b => 2*m+b.toNat) m

@[simp] lemma high_nil (m : ℕ) : high [] m = m := rfl
@[simp] lemma high_cons (b : Bool) (l : List Bool) (m : ℕ) : high (b :: l) m = high l (2*m+b.toNat) := rfl

lemma high_append (l k : List Bool) (m : ℕ) : high (l ++ k) m = high k (high l m) := by simp [high]

lemma high_reverse (l : List Bool) (m : ℕ) : high l.reverse m = low l + 2^l.length*m := by
  induction l with
  | nil => simp [low]
  | cons b l ih =>
    rw [List.reverse_cons, high_append, ih]
    simp only [high_cons, high_nil, low, List.length_cons, pow_succ]; ring

lemma low_bits (a : ℕ) : low a.bits = a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    by_cases h : a = 0
    · subst h; rfl
    · rw [bits_pos h, low, ih _ (by omega)]
      rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h] <;> omega

@[simp] lemma high_bits (a : ℕ) : high a.bits.reverse 0 = a := by simp [high_reverse, low_bits]

/-- The digits of a number are determined by its value. -/
lemma low_lt (l : List Bool) : low l < 2^l.length := by
  induction l with
  | nil => simp [low]
  | cons b l ih => cases b <;> simp [low, pow_succ] <;> omega

/-- The usual position: two stacks of numbers, and empty auxiliary stacks. -/
def N (i : List (Bool ⊕ Bool)) (o d : List Bool) (L M : List ℕ) : Stacks Sym :=
  st i o (enc L) (encW M) [] [] [] [] d

section
variable {i : List (Bool ⊕ Bool)} {o d x y z c : List Bool} {v w : List (Option Bool)} {L M : List ℕ} {a b : ℕ}

/-- Take the top number apart. -/
def takeX : Com := pour .V .X id ;; .pop .V fun _ => .skip

lemma takeX_does : Does takeX (st i o (enc (a :: L)) w x y z c d)
    (st i o (enc L) w (a.bits.reverse ++ x) y z c d) (3*a.size+3) := by
  have h := pour_does (k := .V) (k' := .X) (by decide) (φ := id) a.bits (m := a.bits.map some)
    (r := none :: enc L) (S := st i o (enc (a :: L)) w x y z c d) (by simp) rfl rfl
  simp only [up_V, up_X, st_X, bits_length] at h
  unfold takeX
  refine .seq h (T' := 1+1) (.popThen ?_)
  tidy
  exact .skip

def takeY : Com := takeX ;; pour .X .Y some
def takeZ : Com := takeX ;; pour .X .Z some

lemma takeY_does : Does takeY (st i o (enc (a :: L)) w [] y z c d)
    (st i o (enc L) w [] (a.bits ++ y) z c d) (6*a.size+4) := by
  have h := pour_does (k := .X) (k' := .Y) (by decide) (φ := some) a.bits.reverse (m := a.bits.reverse)
    (r := []) (S := st i o (enc L) w (a.bits.reverse ++ []) y z c d) rfl rfl rfl
  simp only [up_Y, up_X, st_Y, List.length_reverse, bits_length, List.reverse_reverse] at h
  exact (takeX_does.seq h).mono (by omega)

lemma takeZ_does : Does takeZ (st i o (enc (a :: L)) w [] y z c d)
    (st i o (enc L) w [] y (a.bits ++ z) c d) (6*a.size+4) := by
  have h := pour_does (k := .X) (k' := .Z) (by decide) (φ := some) a.bits.reverse (m := a.bits.reverse)
    (r := []) (S := st i o (enc L) w (a.bits.reverse ++ []) y z c d) rfl rfl rfl
  simp only [up_Z, up_X, st_Z, List.length_reverse, bits_length, List.reverse_reverse] at h
  exact (takeX_does.seq h).mono (by omega)

/-- Double the top number and add a digit. -/
def shl (b : Bool) : Com := .pop .V fun
  | some none => if b then .push .V none ;; .push .V (some true) else .push .V none
  | some (some e) => .push .V (some e) ;; .push .V (some b)
  | none => .skip

lemma shl_does (b : Bool) : Does (shl b) (st i o (enc (a :: L)) w x y z c d)
    (st i o (enc ((2*a+b.toNat) :: L)) w x y z c d) 3 := by
  by_cases h : a = 0
  · subst h
    rw [show enc (0 :: L) = none :: enc L from rfl]
    cases b with
    | false =>
      refine .mono (T := 2) (.popThen ?_) (by omega)
      tidy
      exact .push (by tidy; rfl)
    | true =>
      refine .popThen ?_
      tidy
      refine .pushThen ?_
      tidy
      refine .push ?_
      tidy
      simp only [enc, bits_two_mul true (.inr rfl)]; rfl
  · rw [enc, enc, bits_two_mul b (.inl h), bits_pos h]
    refine .popThen ?_
    simp only [List.map_cons, List.cons_append]
    tidy
    refine .pushThen ?_
    tidy
    exact .push (by tidy)

/-- Put digits, highest first, behind the top number. -/
def putDigits : Com := .loop .X Option.isSome (.pop .X fun o => shl (o.getD false))

lemma putDigits_does (l : List Bool) : ∀ a, Does putDigits (st i o (enc (a :: L)) w l y z c d)
    (st i o (enc (high l a :: L)) w [] y z c d) (5*l.length+1) := by
  induction l with
  | nil => intro a; exact .stop rfl
  | cons b l ih =>
    intro a
    have h1 : Does (.pop .X fun o => shl (o.getD false)) (st i o (enc (a :: L)) w (b :: l) y z c d)
        (st i o (enc ((2*a+b.toNat) :: L)) w l y z c d) 4 := by
      refine .popThen ?_
      tidy
      exact shl_does b
    refine (Does.again rfl h1 (ih _)).mono ?_
    simp only [List.length_cons]; omega

/-- Make a number from the digits on X, highest first. -/
def putX : Com := .push .V none ;; putDigits
def putY : Com := pour .Y .X some ;; putX
def putZ : Com := pour .Z .X some ;; putX

lemma putX_does : Does putX (st i o (enc L) w x y z c d)
    (st i o (enc (high x 0 :: L)) w [] y z c d) (5*x.length+2) :=
  (Does.pushThen (by tidy; exact putDigits_does (L := L) x 0)).mono (by omega)

lemma putY_does : Does putY (st i o (enc L) w [] a.bits z c d)
    (st i o (enc (a :: L)) w [] [] z c d) (8*a.size+3) := by
  have h := pour_does (k := .Y) (k' := .X) (by decide) (φ := some) a.bits (m := a.bits)
    (r := []) (S := st i o (enc L) w [] a.bits z c d) rfl (by simp) rfl
  simp only [up_Y, up_X, st_X, bits_length, List.append_nil] at h
  have h' := h.seq putX_does
  rw [high_bits, List.length_reverse, bits_length] at h'
  exact h'.mono (by omega)

lemma putZ_does : Does putZ (st i o (enc L) w [] y a.bits c d)
    (st i o (enc (a :: L)) w [] y [] c d) (8*a.size+3) := by
  have h := pour_does (k := .Z) (k' := .X) (by decide) (φ := some) a.bits (m := a.bits)
    (r := []) (S := st i o (enc L) w [] y a.bits c d) rfl (by simp) rfl
  simp only [up_Z, up_X, st_X, bits_length, List.append_nil] at h
  have h' := h.seq putX_does
  rw [high_bits, List.length_reverse, bits_length] at h'
  exact h'.mono (by omega)

/-! ## Rearranging numbers -/

def drop : Com := takeX ;; clear .X

lemma drop_does : Does drop (N i o d (a :: L) M) (N i o d L M) (6*a.size+4) := by
  have h := clear_does (k := .X) (a.bits.reverse ++ []) (S := st i o (enc L) (encW M) (a.bits.reverse ++ []) [] [] [] d) rfl
  simp only [up_X, List.append_nil, List.length_reverse, bits_length] at h
  have h' := takeX_does (i := i) (o := o) (a := a) (L := L) (w := encW M) (x := []) (y := []) (z := []) (c := []) (d := d)
  rw [List.append_nil] at h'
  exact (h'.seq h).mono (by omega)

def swap : Com := takeY ;; takeZ ;; putY ;; putZ

lemma swap_does : Does swap (N i o d (a :: b :: L) M) (N i o d (b :: a :: L) M) (14*(a.size+b.size)+14) := by
  have h1 := takeY_does (i := i) (o := o) (a := a) (L := b :: L) (w := encW M) (y := []) (z := []) (c := []) (d := d)
  have h2 := takeZ_does (i := i) (o := o) (a := b) (L := L) (w := encW M) (y := a.bits) (z := []) (c := []) (d := d)
  rw [List.append_nil] at h1 h2
  exact (h1.seq (h2.seq (putY_does.seq putZ_does))).mono (by omega)

/-- Move digits from X to both Y and Z. -/
def split : Com := .loop .X Option.isSome (.pop .X fun
  | some b => .push .Y b ;; .push .Z b
  | none => .skip)

lemma split_does (l : List Bool) : ∀ y z, Does split (st i o v w l y z c d)
    (st i o v w [] (l.reverse ++ y) (l.reverse ++ z) c d) (4*l.length+1) := by
  induction l with
  | nil => intro y z; exact .stop rfl
  | cons b l ih =>
    intro y z
    have h1 : Does (.pop .X fun
        | some b => .push .Y b ;; .push .Z b
        | none => .skip) (st i o v w (b :: l) y z c d) (st i o v w l (b :: y) (b :: z) c d) 3 := by
      refine .popThen ?_
      tidy
      refine .pushThen ?_
      tidy
      exact .push (by tidy)
    have h2 := ih (b :: y) (b :: z)
    rw [List.reverse_cons, List.append_assoc, List.append_assoc]
    refine (Does.again rfl h1 h2).mono ?_
    simp only [List.length_cons]; omega

def dup : Com := takeX ;; split ;; putY ;; putZ

lemma dup_does : Does dup (N i o d (a :: L) M) (N i o d (a :: a :: L) M) (23*a.size+10) := by
  have h1 := takeX_does (i := i) (o := o) (a := a) (L := L) (w := encW M) (x := []) (y := []) (z := []) (c := []) (d := d)
  have h2 := split_does (i := i) (o := o) (v := enc L) (w := encW M) (c := []) (d := d) a.bits.reverse [] []
  rw [List.append_nil] at h1
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, bits_length] at h2
  exact (h1.seq (h2.seq (putY_does.seq putZ_does))).mono (by omega)

def onlyDigit : Option Bool → Option (Option Bool)
  | some b => some (some b)
  | none => none

/-- Put the top number aside. -/
def aside : Com := pour .V .W onlyDigit ;; .pop .V (fun _ => .skip) ;; .push .W none

lemma aside_does : Does aside (N i o d (a :: L) M) (N i o d L (a :: M)) (3*a.size+4) := by
  have h := pour_does (k := .V) (k' := .W) (by decide) (φ := onlyDigit) (a.bits.map some) (m := a.bits.map some)
    (r := none :: enc L) (S := N i o d (a :: L) M) (by simp [onlyDigit]) rfl rfl
  simp only [N, up_V, up_W, st_W, bits_length, List.length_map, ← List.map_reverse] at h
  exact (h.seq (.seq (.popThen (by tidy; exact .skip)) (.push (by tidy; rfl)))).mono (by omega)

/-- Take back the number that was put aside last. -/
def back : Com := .pop .W (fun _ => .skip) ;; .push .V none ;; pour .W .V onlyDigit

lemma encW_head : (encW M).head?.bind onlyDigit = none := by cases M <;> rfl

lemma back_does : Does back (N i o d L (a :: M)) (N i o d (a :: L) M) (3*a.size+4) := by
  have h := pour_does (k := .W) (k' := .V) (by decide) (φ := onlyDigit) (a.bits.reverse.map some)
    (m := a.bits.reverse.map some) (r := encW M)
    (S := st i o (none :: enc L) (a.bits.reverse.map some ++ encW M) [] [] [] [] d)
    (by simp [onlyDigit, Function.comp_def]) rfl encW_head
  simp only [up_V, up_W, st_V, bits_length, List.length_map, ← List.map_reverse, List.reverse_reverse,
    List.length_reverse] at h
  exact (Does.seq (.popThen (by simp only [N, encW]; tidy; exact .skip)) (.pushThen (by tidy; exact h))).mono (by omega)

/-- Put a fixed number on top. -/
def pushAll : List Bool → Com
  | [] => .skip
  | b :: l => pushAll l ;; .push .V (some b)

lemma pushAll_does (l : List Bool) : Does (pushAll l) (st i o v w x y z c d)
    (st i o (l.map some ++ v) w x y z c d) (l.length+1) := by
  induction l with
  | nil => exact .skip
  | cons b l ih => exact ih.seq (.push (by tidy; rfl))

def const (a : ℕ) : Com := .push .V none ;; pushAll a.bits

lemma const_does : Does (const a) (N i o d L M) (N i o d (a :: L) M) (a.size+2) := by
  have h := pushAll_does (i := i) (o := o) (v := none :: enc L) (w := encW M) (x := []) (y := []) (z := []) (c := [])
    (d := d) a.bits
  rw [bits_length] at h
  exact (Does.pushThen (by simp only [N]; tidy; exact h)).mono (by omega)

/-! ## Tests -/

/-- Continue with p if the top number is zero, otherwise with q. -/
def ifZero (p q : Com) : Com := .pop .V fun
  | some none => .push .V none ;; p
  | some (some b) => .push .V (some b) ;; q
  | none => .skip

lemma ifZero_zero {p q : Com} {S : Stacks Sym} {T : ℕ} (h : Does p (N i o d (0 :: L) M) S T) :
    Does (ifZero p q) (N i o d (0 :: L) M) S (T+2) := by
  refine .popThen ?_
  simp only [N, enc, bits_zero, List.map_nil, List.nil_append]
  tidy
  refine .pushThen ?_
  tidy
  exact h

lemma ifZero_pos {p q : Com} {S : Stacks Sym} {T : ℕ} (ha : a ≠ 0) (h : Does q (N i o d (a :: L) M) S T) :
    Does (ifZero p q) (N i o d (a :: L) M) S (T+2) := by
  refine .popThen ?_
  simp only [N, enc, bits_pos ha, List.map_cons, List.cons_append] at h ⊢
  tidy
  refine .pushThen ?_
  tidy
  exact h

/-- Remove the lowest digit of the top number and continue according to it. -/
def shr (p q : Com) : Com := .pop .V fun
  | some (some false) => p
  | some (some true) => q
  | _ => .skip

lemma shr_does {p q : Com} {S : Stacks Sym} {T : ℕ} (ha : a ≠ 0)
    (h : Does (if a%2 = 1 then q else p) (N i o d (a/2 :: L) M) S T) :
    Does (shr p q) (N i o d (a :: L) M) S (T+1) := by
  refine .popThen ?_
  simp only [N, enc, bits_pos ha, List.map_cons, List.cons_append] at h ⊢
  tidy
  rcases Nat.mod_two_eq_zero_or_one a with h' | h' <;> simpa [h'] using h

/-- Repeat while the top number is not zero. -/
def whilePos (p : Com) : Com := .loop .V (fun o => o.join.isSome) p

lemma enc_pos : (enc (a :: L)).head?.join.isSome = decide (a ≠ 0) := by
  by_cases h : a = 0
  · subst h; rfl
  · simp only [enc, bits_pos h]; simp [h]

lemma whilePos_does {p : Com} {n T : ℕ} (top : ℕ → ℕ) (F : ℕ → List ℕ)
    (h : ∀ j < n, top j ≠ 0 ∧ Does p (N i o d (top j :: F j) M) (N i o d (top (j+1) :: F (j+1)) M) T)
    (h' : top n = 0) :
    Does (whilePos p) (N i o d (top 0 :: F 0) M) (N i o d (0 :: F n) M) (n*(T+1)+1) := by
  suffices H : Does (whilePos p) (N i o d (top 0 :: F 0) M) (N i o d (top n :: F n) M) (n*(T+1)+1) by
    rwa [h'] at H
  refine Does.rounds (fun j => N i o d (top j :: F j) M) (fun j hj => ⟨?_, (h j hj).2⟩) ?_
  · change (enc _).head?.join.isSome = true
    rw [enc_pos]; simpa using (h j hj).1
  · change (enc _).head?.join.isSome = false
    rw [enc_pos]; simpa using h'

end
end CliqueMachine
