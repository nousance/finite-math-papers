module

public import Review.CliqueMachineProof.MachineStacks
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Zify

@[expose] public section
/-!
# Addition and subtraction

Both run through the digits from the lowest one with a carry. The sign ε is one for the sum and
minus one for the difference.
-/
namespace CliqueMachine

variable {i : List (Bool ⊕ Bool)} {o d x : List Bool} {v w : List (Option Bool)} {L M : List ℕ} {a b : ℕ}

def digitStep (f : Bool → Bool → Bool → Bool × Bool) : Com :=
  .pop .Y fun a => .pop .Z fun b => .pop .C fun c =>
    .push .X (f (a.getD false) (b.getD false) (c.getD false)).1 ;;
    .push .C (f (a.getD false) (b.getD false) (c.getD false)).2

def top (l : List Bool) : Bool := l.head?.getD false

lemma low_top (l : List Bool) : low l = (top l).toNat + 2*low l.tail := by cases l <;> simp [low, top]

/-- One digit of z + ε (y + c). -/
def Digit (ε : ℤ) (f : Bool → Bool → Bool → Bool × Bool) : Prop :=
  ∀ a b c, ((f a b c).1.toNat : ℤ) + 2*(ε*(f a b c).2.toNat) = b.toNat + ε*(a.toNat + c.toNat)

variable {f : Bool → Bool → Bool → Bool × Bool} {ε : ℤ}

lemma digitStep_does (y z : List Bool) (c : Bool) : Does (digitStep f) (st i o v w x y z [c] d)
    (st i o v w ((f (top y) (top z) c).1 :: x) y.tail z.tail [(f (top y) (top z) c).2] d) 5 := by
  refine .popThen ?_
  tidy
  refine .popThen ?_
  tidy
  refine .popThen ?_
  tidy
  refine .pushThen ?_
  tidy
  exact .push (by tidy; rfl)

lemma loopY (hf : Digit ε f) (y : List Bool) : ∀ (z x : List Bool) (c : Bool), ∃ (out z' : List Bool) (c' : Bool),
    out.length = y.length ∧ z'.length ≤ z.length ∧
    (low out:ℤ) + 2^out.length*(low z' + ε*c'.toNat) = low z + ε*(low y + c.toNat) ∧
    Does (.loop .Y Option.isSome (digitStep f)) (st i o v w x y z [c] d)
      (st i o v w (out.reverse ++ x) [] z' [c'] d) (6*y.length+1) := by
  induction y with
  | nil => intro z x c; exact ⟨[], z, c, rfl, le_rfl, by simp [low], .stop rfl⟩
  | cons b y ih =>
    intro z x c
    obtain ⟨out, z', c', h1, h2, h3, h4⟩ := ih z.tail ((f b (top z) c).1 :: x) (f b (top z) c).2
    refine ⟨(f b (top z) c).1 :: out, z', c', by simp [h1], h2.trans (by simp), ?_, ?_⟩
    · have := hf b (top z) c
      rw [low_top z]
      simp only [low, List.length_cons, pow_succ]
      push_cast
      linear_combination this + 2*h3
    · have h := digitStep_does (f := f) (i := i) (o := o) (v := v) (w := w) (d := d) (x := x) (b :: y) z c
      have h := (Does.again (p := Option.isSome) rfl h h4).mono (U := 6*(b :: y).length+1)
        (by simp only [List.length_cons]; omega)
      simpa using h

lemma loopZ (hf : Digit ε f) (z : List Bool) : ∀ (x : List Bool) (c : Bool), ∃ (out : List Bool) (c' : Bool),
    out.length = z.length ∧ (low out:ℤ) + 2^out.length*(ε*c'.toNat) = low z + ε*c.toNat ∧
    Does (.loop .Z Option.isSome (digitStep f)) (st i o v w x [] z [c] d)
      (st i o v w (out.reverse ++ x) [] [] [c'] d) (6*z.length+1) := by
  induction z with
  | nil => intro x c; exact ⟨[], c, rfl, by simp [low], .stop rfl⟩
  | cons b z ih =>
    intro x c
    obtain ⟨out, c', h1, h3, h4⟩ := ih ((f false b c).1 :: x) (f false b c).2
    refine ⟨(f false b c).1 :: out, c', by simp [h1], ?_, ?_⟩
    · have := hf false b c
      simp only [low, List.length_cons, pow_succ]
      push_cast
      simp only [Bool.toNat_false, Nat.cast_zero, zero_add] at this
      linear_combination this + 2*h3
    · have h := digitStep_does (f := f) (i := i) (o := o) (v := v) (w := w) (d := d) (x := x) [] (b :: z) c
      have h := (Does.again (p := Option.isSome) rfl h h4).mono (U := 6*(b :: z).length+1)
        (by simp only [List.length_cons]; omega)
      simpa using h

def ripple (f : Bool → Bool → Bool → Bool × Bool) : Com :=
  .push .C false ;; .loop .Y Option.isSome (digitStep f) ;; .loop .Z Option.isSome (digitStep f)

lemma ripple_does (hf : Digit ε f) (y z : List Bool) : ∃ (out : List Bool) (c : Bool),
    out.length ≤ y.length + z.length ∧ (low out:ℤ) + 2^out.length*(ε*c.toNat) = low z + ε*low y ∧
    Does (ripple f) (st i o v w [] y z [] d) (st i o v w out.reverse [] [] [c] d)
      (6*(y.length+z.length)+3) := by
  obtain ⟨o1, z', c1, h1, h2, h3, h4⟩ := loopY (i := i) (o := o) (v := v) (w := w) (d := d) hf y z [] false
  obtain ⟨o2, c2, g1, g3, g4⟩ := loopZ (i := i) (o := o) (v := v) (w := w) (d := d) hf z' (o1.reverse ++ []) c1
  refine ⟨o1 ++ o2, c2, by simp; omega, ?_, ?_⟩
  · have e : ∀ l k : List Bool, low (l ++ k) = low l + 2^l.length*low k := by
      intro l k
      induction l with
      | nil => simp [low]
      | cons b l ih => simp only [List.cons_append, low, ih, List.length_cons, pow_succ]; ring
    rw [e, List.length_append, pow_add]
    push_cast
    simp only [Bool.toNat_false, Nat.cast_zero, add_zero] at h3
    linear_combination h3 + 2^o1.length*g3
  · have := Does.pushThen (k := .C) (a := false) (S := st i o v w [] y z [] d) (by tidy; exact h4.seq g4)
    simp only [List.append_nil, ← List.reverse_append] at this
    exact this.mono (by omega)

def addDigit (a b c : Bool) : Bool × Bool := (a ^^ b ^^ c, (a && b) || (c && (a || b)))
def subDigit (a b c : Bool) : Bool × Bool := (a ^^ b ^^ c, (!b && (a || c)) || (a && c))

lemma addDigit_spec : Digit 1 addDigit := by unfold Digit; decide
lemma subDigit_spec : Digit (-1) subDigit := by unfold Digit; decide

/-- The sum of the two top numbers. -/
def add : Com := takeY ;; takeZ ;; ripple addDigit ;;
  .pop .C (fun o => if o = some true then .push .X true else .skip) ;; putX

/-- The second number minus the top number, or zero if this is negative. -/
def sub : Com := takeY ;; takeZ ;; ripple subDigit ;;
  .pop .C (fun o => if o = some true then clear .X ;; .push .V none else putX)

lemma add_does : Does add (N i o d (a :: b :: L) M) (N i o d ((a+b) :: L) M) (17*(a.size+b.size)+20) := by
  have h1 := takeY_does (i := i) (o := o) (a := a) (L := b :: L) (w := encW M) (y := []) (z := []) (c := []) (d := d)
  have h2 := takeZ_does (i := i) (o := o) (a := b) (L := L) (w := encW M) (y := a.bits) (z := []) (c := []) (d := d)
  rw [List.append_nil] at h1 h2
  obtain ⟨out, c, e1, e2, h3⟩ := ripple_does (i := i) (o := o) (v := enc L) (w := encW M) (d := d) addDigit_spec a.bits b.bits
  rw [bits_length, bits_length] at e1 h3
  rw [low_bits, low_bits] at e2
  have h4 : Does (.pop .C fun o => if o = some true then .push .X true else .skip)
      (st i o (enc L) (encW M) out.reverse [] [] [c] d)
      (st i o (enc L) (encW M) (if c then true :: out.reverse else out.reverse) [] [] [] d) 2 := by
    refine .popThen ?_
    tidy
    cases c with
    | true => exact .push (by tidy; rfl)
    | false => exact .skip
  have h5 := putX_does (i := i) (o := o) (L := L) (w := encW M) (y := []) (z := []) (c := []) (d := d)
    (x := if c then true :: out.reverse else out.reverse)
  have e3 : high (if c then true :: out.reverse else out.reverse) 0 = a+b := by
    cases c with
    | true =>
      simp only [ite_true, high_cons, high_reverse]
      simp only [Bool.toNat_true] at e2 ⊢
      push_cast at e2
      zify; linarith
    | false =>
      simp only [Bool.false_eq_true, ite_false, high_reverse]
      simp only [Bool.toNat_false] at e2
      push_cast at e2
      zify; linarith
  have e4 : (if c then true :: out.reverse else out.reverse).length ≤ a.size+b.size+1 := by
    split_ifs <;> simp <;> omega
  rw [e3] at h5
  exact (h1.seq (h2.seq (h3.seq (h4.seq h5)))).mono (by omega)

lemma sub_does : Does sub (N i o d (a :: b :: L) M) (N i o d ((b-a) :: L) M) (17*(a.size+b.size)+20) := by
  have h1 := takeY_does (i := i) (o := o) (a := a) (L := b :: L) (w := encW M) (y := []) (z := []) (c := []) (d := d)
  have h2 := takeZ_does (i := i) (o := o) (a := b) (L := L) (w := encW M) (y := a.bits) (z := []) (c := []) (d := d)
  rw [List.append_nil] at h1 h2
  obtain ⟨out, c, e1, e2, h3⟩ := ripple_does (i := i) (o := o) (v := enc L) (w := encW M) (d := d) subDigit_spec a.bits b.bits
  rw [bits_length, bits_length] at e1 h3
  rw [low_bits, low_bits] at e2
  have lt := low_lt out
  have h4 : Does (.pop .C fun o => if o = some true then clear .X ;; .push .V none else putX)
      (st i o (enc L) (encW M) out.reverse [] [] [c] d) (N i o d ((b-a) :: L) M) (5*out.length+4) := by
    refine .popThen ?_
    tidy
    cases c with
    | true =>
      have : b-a = 0 := by
        simp only [Bool.toNat_true] at e2
        push_cast at e2
        zify at lt
        have : (b:ℤ) < a := by linarith
        omega
      rw [this]
      have h := clear_does (k := .X) out.reverse (S := st i o (enc L) (encW M) out.reverse [] [] [] d) rfl
      simp only [up_X, List.length_reverse] at h
      exact (h.seq (.push (by tidy; rfl))).mono (by omega)
    | false =>
      have h := putX_does (i := i) (o := o) (L := L) (w := encW M) (y := []) (z := []) (c := []) (d := d) (x := out.reverse)
      have : high out.reverse 0 = b-a := by
        simp only [Bool.toNat_false] at e2
        push_cast at e2
        rw [high_reverse]
        have : (low out:ℤ) = b-a := by linarith
        omega
      rw [this, List.length_reverse] at h
      exact h.mono (by omega)
  exact (h1.seq (h2.seq (h3.seq h4))).mono (by omega)

end CliqueMachine
