module

public import Review.CliqueMachineProof.MachineOps

@[expose] public section
/-!
# Division

Long division: the digits of x are taken from the highest one, and the remainder stays below y.
-/
namespace CliqueMachine

variable {i : List (Bool ⊕ Bool)} {o : List Bool} {L M : List ℕ} {a b x y : ℕ}

/-- Put the digits of the top number on the last stack, highest first. -/
def takeD : Com := pour .V .D id ;; .pop .V fun _ => .skip

lemma takeD_does : Does takeD (N i o [] (a :: L) M) (N i o a.bits.reverse L M) (3*a.size+3) := by
  have h := pour_does (k := .V) (k' := .D) (by decide) (φ := id) a.bits (m := a.bits.map some)
    (r := none :: enc L) (S := N i o [] (a :: L) M) (by simp) rfl rfl
  simp only [N, up_V, up_D, st_D, bits_length, List.append_nil] at h
  unfold takeD
  refine .seq h (T' := 1+1) (.popThen ?_)
  tidy
  exact .skip

/-- Copy the second number to the top. -/
def over : Com := aside ;; dup ;; back ;; swap

lemma over_does {d : List Bool} : Does over (N i o d (a :: b :: L) M) (N i o d (b :: a :: b :: L) M)
    (40*(a.size+b.size)+40) :=
  (aside_does.seq (dup_does.seq (back_does.seq swap_does))).mono (by omega)

/-- With remainder, divisor and quotient on the stack, take one more digit into account. -/
def divideStep (b : Bool) : Com := shl b ;; over ;; over ;; sub ;; ifZero
  (drop ;; over ;; sub ;; aside ;; aside ;; shl true ;; back ;; back)
  (drop ;; aside ;; aside ;; shl false ;; back ;; back)

lemma divideStep_does {d : List Bool} (hy : 0 < y) (m : ℕ) (b : Bool) :
    Does (divideStep b) (N i o d (m%y :: y :: m/y :: L) M)
      (N i o d ((2*m+b.toNat)%y :: y :: (2*m+b.toNat)/y :: L) M) (400*(y.size+1)) := by
  set r := 2*(m%y)+b.toNat with hr
  have hm := Nat.mod_lt m hy
  have hd := Nat.div_add_mod m y
  have e : 2*m+b.toNat = r + y*(2*(m/y)) := by
    calc 2*m+b.toNat = 2*(y*(m/y)+m%y)+b.toNat := by rw [hd]
      _ = _ := by rw [hr]; ring
  have h1 : r.size ≤ y.size+1 := (size_double _ b).trans (by have := size_mono hm.le; omega)
  have h2 := size_mono (Nat.sub_le y r)
  have h3 := size_mono (Nat.sub_le r y)
  have start := shl_N (i := i) (o := o) (d := d) (L := y :: m/y :: L) (M := M) (a := m%y) b
  have test := sub_does (i := i) (o := o) (d := d) (a := r) (b := y) (L := r :: y :: m/y :: L) (M := M)
  have hr2 : r < 2*y := by have := b.toNat_le; omega
  rw [e, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hy]
  by_cases h : y ≤ r
  · have e0 : y-r = 0 := by omega
    have e1 : r%y = r-y := by rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    have e2 : r/y+2*(m/y) = 2*(m/y)+true.toNat := by
      rw [Nat.div_eq_sub_div hy h, Nat.div_eq_of_lt (by omega)]; simp; omega
    rw [e1, e2]
    rw [e0] at test
    have rest := ifZero_zero (q := drop ;; aside ;; aside ;; shl false ;; back ;; back)
      (drop_does (i := i) (o := o) (d := d) (a := 0) (L := r :: y :: m/y :: L) (M := M) |>.seq
        (over_does.seq (sub_does.seq (aside_does.seq (aside_does.seq ((shl_N true).seq (back_does.seq back_does)))))))
    exact (start.seq (over_does.seq (over_does.seq (test.seq rest)))).mono (by
      rw [← hr, Nat.size_zero]; omega)
  · have e0 : y-r ≠ 0 := by omega
    have e1 : r%y = r := Nat.mod_eq_of_lt (by omega)
    have e2 : r/y+2*(m/y) = 2*(m/y)+false.toNat := by
      rw [Nat.div_eq_of_lt (by omega)]; simp
    rw [e1, e2]
    have rest := ifZero_pos (p := drop ;; over ;; sub ;; aside ;; aside ;; shl true ;; back ;; back) e0
      (drop_does (i := i) (o := o) (d := d) (a := y-r) (L := r :: y :: m/y :: L) (M := M) |>.seq
        (aside_does.seq (aside_does.seq ((shl_N false).seq (back_does.seq back_does)))))
    exact (start.seq (over_does.seq (over_does.seq (test.seq rest)))).mono (by rw [← hr]; omega)

def divideDigits : Com := .loop .D Option.isSome (.pop .D fun o => divideStep (o.getD false))

lemma divideDigits_does (hy : 0 < y) (l : List Bool) : ∀ m, Does divideDigits
    (N i o l (m%y :: y :: m/y :: L) M) (N i o [] (high l m%y :: y :: high l m/y :: L) M)
    (l.length*(400*(y.size+1)+2)+1) := by
  induction l with
  | nil => intro m; exact Does.mono (.stop rfl) (by simp)
  | cons b l ih =>
    intro m
    have h1 : Does (.pop .D fun o => divideStep (o.getD false)) (N i o (b :: l) (m%y :: y :: m/y :: L) M)
        (N i o l ((2*m+b.toNat)%y :: y :: (2*m+b.toNat)/y :: L) M) (400*(y.size+1)+1) := by
      refine .popThen ?_
      simp only [N]
      tidy
      exact divideStep_does hy m b
    refine (Does.again rfl h1 (ih _)).mono ?_
    rw [List.length_cons, Nat.add_one_mul l.length]; omega

/-- For y on top and x below: the quotient of x by y. -/
def quotient : Com := ifZero nip (aside ;; takeD ;; const 0 ;; back ;; const 0 ;; divideDigits ;;
  drop ;; drop)

lemma quotient_does : Does quotient (N i o [] (y :: x :: L) M) (N i o [] (x/y :: L) M)
    (500*(x.size+y.size+1)^2) := by
  set u := x.size+y.size with hu
  have h2 := le_square u
  by_cases hy : y = 0
  · subst hy
    rw [Nat.div_zero]
    refine (ifZero_zero nip_does).mono ?_
    rw [Nat.size_zero]
    generalize (u+1)^2 = q at *
    omega
  · have loop := divideDigits_does (i := i) (o := o) (L := L) (M := M) (Nat.pos_of_ne_zero hy) x.bits.reverse 0
    rw [Nat.zero_mod, Nat.zero_div, high_bits, List.length_reverse, bits_length] at loop
    refine (ifZero_pos hy (aside_does.seq (takeD_does.seq (const_does.seq (back_does.seq (const_does.seq (loop.seq
      (drop_does.seq drop_does)))))))).mono ?_
    have h1 : x.size*(400*(y.size+1)+2) ≤ 402*(u+1)^2 := by
      calc _ ≤ (u+1)*(402*(u+1)) := Nat.mul_le_mul (by omega) (by omega)
        _ = _ := by ring
    have h3 := size_mono (Nat.mod_lt x (Nat.pos_of_ne_zero hy)).le
    simp only [Nat.size_zero]
    generalize (u+1)^2 = q at *
    omega

end CliqueMachine
