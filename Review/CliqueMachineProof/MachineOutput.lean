module

public import Review.CliqueMachineProof.MachineCompile
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Nat.Bitwise

@[expose] public section
/-!
# Reading the input and writing the matrix
-/
namespace CliqueMachine
open FiniteMath.Verification.CliqueConstruction Polynomial Computability

variable {i : List (Bool ⊕ Bool)} {o d : List Bool} {L M : List ℕ} {a n y : ℕ}

/-! ## Encodings of numbers -/

lemma encode_pos (p : PosNum) : encodePosNum p = (p:ℕ).bits := by
  induction p with
  | one => simp [encodePosNum]
  | bit0 p ih =>
    have : (p:ℕ) ≠ 0 := (PosNum.cast_pos (α := ℕ) p).ne'
    rw [encodePosNum, ih, PosNum.cast_bit0, ← two_mul, Nat.bit0_bits _ this]
  | bit1 p ih => rw [encodePosNum, ih, PosNum.cast_bit1, ← two_mul, Nat.bit1_bits]

lemma encode_nat (n : ℕ) : encodeNat n = n.bits := by
  have h : ((n:Num):ℕ) = n := Num.to_of_nat n
  unfold encodeNat
  cases hn : (n:Num) with
  | zero => rw [hn] at h; rw [← h]; simp [encodeNum]
  | pos p => rw [hn] at h; rw [encodeNum, encode_pos]; congr 1

lemma encode_unary (n : ℕ) : unaryEncodeNat n = List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [unaryEncodeNat, ih, List.replicate_succ]

/-! ## Input -/

def isLeft : Option (Bool ⊕ Bool) → Bool
  | some (.inl _) => true
  | _ => false

def leftDigit : Bool ⊕ Bool → Option Bool
  | .inl b => some b
  | .inr _ => none

def rightDigit : Bool ⊕ Bool → Option Bool
  | .inl _ => none
  | .inr b => some b

/-- Count the symbols that belong to n. -/
def readUnary : Com := const 0 ;; .loop .I isLeft (.pop .I (fun _ => .skip) ;; inc)

lemma readUnary_does (r : List Bool) : Does readUnary
    (N ((List.replicate n true).map .inl ++ r.map .inr) o d [] M) (N (r.map .inr) o d [n] M)
    (n*(17*n+43)+3) := by
  have loop := Does.rounds (k := .I) (p := isLeft) (n := n) (T := 17*n+42) (c := .pop .I (fun _ => .skip) ;; inc)
    (fun j => N ((List.replicate (n-j) true).map .inl ++ r.map .inr) o d [j] M) (fun j hj => ⟨?_, ?_⟩) ?_
  · simp only [Nat.sub_zero, Nat.sub_self, List.replicate_zero, List.map_nil, List.nil_append] at loop
    exact (const_does.seq loop).mono (by rw [Nat.size_zero, Nat.add_assoc (17*n)]; omega)
  · obtain ⟨k, hk⟩ : ∃ k, n-j = k+1 := ⟨n-j-1, by omega⟩
    simp only [hk, List.replicate_succ]; rfl
  · obtain ⟨k, hk⟩ : ∃ k, n-j = k+1 := ⟨n-j-1, by omega⟩
    have hk' : n-(j+1) = k := by omega
    simp only [hk, hk', List.replicate_succ, List.map_cons, List.cons_append]
    have h : Does (.pop .I fun _ => .skip) (N (.inl true :: ((List.replicate k true).map .inl ++ r.map .inr)) o d [j] M)
        (N ((List.replicate k true).map .inl ++ r.map .inr) o d [j] M) 2 := by
      refine .popThen ?_
      simp only [N]
      tidy
      exact .skip
    have := size_self j
    exact (h.seq inc_does).mono (by omega)
  · simp only [Nat.sub_self]
    cases r <;> rfl

/-- Read a number from the input. -/
def readDigits (φ : Bool ⊕ Bool → Option Bool) : Com := pour .I .X φ ;; putX

lemma readDigits_does {φ : Bool ⊕ Bool → Option Bool} {l r : List (Bool ⊕ Bool)} (h : l.map φ = a.bits.map some)
    (hr : r.head?.bind φ = none) : Does (readDigits φ) (N (l ++ r) o d L M) (N r o d (a :: L) M) (8*a.size+3) := by
  have h1 := pour_does (k := .I) (k' := .X) (by decide) (φ := φ) a.bits (m := l) (r := r)
    (S := N (l ++ r) o d L M) h rfl hr
  simp only [N, up_I, up_X, st_X, bits_length, List.append_nil] at h1
  have h2 := h1.seq putX_does
  rw [high_bits, List.length_reverse, bits_length] at h2
  exact h2.mono (by omega)

/-- The input phase for n in unary. -/
def inputUnary : Com := readUnary ;; readDigits rightDigit ;; swap
/-- The input phase for n in binary. -/
def inputBinary : Com := readDigits leftDigit ;; readDigits rightDigit ;; swap

lemma right_digits (y : ℕ) : (y.bits.map .inr).map rightDigit = y.bits.map some := by simp [rightDigit]
lemma left_digits (y : ℕ) : (y.bits.map .inl).map leftDigit = y.bits.map some := by simp [leftDigit]

lemma inputUnary_does : Does inputUnary (N ((encodingProd unaryEncodingNat encodingNatBool).encode (n, y)) [] [] [] [])
    (N [] [] [] [n, y] []) (n*(17*n+43)+14*n+22*y.size+20) := by
  have e : (encodingProd unaryEncodingNat encodingNatBool).encode (n, y) =
      (List.replicate n true).map .inl ++ y.bits.map .inr := by
    change (unaryEncodeNat n).map Sum.inl ++ (encodeNat y).map Sum.inr = _
    rw [encode_nat, encode_unary]
  have h := readDigits_does (o := []) (d := []) (L := [n]) (M := []) (r := []) (right_digits y) rfl
  rw [List.append_nil] at h
  have := size_self n
  rw [e]
  exact ((readUnary_does y.bits).seq (h.seq swap_does)).mono (by omega)

lemma inputBinary_does : Does inputBinary (N ((encodingProd encodingNatBool encodingNatBool).encode (n, y)) [] [] [] [])
    (N [] [] [] [n, y] []) (22*n+22*y.size+20) := by
  have e : (encodingProd encodingNatBool encodingNatBool).encode (n, y) = n.bits.map .inl ++ y.bits.map .inr := by
    change (encodeNat n).map Sum.inl ++ (encodeNat y).map Sum.inr = _
    rw [encode_nat, encode_nat]
  have h := readDigits_does (o := []) (d := []) (L := [n]) (M := []) (r := []) (right_digits y) rfl
  rw [List.append_nil] at h
  have h1 := readDigits_does (o := []) (d := []) (L := []) (M := []) (r := y.bits.map .inr) (left_digits n) (by
    cases y.bits <;> rfl)
  have := size_self n
  rw [e]
  exact (h1.seq (h.seq swap_does)).mono (by omega)

/-! ## Output -/

/-- Move the lowest digit of the top number to the last stack. -/
def emit : Com := ifZero (.push .D false) (shr (.push .D false) (.push .D true))

lemma push_D (b : Bool) : Does (.push .D b) (N i o d L M) (N i o (b :: d) L M) 1 :=
  .push (by simp only [N, up_D, st_D])

lemma emit_does : Does emit (N i o d (a :: L) M) (N i o (a.testBit 0 :: d) (a/2 :: L) M) 4 := by
  by_cases h : a = 0
  · subst h; exact (ifZero_zero (push_D false)).mono (by omega)
  · refine ifZero_pos h (shr_does h (T := 1) ?_)
    rw [Nat.testBit_zero]
    split_ifs with h'
    · simpa [h'] using push_D true
    · simpa [h'] using push_D false

/-- With q and m on the stack: the lowest q digits of m. -/
def writeDigits : Com := whilePos (dec ;; aside ;; emit ;; back) ;; drop ;; drop ;; pour .D .O some

lemma writeDigits_does (q m : ℕ) : Does writeDigits (N [] [] [] (q :: m :: L) M)
    (N [] ((List.range q).map m.testBit) [] L M) (q*(30*q.size+60)+6*m.size+3*q+20) := by
  have loop := Does.rounds (k := .V) (p := fun o => o.join.isSome) (n := q) (T := 30*q.size+59)
    (c := dec ;; aside ;; emit ;; back)
    (fun j => N [] [] ((List.range j).map m.testBit).reverse ((q-j) :: m/2^j :: L) M) (fun j hj => ⟨?_, ?_⟩) ?_
  · simp only [Nat.sub_zero, Nat.sub_self, List.range_zero, List.map_nil, List.reverse_nil, pow_zero, Nat.div_one] at loop
    have h := pour_does (k := .D) (k' := .O) (by decide) (φ := some) ((List.range q).map m.testBit).reverse
      (m := ((List.range q).map m.testBit).reverse) (r := [])
      (S := N [] [] ((List.range q).map m.testBit).reverse L M) rfl (by simp [N]) rfl
    simp only [N, up_D, up_O, st_O, List.append_nil, List.reverse_reverse, List.length_reverse, List.length_map,
      List.length_range] at h
    have := size_mono (Nat.div_le_self m (2^q))
    refine (loop.seq (drop_does.seq (drop_does.seq h))).mono ?_
    rw [Nat.size_zero, Nat.add_assoc (30*q.size)]
    omega
  · change (enc _).head?.join.isSome = true
    rw [enc_pos]; simp; omega
  · have h1 := size_mono (show q-j ≤ q by omega)
    have h2 := size_mono (show q-j-1 ≤ q by omega)
    have e : m.testBit j = (m/2^j).testBit 0 := by rw [Nat.testBit_div_two_pow, Nat.zero_add]
    rw [List.range_succ, List.map_append, List.reverse_append, List.map_singleton, List.reverse_singleton,
      List.singleton_append, e, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.sub_sub]
    exact (dec_does.seq (aside_does.seq (emit_does.seq back_does))).mono (by omega)
  · change (enc _).head?.join.isSome = false
    rw [enc_pos]; simp

/-! ## The value of a program is not larger than its time -/

lemma size_add (a b : ℕ) : (a+b).size ≤ a.size + b.size + 1 := by
  rw [Nat.size_le, pow_succ, pow_add]
  have h1 := Nat.lt_size_self a
  have h2 := Nat.lt_size_self b
  have h3 := Nat.le_mul_of_pos_right (2^a.size) (Nat.two_pow_pos b.size)
  have h4 := Nat.le_mul_of_pos_left (2^b.size) (Nat.two_pow_pos a.size)
  omega

lemma value_size (p : Program) (e : List ℕ) : (p.run e).1.size ≤ (p.run e).2 := by
  cases p with
  | number c => simp only [Program.run, digits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  | var j => simp only [Program.run, digits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  | add x y =>
    have := size_add (x.run e).1 (y.run e).1
    simp only [Program.run, digits_two]; omega
  | sub x y =>
    have := size_mono (Nat.sub_le (x.run e).1 (y.run e).1)
    simp only [Program.run, digits_two]; omega
  | mul x y =>
    have := size_mul (x.run e).1 (y.run e).1
    have := digits_square (x.run e).1 (y.run e).1
    simp only [Program.run]; rw [digits_two] at *; omega
  | div x y =>
    have := size_mono (Nat.div_le_self (x.run e).1 (y.run e).1)
    have := digits_square (x.run e).1 (y.run e).1
    simp only [Program.run]; rw [digits_two] at *; omega
  | min x y =>
    have := size_mono (min_le_left (x.run e).1 (y.run e).1)
    simp only [Program.run, digits_two]; omega
  | less x y =>
    have : (if (x.run e).1 < (y.run e).1 then 1 else 0).size ≤ 1 := by split_ifs <;> decide
    simp only [Program.run, digits_two]; omega
  | shift x y =>
    simp only [Program.run, digits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  | digit x y =>
    have : (if (x.run e).1.testBit (y.run e).1 then 1 else 0).size ≤ 1 := by split_ifs <;> decide
    simp only [Program.run, digits_two]; omega
  | length x =>
    have := size_self (x.run e).1.size
    simp only [Program.run, digits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  | choose c x y => simp only [Program.run, digits_two]; omega
  | bind x b => simp only [Program.run, digits_two]; omega
  | iterate k m a b =>
    rw [run_iterate]
    generalize hf : (min (a.run e).1 (m.run e).1, (k.run e).2 + (m.run e).2 + (a.run e).2 +
      digits [(k.run e).1, (m.run e).1, (a.run e).1]) = f
    have h0 : f.1.size ≤ f.2 := by
      have := size_mono (min_le_left (a.run e).1 (m.run e).1)
      rw [← hf]
      simp only [digits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
    generalize (k.run e).1 = K at hf ⊢
    cases K with
    | zero => exact h0
    | succ j =>
      rw [turns_succ]
      simp only [digits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have := size_mono (min_le_left (b.run ((turns (j+1) (m.run e).1 b e f j).1 :: j :: e)).1 (m.run e).1)
      omega

/-- The main phase: from n and y to the lowest n² digits of the value. -/
def main (p : Program) : Com := comp p [0, 1] ;; pick 1 ;; dup ;; times ;; writeDigits ;; drop ;; drop

lemma main_does (p : Program) : ∃ Q : ℕ[X], ∀ n y : ℕ, Does (main p) (N [] [] [] [n, y] [])
    (N [] ((List.range (n*n)).map (p.run [n, y]).1.testBit) [] [] []) (Q.eval ((p.run [n, y]).2 + n + y.size)) := by
  obtain ⟨B, hB⟩ := compile p
  refine ⟨B.comp (X + C 2) + C 3000*(X + C 1)^3, fun n y => ?_⟩
  set r := p.run [n, y] with hr
  set u := r.2 + n + y.size with hu
  have h1 := hB [] [] [0, 1] [n, y] [n, y] [] ⟨rfl, by simp⟩
  have h2 : Does (pick 1) (N [] [] [] [r.1, n, y] []) (N [] [] [] [n, r.1, n, y] []) _ :=
    pick_does 1 (by simp)
  have h3 := times_does (i := []) (o := []) (d := []) (y := n) (x := n) (L := [r.1, n, y]) (M := [])
  have h4 := writeDigits_does (L := [n, y]) (M := []) (n*n) r.1
  refine (h1.seq (h2.seq (dup_does.seq (h3.seq (h4.seq (drop_does.seq drop_does)))))).mono ?_
  have s1 : r.1.size ≤ r.2 := value_size p [n, y]
  have s2 := size_self n
  have s3 := size_mul n n
  rw [← hr]
  simp only [wt_cons, wt_nil, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_comp]
  have g1 := eval_mono B (show r.2 + (n.size + 1 + (y.size + 1 + 0)) ≤ u + 2 by omega)
  have g2 : 300*(n.size+n.size+1)^2 ≤ 1200*(u+1)^3 := by
    calc _ ≤ 300*(2*(u+1))^2 := by gcongr; omega
      _ = 1200*(u+1)^2 := by ring
      _ ≤ _ := by gcongr; omega
  have g3 : n*n*(30*(n*n).size+60) ≤ 60*(u+1)^3 := by
    calc _ ≤ (u+1)*(u+1)*(60*(u+1)) := by gcongr <;> omega
      _ = _ := by ring
  have g4 : 3*(n*n) ≤ 3*(u+1)^3 := by
    calc 3*(n*n) = 3*(n*n*1) := by ring
      _ ≤ 3*((u+1)*(u+1)*(u+1)) := by gcongr <;> omega
      _ = _ := by ring
  have g5 : u+1 ≤ (u+1)^3 := Nat.le_self_pow (by decide) _
  generalize (u+1)^3 = q at *
  omega

end CliqueMachine
