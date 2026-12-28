module

public import Review.CliqueMachineProof.MachineDivide
public import Review.CliqueMoreProof.CliqueLanguage
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
/-!
# The language on a machine

`comp p r` is a command that puts the value of the program p on top of the stack of numbers. The
list r says where the variables lie. The number of steps is bounded by a polynomial in the
running time of the program and the length of the stack.
-/
namespace CliqueMachine
open FiniteMath.Verification.CliqueConstruction Polynomial

def comp : Program → List ℕ → Com
  | .number c, _ => const c
  | .var i, r => match r[i]? with
    | some j => pick j
    | none => const 0
  | .add x y, r => comp x r ;; comp y (r.map (·+1)) ;; add
  | .sub x y, r => comp x r ;; comp y (r.map (·+1)) ;; sub
  | .mul x y, r => comp x r ;; comp y (r.map (·+1)) ;; times
  | .div x y, r => comp x r ;; comp y (r.map (·+1)) ;; quotient
  | .min x y, r => comp x r ;; comp y (r.map (·+1)) ;; minimum
  | .less x y, r => comp x r ;; comp y (r.map (·+1)) ;; lessThan
  | .shift x y, r => comp x r ;; comp y (r.map (·+1)) ;; shiftLeft
  | .digit x y, r => comp x r ;; comp y (r.map (·+1)) ;; digitAt
  | .length x, r => comp x r ;; count
  | .choose c x y, r => comp c r ;; ifZero (drop ;; comp y r) (drop ;; comp x r)
  | .bind x b, r => comp x r ;; comp b (0 :: r.map (·+1)) ;; nip
  | .iterate k m a b, r => comp k r ;; comp m (r.map (·+1)) ;; comp a (r.map (·+2)) ;;
      over ;; minimum ;; pick 2 ;;
      whilePos (pick 3 ;; over ;; sub ;; comp b (2 :: 0 :: r.map (·+5)) ;;
        nip ;; swap ;; aside ;; nip ;; over ;; minimum ;; back ;; dec) ;;
      drop ;; nip ;; nip

/-- The variables e lie at the places r of the stack L. -/
def Lies (r e L : List ℕ) : Prop := e = r.map (fun j => L.getD j 0) ∧ ∀ j ∈ r, j < L.length

section
variable {r e L : List ℕ} {a : ℕ}

lemma Lies.under (h : Lies r e L) (K : List ℕ) : Lies (r.map (·+K.length)) e (K ++ L) := by
  refine ⟨?_, ?_⟩
  · rw [h.1, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]
  · simp only [List.mem_map]
    rintro _ ⟨j, hj, rfl⟩
    have := h.2 j hj
    simp; omega

lemma Lies.cons (h : Lies r e L) {j : ℕ} (hj : j < L.length) (ha : L[j] = a) : Lies (j :: r) (a :: e) L := by
  refine ⟨?_, ?_⟩
  · rw [List.map_cons, ← h.1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, ha]; rfl
  · simpa using ⟨hj, h.2⟩
end

lemma eval_mono (P : ℕ[X]) {a b : ℕ} (h : a ≤ b) : P.eval a ≤ P.eval b := by
  rw [eval_eq_sum_range, eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-- The command `comp p` is right, and P bounds its steps. -/
def Good (p : Program) (P : ℕ[X]) : Prop := ∀ (i : List (Bool ⊕ Bool)) (o : List Bool) (r e L M : List ℕ),
  Lies r e L → Does (comp p r) (N i o [] L M) (N i o [] ((p.run e).1 :: L) M) (P.eval ((p.run e).2 + wt L))

lemma digits_pos (l : List ℕ) : 1 ≤ digits l := by unfold digits; omega

/-- Two arguments and an operation on them. -/
lemma good_two {x y : Program} {P Q : ℕ[X]} (hx : Good x P) (hy : Good y Q) {op : Com} (g w : ℕ → ℕ → ℕ) (C : ℕ)
    (hw : ∀ a b, digits [a, b] ≤ w a b)
    (h : ∀ i o L M a b, Does op (N i o [] (b :: a :: L) M) (N i o [] (g a b :: L) M) (C*(w a b)^2))
    (i : List (Bool ⊕ Bool)) (o : List Bool) (r e L M : List ℕ) (hr : Lies r e L) :
    Does (comp x r ;; comp y (r.map (·+1)) ;; op) (N i o [] L M)
      (N i o [] (g (x.run e).1 (y.run e).1 :: L) M)
      ((P + Q + Polynomial.C C*X^2).eval ((x.run e).2 + (y.run e).2 + w (x.run e).1 (y.run e).1 + wt L)) := by
  have h1 := hx i o r e L M hr
  have h2 := hy i o (r.map (·+1)) e ((x.run e).1 :: L) M (hr.under [_])
  refine (h1.seq (h2.seq (h i o L M _ _))).mono ?_
  have hw := hw (x.run e).1 (y.run e).1
  simp only [digits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hw
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, wt_cons]
  set u := (x.run e).2 + (y.run e).2 + w (x.run e).1 (y.run e).1 + wt L with hu
  have e1 := eval_mono P (show (x.run e).2 + wt L ≤ u by omega)
  have e2 := eval_mono Q (show (y.run e).2 + ((x.run e).1.size + 1 + wt L) ≤ u by omega)
  have e3 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (show w (x.run e).1 (y.run e).1 ≤ u by omega) 2)
  omega

/-- The rounds of a loop of the language. -/
def turns (k m : ℕ) (b : Program) (e : List ℕ) (first : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
  Nat.rec first (fun i p => (min (b.run (p.1 :: i :: e)).1 m,
    p.2 + (b.run (p.1 :: i :: e)).2 + digits [k, m, i, p.1, (b.run (p.1 :: i :: e)).1])) j

lemma run_iterate (k m a b : Program) (e : List ℕ) : (Program.iterate k m a b).run e =
    turns (k.run e).1 (m.run e).1 b e (min (a.run e).1 (m.run e).1,
      (k.run e).2 + (m.run e).2 + (a.run e).2 + digits [(k.run e).1, (m.run e).1, (a.run e).1]) (k.run e).1 := rfl

lemma turns_succ (k m : ℕ) (b : Program) (e : List ℕ) (first : ℕ × ℕ) (j : ℕ) :
    turns k m b e first (j+1) = (min (b.run ((turns k m b e first j).1 :: j :: e)).1 m,
      (turns k m b e first j).2 + (b.run ((turns k m b e first j).1 :: j :: e)).2 +
        digits [k, m, j, (turns k m b e first j).1, (b.run ((turns k m b e first j).1 :: j :: e)).1]) := rfl

lemma turns_time (k m : ℕ) (b : Program) (e : List ℕ) (first : ℕ × ℕ) (j : ℕ) :
    first.2 + j ≤ (turns k m b e first j).2 := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have := digits_pos [k, m, j, (turns k m b e first j).1, (b.run ((turns k m b e first j).1 :: j :: e)).1]
    rw [turns_succ]
    omega

lemma turns_mono (k m : ℕ) (b : Program) (e : List ℕ) (first : ℕ × ℕ) :
    Monotone fun j => (turns k m b e first j).2 := by
  refine monotone_nat_of_le_succ fun j => ?_
  rw [turns_succ, Nat.add_assoc]
  exact Nat.le_add_right _ _

lemma good_iterate {k m a b : Program} {Pk Pm Pa Pb : ℕ[X]} (hk : Good k Pk) (hm : Good m Pm) (ha : Good a Pa)
    (hb : Good b Pb) : Good (.iterate k m a b)
      ((Pk + Pm + Pa + X*Pb).comp (C 2*X + C 5) + C 3000*(X+C 1)^2) := by
  intro i o r e L M hr
  rw [run_iterate]
  set K := (k.run e).1 with hK
  set m0 := (m.run e).1 with hm0
  set a0 := (a.run e).1 with ha0
  set first : ℕ × ℕ := (min a0 m0, (k.run e).2 + (m.run e).2 + (a.run e).2 + digits [K, m0, a0]) with hf
  set P := turns K m0 b e first with hP
  have h0 : (P 0) = first := rfl
  set u := (P K).2 + wt L with hu
  have f1 : first.2 + K ≤ (P K).2 := turns_time ..
  have f2 : first.2 = (k.run e).2 + (m.run e).2 + (a.run e).2 + (1 + (K.size + (m0.size + (a0.size + 0)))) := rfl
  have h1 := hk i o r e L M hr
  have h2 := hm i o (r.map (·+1)) e (K :: L) M (hr.under [K])
  have h3 := ha i o (r.map (·+2)) e (m0 :: K :: L) M (hr.under [m0, K])
  have h4 := over_does (i := i) (o := o) (d := []) (a := a0) (b := m0) (L := K :: L) (M := M)
  have h5 := minimum_does (i := i) (o := o) (d := []) (y := m0) (x := a0) (L := m0 :: K :: L) (M := M)
  have h6 := pick_does (i := i) (o := o) (d := []) 2 (L := min a0 m0 :: m0 :: K :: L) (M := M) (by simp)
  have loop := whilePos_does (i := i) (o := o) (d := []) (M := M) (n := K) (T := Pb.eval (2*u+5) + 1000*(u+1))
    (p := pick 3 ;; over ;; sub ;; comp b (2 :: 0 :: r.map (·+5)) ;;
        nip ;; swap ;; aside ;; nip ;; over ;; minimum ;; back ;; dec)
    (fun j => K-j) (fun j => (P j).1 :: m0 :: K :: L) (fun j hj => ?_) (Nat.sub_self K)
  · have h7 := drop_does (i := i) (o := o) (d := []) (a := 0) (L := (P K).1 :: m0 :: K :: L) (M := M)
    have h8 := nip_does (i := i) (o := o) (d := []) (a := (P K).1) (b := m0) (L := K :: L) (M := M)
    have h9 := nip_does (i := i) (o := o) (d := []) (a := (P K).1) (b := K) (L := L) (M := M)
    refine (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (loop.seq (h7.seq (h8.seq h9))))))))).mono ?_
    have v1 := size_mono (min_le_left a0 m0)
    have v2 := size_mono (show (P K).1 ≤ m0 by
      rcases Nat.eq_zero_or_pos K with h | h
      · rw [h, h0]; exact min_le_right _ _
      · obtain ⟨j, hj⟩ : ∃ j, K = j+1 := ⟨K-1, by omega⟩
        rw [hj, hP, turns_succ]; exact min_le_right _ _)
    have g1 := eval_mono Pk (show (k.run e).2 + wt L ≤ 2*u+5 by omega)
    have g2 := eval_mono Pm (show (m.run e).2 + wt (K :: L) ≤ 2*u+5 by rw [wt_cons]; omega)
    have g3 := eval_mono Pa (show (a.run e).2 + wt (m0 :: K :: L) ≤ 2*u+5 by rw [wt_cons, wt_cons]; omega)
    have g4 : K*(Pb.eval (2*u+5) + 1000*(u+1) + 1) ≤ (2*u+5)*Pb.eval (2*u+5) + 1001*(u+1)^2 := by
      calc _ ≤ u*(Pb.eval (2*u+5) + 1000*(u+1) + 1) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ u*Pb.eval (2*u+5) + (u+1)*(1000*(u+1)+(u+1)) := by
          rw [Nat.add_assoc, Nat.mul_add]
          exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _
        _ = u*Pb.eval (2*u+5) + 1001*(u+1)^2 := by ring
        _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
    have g5 := le_square u
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_comp]
    simp only [wt_cons, Nat.size_zero] at *
    generalize (u+1)^2 = q at *
    omega
  · set v := (P j).1 with hv
    set R := b.run (v :: j :: e) with hR
    have hs : P (j+1) = (min R.1 m0, (P j).2 + R.2 + digits [K, m0, j, v, R.1]) := turns_succ ..
    have t1 : (P (j+1)).2 ≤ (P K).2 := turns_mono K m0 b e first (show j+1 ≤ K by omega)
    rw [hs] at t1
    simp only [digits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at t1
    have s1 := pick_does (i := i) (o := o) (d := []) 3 (L := (K-j) :: v :: m0 :: K :: L) (M := M) (by simp)
    have s2 := over_does (i := i) (o := o) (d := []) (a := K) (b := K-j) (L := v :: m0 :: K :: L) (M := M)
    have s3 := sub_does (i := i) (o := o) (d := []) (a := K-j) (b := K) (L := (K-j) :: v :: m0 :: K :: L) (M := M)
    rw [show K-(K-j) = j by omega] at s3
    have s4 := hb i o (2 :: 0 :: r.map (·+5)) (v :: j :: e) (j :: (K-j) :: v :: m0 :: K :: L) M
      (((hr.under [j, K-j, v, m0, K]).cons (j := 0) (by simp) rfl).cons (j := 2) (by simp) rfl)
    rw [← hR] at s4
    have s5 := nip_does (i := i) (o := o) (d := []) (a := R.1) (b := j) (L := (K-j) :: v :: m0 :: K :: L) (M := M)
    have s6 := swap_does (i := i) (o := o) (d := []) (a := R.1) (b := K-j) (L := v :: m0 :: K :: L) (M := M)
    have s7 := aside_does (i := i) (o := o) (d := []) (a := K-j) (L := R.1 :: v :: m0 :: K :: L) (M := M)
    have s8 := nip_does (i := i) (o := o) (d := []) (a := R.1) (b := v) (L := m0 :: K :: L) (M := (K-j) :: M)
    have s9 := over_does (i := i) (o := o) (d := []) (a := R.1) (b := m0) (L := K :: L) (M := (K-j) :: M)
    have s10 := minimum_does (i := i) (o := o) (d := []) (y := m0) (x := R.1) (L := m0 :: K :: L) (M := (K-j) :: M)
    have s11 := back_does (i := i) (o := o) (d := []) (a := K-j) (L := min R.1 m0 :: m0 :: K :: L) (M := M)
    have s12 := dec_does (i := i) (o := o) (d := []) (a := K-j) (L := min R.1 m0 :: m0 :: K :: L) (M := M)
    refine ⟨by omega, ?_⟩
    rw [hs, ← Nat.sub_sub]
    refine (s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq (s8.seq (s9.seq (s10.seq
      (s11.seq s12))))))))))).mono ?_
    have v1 := size_mono (Nat.sub_le K j)
    have g1 := eval_mono Pb (show R.2 + wt (j :: (K-j) :: v :: m0 :: K :: L) ≤ 2*u+5 by
      simp only [wt_cons]; omega)
    simp only [wt_cons] at *
    omega

lemma digits_two (a b : ℕ) : digits [a, b] = a.size+b.size+1 := by
  simp only [digits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

lemma digits_square (a b : ℕ) : digits [a, b] ≤ digits [a, b]^2 := by
  rw [digits_two]; exact le_square _

/-- Every program has a machine command whose time is polynomial in the time of the program. -/
theorem compile (p : Program) : ∃ P, Good p P := by
  induction p with
  | number c =>
    refine ⟨X+C 2, fun i o r e L M _ => const_does.mono ?_⟩
    simp only [Program.run, digits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eval_add, eval_X, eval_C]
    omega
  | var j =>
    refine ⟨C 30*(X+C 1)^2, fun i o r e L M hr => ?_⟩
    simp only [Program.run, digits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eval_add, eval_X, eval_C,
      eval_mul, eval_pow, comp]
    cases hj : r[j]? with
    | none =>
      have : e.getD j 0 = 0 := by
        rw [hr.1, List.getD_eq_getElem?_getD, List.getElem?_map, hj]; rfl
      rw [this]
      refine const_does.mono ?_
      rw [Nat.size_zero]
      have := le_square (1 + (0+0) + wt L)
      omega
    | some l =>
      have hl : l < L.length := hr.2 l (List.mem_of_getElem? hj)
      have : e.getD j 0 = L[l] := by
        rw [hr.1, List.getD_eq_getElem?_getD, List.getElem?_map, hj]
        simp [List.getD_eq_getElem?_getD, hl]
      rw [this]
      refine (pick_does l hl).mono ?_
      have := length_le_wt L
      rw [Nat.mul_assoc, pow_two]
      refine Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  | add x y h1 h2 =>
    obtain ⟨P, hP⟩ := h1
    obtain ⟨Q, hQ⟩ := h2
    exact ⟨_, good_two hP hQ (fun a b => a+b) (fun a b => digits [a, b]) 20 (fun _ _ => le_rfl) fun i o L M a b => by
      have := le_square (a.size+b.size)
      rw [Nat.add_comm a b]
      refine add_does.mono ?_
      rw [digits_two]
      omega⟩
  | sub x y h1 h2 =>
    obtain ⟨P, hP⟩ := h1
    obtain ⟨Q, hQ⟩ := h2
    exact ⟨_, good_two hP hQ (fun a b => a-b) (fun a b => digits [a, b]) 20 (fun _ _ => le_rfl) fun i o L M a b => by
      have := le_square (a.size+b.size)
      refine sub_does.mono ?_
      rw [digits_two]
      omega⟩
  | mul x y h1 h2 =>
    obtain ⟨P, hP⟩ := h1
    obtain ⟨Q, hQ⟩ := h2
    exact ⟨_, good_two hP hQ (fun a b => a*b) (fun a b => digits [a, b]^2) 300 (fun a b => digits_square a b)
      fun i o L M a b => by
        refine times_does.mono ?_
        rw [← digits_two]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (digits_square a b) 2)⟩
  | div x y h1 h2 =>
    obtain ⟨P, hP⟩ := h1
    obtain ⟨Q, hQ⟩ := h2
    exact ⟨_, good_two hP hQ (fun a b => a/b) (fun a b => digits [a, b]^2) 500 (fun a b => digits_square a b)
      fun i o L M a b => by
        refine quotient_does.mono ?_
        rw [← digits_two]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (digits_square a b) 2)⟩
  | min x y h1 h2 =>
    obtain ⟨P, hP⟩ := h1
    obtain ⟨Q, hQ⟩ := h2
    exact ⟨_, good_two hP hQ (fun a b => min a b) (fun a b => digits [a, b]) 120 (fun _ _ => le_rfl) fun i o L M a b => by
      have := le_square (a.size+b.size)
      refine minimum_does.mono ?_
      rw [digits_two]
      omega⟩
  | less x y h1 h2 =>
    obtain ⟨P, hP⟩ := h1
    obtain ⟨Q, hQ⟩ := h2
    exact ⟨_, good_two hP hQ (fun a b => if a < b then 1 else 0) (fun a b => digits [a, b]) 70 (fun _ _ => le_rfl) fun i o L M a b => by
      have := le_square (a.size+b.size)
      refine lessThan_does.mono ?_
      rw [digits_two]
      omega⟩
  | shift x y h1 h2 =>
    obtain ⟨P, hP⟩ := h1
    obtain ⟨Q, hQ⟩ := h2
    exact ⟨_, good_two hP hQ (fun a b => a*2^b) (fun a b => digits [a, b, a*2^b]) 100
      (fun a b => by simp only [digits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
      fun i o L M a b => by
        refine shiftLeft_does.mono (le_of_eq ?_)
        simp only [digits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        ring⟩
  | digit x y h1 h2 =>
    obtain ⟨P, hP⟩ := h1
    obtain ⟨Q, hQ⟩ := h2
    exact ⟨_, good_two hP hQ (fun a b => if a.testBit b then 1 else 0) (fun a b => digits [a, b]) 500 (fun _ _ => le_rfl) fun i o L M a b => by
      refine digitAt_does.mono ?_
      rw [digits_two]⟩
  | length x h1 =>
    obtain ⟨P, hP⟩ := h1
    refine ⟨P + C 200*X^2, fun i o r e L M hr => ((hP i o r e L M hr).seq count_does).mono ?_⟩
    simp only [Program.run, eval_add, eval_mul, eval_C, eval_pow, eval_X, digits, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    refine Nat.add_le_add (eval_mono P (by omega)) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  | choose c x y h1 h2 h3 =>
    obtain ⟨P, hP⟩ := h1
    obtain ⟨Q, hQ⟩ := h2
    obtain ⟨R, hR⟩ := h3
    refine ⟨P + Q + R + C 10*(X + C 1), fun i o r e L M hr => ?_⟩
    have s1 := hP i o r e L M hr
    simp only [Program.run, eval_add, eval_mul, eval_C, eval_X, digits, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    by_cases h : (c.run e).1 = 0
    · simp only [h, ne_eq, not_true_eq_false, ite_false]
      have s2 := ifZero_zero (q := drop ;; comp x r) ((drop_does (i := i) (o := o) (d := []) (a := 0) (L := L) (M := M)).seq
        (hR i o r e L M hr))
      rw [h] at s1
      refine (s1.seq s2).mono ?_
      set u := (c.run e).2 + (y.run e).2 + (1 + (Nat.size 0 + ((y.run e).1.size + 0))) + wt L with hu
      have g1 := eval_mono P (show (c.run e).2 + wt L ≤ u by omega)
      have g2 := eval_mono R (show (y.run e).2 + wt L ≤ u by omega)
      omega
    · simp only [ne_eq, h, not_false_eq_true, ite_true]
      have s2 := ifZero_pos (p := drop ;; comp y r) h ((drop_does (i := i) (o := o) (d := []) (a := (c.run e).1) (L := L)
        (M := M)).seq (hQ i o r e L M hr))
      refine (s1.seq s2).mono ?_
      set u := (c.run e).2 + (x.run e).2 + (1 + ((c.run e).1.size + ((x.run e).1.size + 0))) + wt L with hu
      have g1 := eval_mono P (show (c.run e).2 + wt L ≤ u by omega)
      have g2 := eval_mono Q (show (x.run e).2 + wt L ≤ u by omega)
      omega
  | bind x b h1 h2 =>
    obtain ⟨P, hP⟩ := h1
    obtain ⟨Q, hQ⟩ := h2
    refine ⟨P + Q + C 20*(X + C 1), fun i o r e L M hr => ?_⟩
    have s1 := hP i o r e L M hr
    have s2 := hQ i o (0 :: r.map (·+1)) ((x.run e).1 :: e) ((x.run e).1 :: L) M
      ((hr.under [(x.run e).1]).cons (j := 0) (by simp) rfl)
    refine (s1.seq (s2.seq nip_does)).mono ?_
    simp only [Program.run, eval_add, eval_mul, eval_C, eval_X, digits, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, wt_cons]
    set y := b.run ((x.run e).1 :: e)
    set u := (x.run e).2 + y.2 + (1 + ((x.run e).1.size + (y.1.size + 0))) + wt L with hu
    have g1 := eval_mono P (show (x.run e).2 + wt L ≤ u by omega)
    have g2 := eval_mono Q (show y.2 + ((x.run e).1.size + 1 + wt L) ≤ u by omega)
    omega
  | iterate k m a b h1 h2 h3 h4 =>
    obtain ⟨_, h1⟩ := h1
    obtain ⟨_, h2⟩ := h2
    obtain ⟨_, h3⟩ := h3
    obtain ⟨_, h4⟩ := h4
    exact ⟨_, good_iterate h1 h2 h3 h4⟩

end CliqueMachine
