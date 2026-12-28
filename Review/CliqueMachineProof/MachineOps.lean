module

public import Review.CliqueMachineProof.MachineArith

@[expose] public section
/-!
# The operations of the language

Every operation works on the numbers on top of the stack. The bounds for the number of steps are
quadratic in the number of digits and very generous.
-/
namespace CliqueMachine

variable {i : List (Bool ⊕ Bool)} {o d : List Bool} {L M : List ℕ} {a b x y : ℕ}

/-! ## Digits -/

lemma size_mono {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size := Nat.size_le_size h

lemma size_self (a : ℕ) : a.size ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self

lemma size_mul (a b : ℕ) : (a*b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self a) (Nat.lt_size_self b).le (Nat.two_pow_pos _)

lemma size_double (a : ℕ) (b : Bool) : (2*a+b.toNat).size ≤ a.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have := Nat.lt_size_self a
  cases b <;> simp <;> omega

lemma size_mul_pow (a k : ℕ) : (a*2^k).size ≤ a.size + k := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self a) (Nat.two_pow_pos _)

lemma size_one : (1:ℕ).size = 1 := by decide

lemma div_ne {a j : ℕ} (h : j < a.size) : a/2^j ≠ 0 := by
  have := Nat.lt_size.mp h
  exact (Nat.div_pos this (Nat.two_pow_pos j)).ne'

lemma div_size (a : ℕ) : a/2^a.size = 0 := Nat.div_eq_of_lt (Nat.lt_size_self a)

/-- At most u rounds of linear time are quadratic. -/
lemma rounds_le {n T u c : ℕ} (hn : n ≤ u) (hT : T ≤ c*(u+1)) : n*(T+1)+1 ≤ (c+2)*(u+1)^2 := by
  calc n*(T+1)+1 ≤ (u+1)*(c*(u+1)+(u+1)) + (u+1)*(u+1) := by
        have := Nat.mul_le_mul (show n ≤ u+1 by omega) (show T+1 ≤ c*(u+1)+(u+1) by omega)
        have : 1 ≤ (u+1)*(u+1) := Nat.mul_pos (by omega) (by omega)
        omega
    _ = _ := by ring

lemma le_square (u : ℕ) : u+1 ≤ (u+1)^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)

/-! ## Simple operations -/

def dec : Com := const 1 ;; sub

lemma dec_does : Does dec (N i o d (a :: L) M) (N i o d ((a-1) :: L) M) (17*a.size+40) :=
  (const_does.seq sub_does).mono (by rw [size_one]; omega)

def inc : Com := const 1 ;; add

lemma inc_does : Does inc (N i o d (a :: L) M) (N i o d ((a+1) :: L) M) (17*a.size+40) := by
  rw [Nat.add_comm a 1]
  exact (const_does.seq add_does).mono (by rw [size_one]; omega)

def half : Com := ifZero .skip (shr .skip .skip)

lemma half_does : Does half (N i o d (a :: L) M) (N i o d (a/2 :: L) M) 4 := by
  by_cases h : a = 0
  · subst h; exact (ifZero_zero .skip).mono (by omega)
  · refine ifZero_pos h (shr_does h (T := 1) ?_)
    split_ifs <;> exact .skip

/-- One if the top number is not zero. -/
def sign : Com := ifZero .skip (drop ;; const 1)

lemma sign_does : Does sign (N i o d (a :: L) M) (N i o d ((if a ≠ 0 then 1 else 0) :: L) M) (6*a.size+10) := by
  by_cases h : a = 0
  · subst h; exact (ifZero_zero .skip).mono (by omega)
  · rw [ite_eq_left h]
    exact (ifZero_pos h (drop_does.seq const_does)).mono (by rw [size_one]; omega)

/-- Remove the second number. -/
def nip : Com := aside ;; drop ;; back

lemma nip_does : Does nip (N i o d (a :: b :: L) M) (N i o d (a :: L) M) (6*(a.size+b.size)+12) :=
  (aside_does.seq (drop_does.seq back_does)).mono (by omega)

/-- Copy entry j to the top. -/
def pick : ℕ → Com
  | 0 => dup
  | j+1 => aside ;; pick j ;; back ;; swap

lemma size_le_wt {j : ℕ} (h : j < L.length) : L[j].size + 1 ≤ wt L := by
  induction L generalizing j with
  | nil => simp at h
  | cons a L ih =>
    cases j with
    | zero => simp
    | succ j => have := ih (j := j) (by simpa using h); simp only [List.getElem_cons_succ, wt_cons]; omega

lemma length_le_wt (L : List ℕ) : L.length ≤ wt L := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.length_cons, wt_cons]; omega

lemma pick_does (j : ℕ) : ∀ {L M : List ℕ} (h : j < L.length),
    Does (pick j) (N i o d L M) (N i o d (L[j] :: L) M) (30*(wt L+1)*(j+1)) := by
  induction j with
  | zero =>
    intro L M h
    cases L with
    | nil => simp at h
    | cons a L => exact dup_does.mono (by simp only [wt_cons]; omega)
  | succ j ih =>
    intro L M h
    cases L with
    | nil => simp at h
    | cons a L =>
      have h' : j < L.length := by simpa using h
      have := size_le_wt h'
      refine (aside_does.seq ((ih h').seq (back_does.seq swap_does))).mono ?_
      have e : 30*(wt L+1)*(j+1) ≤ 30*(wt (a :: L)+1)*(j+1) := by simp only [wt_cons]; gcongr; omega
      rw [Nat.mul_succ (30*(wt (a :: L)+1)) (j+1)]
      simp only [wt_cons] at e ⊢
      omega

/-! ## Comparison -/

/-- For the numbers y on top and x below: the smaller one. -/
def minimum : Com := aside ;; dup ;; back ;; sub ;; sub

lemma minimum_does : Does minimum (N i o d (y :: x :: L) M) (N i o d (min x y :: L) M) (120*(x.size+y.size)+120) := by
  have e : min x y = x-(x-y) := by omega
  have := size_mono (Nat.sub_le x y)
  rw [e]
  exact (aside_does.seq (dup_does.seq (back_does.seq (sub_does.seq sub_does)))).mono (by omega)

def lessThan : Com := swap ;; sub ;; sign

lemma lessThan_does : Does lessThan (N i o d (y :: x :: L) M) (N i o d ((if x < y then 1 else 0) :: L) M)
    (70*(x.size+y.size)+70) := by
  have e : (if x < y then 1 else 0) = if y-x ≠ 0 then 1 else 0 := by split_ifs <;> omega
  have := size_mono (Nat.sub_le y x)
  rw [e]
  exact (swap_does.seq (sub_does.seq sign_does)).mono (by omega)

/-! ## Number of digits -/

def count : Com := const 0 ;; swap ;;
  whilePos (shr (aside ;; inc ;; back) (aside ;; inc ;; back)) ;; drop

lemma count_does : Does count (N i o d (x :: L) M) (N i o d (x.size :: L) M) (200*(x.size+1)^2) := by
  have loop := whilePos_does (i := i) (o := o) (d := d) (M := M) (n := x.size) (T := 60*(x.size+1))
    (p := shr (aside ;; inc ;; back) (aside ;; inc ;; back))
    (fun j => x/2^j) (fun j => j :: L) (fun j hj => ?_) (div_size x)
  · simp only [pow_zero, Nat.div_one] at loop
    refine (const_does.seq (swap_does.seq (loop.seq drop_does))).mono ?_
    have h1 := rounds_le (le_refl x.size) (le_refl (60*(x.size+1)))
    have h2 := le_square x.size
    simp only [Nat.size_zero]
    generalize (x.size+1)^2 = q at *
    omega
  · refine ⟨div_ne hj, ?_⟩
    have h1 := size_mono (Nat.div_le_self (x/2^j) 2)
    have h2 := size_mono (Nat.div_le_self x (2^j))
    have h3 := size_self j
    refine (shr_does (div_ne hj) (T := 60*x.size+59) ?_).mono (by omega)
    rw [ite_self, pow_succ, ← Nat.div_div_eq_div_mul]
    exact (aside_does.seq (inc_does.seq back_does)).mono (by omega)

/-! ## Product -/

def times : Com := aside ;; aside ;; const 0 ;; back ;; back ;;
  whilePos (shr (aside ;; shl false ;; back) (aside ;; dup ;; aside ;; add ;; back ;; shl false ;; back)) ;;
  drop ;; drop

lemma shl_N (b : Bool) : Does (shl b) (N i o d (a :: L) M) (N i o d ((2*a+b.toNat) :: L) M) 3 := shl_does b

lemma times_does : Does times (N i o d (y :: x :: L) M) (N i o d (x*y :: L) M) (300*(x.size+y.size+1)^2) := by
  set u := x.size+y.size with hu
  have loop := whilePos_does (i := i) (o := o) (d := d) (M := M) (n := y.size) (T := 120*(u+1))
    (p := shr (aside ;; shl false ;; back) (aside ;; dup ;; aside ;; add ;; back ;; shl false ;; back))
    (fun j => y/2^j) (fun j => x*2^j :: x*(y%2^j) :: L) (fun j hj => ?_) (div_size y)
  · simp only [pow_zero, Nat.div_one, Nat.mod_one, Nat.mul_zero, Nat.mul_one,
      Nat.mod_eq_of_lt (Nat.lt_size_self y)] at loop
    refine (aside_does.seq (aside_does.seq (const_does.seq (back_does.seq (back_does.seq (loop.seq
      (drop_does.seq drop_does))))))).mono ?_
    have h1 := rounds_le (show y.size ≤ u by omega) (le_refl (120*(u+1)))
    have h2 := le_square u
    have h3 := size_mul_pow x y.size
    simp only [Nat.size_zero]
    generalize (u+1)^2 = q at *
    omega
  · refine ⟨div_ne hj, ?_⟩
    have h1 := size_mono (Nat.div_le_self (y/2^j) 2)
    have h2 := size_mono (Nat.div_le_self y (2^j))
    have h3 := size_mul_pow x j
    have h4 := (size_mono (Nat.mul_le_mul_left x (Nat.mod_le y (2^j)))).trans (size_mul x y)
    refine (shr_does (div_ne hj) (T := 120*u+119) ?_).mono (by omega)
    have e1 : x*2^(j+1) = 2*(x*2^j) + false.toNat := by rw [pow_succ]; simp; ring
    have e2 : x*(y%2^(j+1)) = x*(y%2^j) + (x*2^j)*(y/2^j%2) := by rw [Nat.mod_pow_succ]; ring
    rw [e1, e2, show y/2^(j+1) = y/2^j/2 by rw [pow_succ, Nat.div_div_eq_div_mul]]
    split_ifs with h
    · rw [h, Nat.mul_one, Nat.add_comm (x*(y%2^j))]
      have h5 : (x*2^j + x*(y%2^j)).size ≤ u+1 := by
        have h6 : x*2^j + x*(y%2^j) ≤ x*y := by
          have : y%2^j + 2^j ≤ y := by
            have := Nat.mod_pow_succ (x := y) (b := 2) (k := j)
            rw [h, Nat.mul_one] at this
            exact this ▸ Nat.mod_le y _
          calc _ = x*(y%2^j+2^j) := by ring
            _ ≤ x*y := Nat.mul_le_mul_left _ this
        exact ((size_mono h6).trans (size_mul x y)).trans (by omega)
      exact (aside_does.seq (dup_does.seq (aside_does.seq (add_does.seq (back_does.seq ((shl_N false).seq
        back_does)))))).mono (by omega)
    · rw [show y/2^j%2 = 0 by omega, Nat.mul_zero, Nat.add_zero]
      exact (aside_does.seq ((shl_N false).seq back_does)).mono (by omega)

/-! ## Shift -/

def shiftLeft : Com := aside ;; ifZero (back ;; drop) (back ;;
  whilePos (dec ;; aside ;; shl false ;; back) ;; drop)

lemma shiftLeft_does : Does shiftLeft (N i o d (y :: x :: L) M) (N i o d (x*2^y :: L) M)
    (100*(x.size+y.size+(x*2^y).size+1)^2) := by
  set u := x.size+y.size+(x*2^y).size with hu
  have h2 := le_square u
  by_cases hx : x = 0
  · subst hx
    rw [Nat.zero_mul]
    refine (aside_does.seq (ifZero_zero (back_does.seq drop_does))).mono ?_
    generalize (u+1)^2 = q at *
    omega
  · have hy : y < (x*2^y).size := Nat.lt_size.mpr (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hx))
    have loop := whilePos_does (i := i) (o := o) (d := d) (M := M) (n := y) (T := 60*(u+1))
      (p := dec ;; aside ;; shl false ;; back)
      (fun j => y-j) (fun j => x*2^j :: L) (fun j hj => ?_) (Nat.sub_self y)
    · simp only [pow_zero, Nat.sub_zero, Nat.mul_one] at loop
      refine (aside_does.seq (ifZero_pos hx (back_does.seq (loop.seq drop_does)))).mono ?_
      have h1 := rounds_le (show y ≤ u by omega) (le_refl (60*(u+1)))
      simp only [Nat.size_zero]
      generalize (u+1)^2 = q at *
      omega
    · refine ⟨by omega, ?_⟩
      have h1 := size_mono (show y-j ≤ y by omega)
      have h3 := size_mono (show y-j-1 ≤ y by omega)
      have e1 : x*2^(j+1) = 2*(x*2^j) + false.toNat := by rw [pow_succ]; simp; ring
      rw [e1, ← Nat.sub_sub]
      exact (dec_does.seq (aside_does.seq ((shl_N false).seq back_does))).mono (by omega)

/-! ## A digit -/

def lowest : Com := ifZero .skip (shr (drop ;; const 0) (drop ;; const 1))

lemma lowest_does : Does lowest (N i o d (a :: L) M) (N i o d (a%2 :: L) M) (6*a.size+20) := by
  by_cases h : a = 0
  · subst h; exact (ifZero_zero .skip).mono (by omega)
  · have := size_mono (Nat.div_le_self a 2)
    refine (ifZero_pos h (shr_does h (T := 6*a.size+10) ?_)).mono (by omega)
    split_ifs with h'
    · rw [h']; exact (drop_does.seq const_does).mono (by rw [size_one]; omega)
    · rw [show a%2 = 0 by omega]; exact (drop_does.seq const_does).mono (by rw [Nat.size_zero]; omega)

def digitAt : Com := aside ;; dup ;; count ;; back ;; minimum ;;
  whilePos (dec ;; aside ;; half ;; back) ;; drop ;; lowest

lemma digitAt_does : Does digitAt (N i o d (y :: x :: L) M) (N i o d ((if x.testBit y then 1 else 0) :: L) M)
    (500*(x.size+y.size+1)^2) := by
  set u := x.size+y.size with hu
  set k := min x.size y with hk
  have e : (if x.testBit y then 1 else 0) = x/2^k%2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases le_total x.size y with h | h
    · rw [hk, min_eq_left h, div_size, Nat.div_eq_of_lt ((Nat.lt_size_self x).trans_le (Nat.pow_le_pow_right (by decide) h))]
      simp
    · rw [hk, min_eq_right h]
      rcases Nat.mod_two_eq_zero_or_one (x/2^y) with h | h <;> simp [h]
  have loop := whilePos_does (i := i) (o := o) (d := d) (M := M) (n := k) (T := 60*(u+1))
    (p := dec ;; aside ;; half ;; back)
    (fun j => k-j) (fun j => x/2^j :: L) (fun j hj => ?_) (Nat.sub_self k)
  · simp only [pow_zero, Nat.sub_zero, Nat.div_one] at loop
    rw [e]
    refine (aside_does.seq (dup_does.seq (count_does.seq (back_does.seq (minimum_does.seq (loop.seq
      (drop_does.seq lowest_does))))))).mono ?_
    have h1 := rounds_le (show k ≤ u by omega) (le_refl (60*(u+1)))
    have h2 := le_square u
    have h3 := size_mono (Nat.div_le_self x (2^k))
    have h4 := size_self x.size
    have h5 : (x.size+1)^2 ≤ (u+1)^2 := by gcongr; omega
    simp only [Nat.size_zero]
    generalize (u+1)^2 = q at *
    generalize (x.size+1)^2 = q' at *
    omega
  · refine ⟨by omega, ?_⟩
    have h1 := size_mono (show k-j ≤ y by omega)
    have h2 := size_mono (show k-j-1 ≤ y by omega)
    rw [← Nat.sub_sub, pow_succ, ← Nat.div_div_eq_div_mul]
    exact (dec_does.seq (aside_does.seq (half_does.seq back_does))).mono (by omega)

end CliqueMachine
