module

public import Review.CliqueMoreProof.CliqueSyntax
public import Review.CliqueMoreProof.CliqueRecipe
public import Mathlib.Tactic.Ring

@[expose] public section
/-!
# The construction as a program

Each function of the recipe has a program with the same name. The lemmas say that the two
agree, as long as the values stay below the bounds written into the loops.
-/
namespace CliqueMore
open Finset FiniteMath.Verification.CliqueConstruction

namespace Code
local notation "#" k => Program.number k
abbrev v (i : ℕ) : Program := .var i
/-- The power 2^x. -/
def pow (x : Program) : Program := .shift (.number 1) x

variable {N s g m n h a b c w x y z d i j k t T u ℓ r f : Program} {e : List ℕ}

@[simp] lemma val_pow : val (pow x) e = 2^val x e := by simp [pow]

/-! ## The plan -/

def wideP (N s h : Program) : Program := N - (s*(h+.number 1)+.number 2)

lemma val_wide : val (wideP N s h) e = wide (val N e) (val s e) (val h e) := by
  simp [wideP, wide]

def countP (N s g m h a : Program) : Program :=
  .choose (both (atMost (s*(h+.number 1)+.number 2) N)
      (both (atMost g (pow (wideP N s h))) (.less (.number 4*pow (wideP N s h)) (m-a))))
    ((m-a)/pow (wideP N s h) - .number 2) (.number 0)

lemma val_count : val (countP N s g m h a) e =
    count (val N e) (val s e) (val g e) (val m e) (val h e) (val a e) := by
  rw [countP, val_if (val_both val_atMost (val_both val_atMost val_less'))]
  simp [count, val_wide]

def placeP (N s g m h : Program) : Program :=
  .iterate h m g (v 0 + countP (up (up N)) (up (up s)) (up (up g)) (up (up m)) (v 1) (v 0) *
    pow (wideP (up (up N)) (up (up s)) (v 1)))

lemma val_place (hb : ∀ i, place (val N e) (val s e) (val g e) (val m e) i ≤ val m e) :
    val (placeP N s g m h) e = place (val N e) (val s e) (val g e) (val m e) (val h e) :=
  val_loop (place (val N e) (val s e) (val g e) (val m e)) rfl
    (fun i _ => by simp [val_count, val_wide, place]) (fun i _ => hb i)

def rowsP (N s g m h : Program) : Program := countP N s g m h (placeP N s g m h)

lemma val_rows (hb : ∀ i, place (val N e) (val s e) (val g e) (val m e) i ≤ val m e) :
    val (rowsP N s g m h) e = rows (val N e) (val s e) (val g e) (val m e) (val h e) := by
  rw [rowsP, val_count, val_place hb, rows]

def weightP (N s g m h : Program) : Program :=
  .bind (rowsP N s g m h) (.choose (v 0) (wideP (up N) (up s) (up h) + .number 2*up g + v 0) (.number 0))

lemma val_weight (hb : ∀ i, place (val N e) (val s e) (val g e) (val m e) i ≤ val m e) :
    val (weightP N s g m h) e = weight (val N e) (val s e) (val g e) (val m e) (val h e) := by
  simp only [weightP, val_bind, val_rows hb, val_choose, val_var_zero, val_add, val_mul, val_up, val_wide,
    val_number, weight, ne_eq, ite_not]

/-- The bound n of the loop must hold for the value. -/
def beforeP (n N s g m h : Program) : Program :=
  sum h n (weightP (up N) (up s) (up g) (up m) (v 0))

lemma val_before (hb : ∀ i, place (val N e) (val s e) (val g e) (val m e) i ≤ val m e)
    (hn : before (val N e) (val s e) (val g e) (val m e) (val h e) ≤ val n e) :
    val (beforeP n N s g m h) e = before (val N e) (val s e) (val g e) (val m e) (val h e) := by
  rw [beforeP, val_sum, min_eq_left]
  · exact sum_congr rfl fun i _ => by rw [val_weight (by simpa using hb)]; simp
  · refine le_of_eq_of_le (sum_congr rfl fun i _ => ?_) hn
    rw [val_weight (by simpa using hb)]; simp

/-! ## Adjacency in a block -/

def zerosP (ℓ r : Program) : Program := sum ℓ ℓ (.number 1 - .digit (up r) (v 0))

lemma val_zeros : val (zerosP ℓ r) e = zeros (val ℓ e) (val r e) := by
  have h : ∀ i, val (.number 1 - .digit (up r) (v 0)) (i :: e) = if (val r e).testBit i then 0 else 1 := by
    intro i
    simp only [val_sub, val_number, val_digit, val_up, val_var_zero]
    split_ifs <;> rfl
  rw [zerosP, val_sum, sum_congr rfl fun i _ => h i, zeros, min_eq_left]
  refine (sum_le_sum (g := fun _ => 1) fun i _ => ?_).trans (by simp)
  split_ifs <;> simp

def addressP (ℓ r x : Program) : Program :=
  .choose (.less x ℓ) (.number 1 - .digit r x)
    (equal (.digit (zerosP ℓ r) ((x-ℓ)/.number 2)) (.digit (x-ℓ) (.number 0)))

lemma val_address : val (addressP ℓ r x) e = bit (address (val ℓ e) (val r e) (val x e) = true) := by
  rw [addressP, val_if val_less']
  unfold address
  split_ifs with h
  · rw [val_not val_digit']; exact bit_congr (by simp)
  · simp only [val_equal, val_digit, val_zeros, val_sub, val_div, val_number, Nat.testBit_zero]
    refine bit_congr ?_
    cases (zeros (val ℓ e) (val r e)).testBit ((val x e - val ℓ e)/2) <;>
      by_cases h : (val x e - val ℓ e)%2 = 1 <;> simp [h]

def linkP (w g a ℓ t d x : Program) : Program :=
  .bind (a - g + (t-.number 1)*pow ℓ) (
  .bind (up d - v 0 + .number 1) (
  .bind (v 0 - (pow (up (up ℓ)) + .number 2*up (up g))) (
    let U := fun p => up (up (up p))
    let L := U ℓ + .number 2*U g
    .choose (.less (U d) (v 2))
      (either (.less (U x) L) (.less (U d) (U a - U g + (U x - L)*pow (U ℓ))))
      (.choose (.less (v 1) (pow (U ℓ) + .number 2*U g))
        (either (atMost L (U x)) (.number 1 - equal (U x)
          (.choose (.less (v 1) (pow (U ℓ))) (.length (v 1) - .number 1) (U ℓ + (v 1 - pow (U ℓ))))))
        (.choose (.less (v 0) (pow (U ℓ)))
          (.choose (.less (U x) L) (addressP (U ℓ) (v 0) (U x))
            (.digit (U w) (U a + (U x - L)*pow (U ℓ) + v 0)))
          (.number 0))))))

lemma val_link : val (linkP w g a ℓ t d x) e =
    bit (link (val w e) (val g e) (val a e) (val ℓ e) (val t e) (val d e) (val x e) = true) := by
  simp only [linkP, val_bind]
  rw [val_if val_less']
  unfold link
  simp only [val_add, val_sub, val_mul, val_up, val_pow, val_number, val_var_zero, val_var_succ]
  split_ifs with h1 h2 h3 h4 h5
  · rw [val_either val_less' val_less']
    exact bit_congr (by simp)
  all_goals rw [val_if val_less']
  all_goals simp only [val_add, val_sub, val_mul, val_up, val_pow, val_number, val_var_zero, val_var_succ, *,
    if_true, if_false]
  · rw [val_either val_atMost (val_not val_equal)]
    refine bit_congr ?_
    simp only [val_add, val_sub, val_mul, val_up, val_pow, val_number, val_var_zero, val_var_succ, val_if val_less',
      val_length, h3, if_true, Bool.or_eq_true, decide_eq_true_iff, ne_eq]
  · rw [val_either val_atMost (val_not val_equal)]
    refine bit_congr ?_
    simp only [val_add, val_sub, val_mul, val_up, val_pow, val_number, val_var_zero, val_var_succ, val_if val_less',
      val_length, h3, if_false, Bool.or_eq_true, decide_eq_true_iff, ne_eq]
  · rw [val_if val_less']
    simp only [val_add, val_sub, val_mul, val_up, val_pow, val_number, val_var_zero, val_var_succ, h4,
      if_true, val_if val_less', h5, val_address]
  · rw [val_if val_less']
    simp only [val_add, val_sub, val_mul, val_up, val_pow, val_number, val_var_zero, val_var_succ, h4,
      if_true, val_if val_less', h5, if_false, val_digit']
  · rw [val_if val_less']
    simp only [val_add, val_sub, val_mul, val_up, val_pow, val_number, val_var_zero, val_var_succ, h4,
      if_false]
    simp [bit]

end Code
end CliqueMore
