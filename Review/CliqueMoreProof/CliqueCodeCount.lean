module

public import Review.CliqueMoreProof.CliqueCode
public import Review.CliqueMoreProof.CliquePlan

@[expose] public section
/-!
# The count, the word and the free vertices as programs
-/
namespace CliqueMore
open Finset FiniteMath.Verification.CliqueConstruction

namespace Code
variable {N s g m n h a b c w x y z d i j k t T u ℓ r f S : Program} {e : List ℕ}

/-! ## Counting cliques -/

/-- One if core vertex d is counted in `seen`. -/
def seesP (w g a ℓ t i T d : Program) : Program :=
  both (either (equal i t) (linkP w g a ℓ t d (ℓ+.number 2*g+i)))
    (.number 1 - sum (ℓ+.number 2*g) (ℓ+.number 2*g)
      (both (.digit (up T) (v 0)) (.number 1 - linkP (up w) (up g) (up a) (up ℓ) (up t) (up d) (v 0))))

lemma val_sees : val (seesP w g a ℓ t i T d) e =
    bit (Sees (val w e) (val g e) (val a e) (val ℓ e) (val t e) (val i e) (val T e) (val d e)) := by
  unfold seesP Sees
  refine val_both (val_either val_equal (val_link.trans ?_)) ?_
  · simp only [val_add, val_mul, val_number]
    exact bit_congr Iff.rfl
  have h (x : ℕ) : val (both (.digit (up T) (v 0)) (.number 1 - linkP (up w) (up g) (up a) (up ℓ) (up t) (up d) (v 0)))
      (x :: e) = bit ((val T e).testBit x = true ∧
        ¬ link (val w e) (val g e) (val a e) (val ℓ e) (val t e) (val d e) x = true) := by
    refine val_both (val_digit'.trans ?_) (val_not (val_link.trans ?_)) <;>
      simp only [val_up, val_var_zero]
  rw [val_sub, val_number, val_sum, sum_congr rfl fun x _ => h x]
  simp only [val_add, val_mul, val_number]
  have le : ∑ x ∈ range (val ℓ e + 2*val g e), bit ((val T e).testBit x = true ∧
      ¬ link (val w e) (val g e) (val a e) (val ℓ e) (val t e) (val d e) x = true) ≤ val ℓ e + 2*val g e := by
    refine (sum_le_sum (g := fun _ => 1) fun i _ => ?_).trans (by simp)
    unfold bit; split_ifs <;> simp
  rw [min_eq_left le]
  unfold bit
  split_ifs with hc
  · rw [sum_eq_zero fun x hx => if_neg fun h => h.2 (hc x (mem_range.mp hx) h.1), Nat.sub_zero]
  · push Not at hc
    obtain ⟨x, hx, h1, h2⟩ := hc
    have : 1 ≤ ∑ x ∈ range (val ℓ e + 2*val g e), if (val T e).testBit x = true ∧
      ¬ link (val w e) (val g e) (val a e) (val ℓ e) (val t e) (val d e) x = true then 1 else 0 := by
      refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hx))
      simp [h1, h2]
    omega

def seenP (w g m a ℓ t i T : Program) : Program :=
  sum m m (seesP (up w) (up g) (up a) (up ℓ) (up t) (up i) (up T) (v 0))

lemma val_seen : val (seenP w g m a ℓ t i T) e =
    seen (val w e) (val g e) (val m e) (val a e) (val ℓ e) (val t e) (val i e) (val T e) := by
  rw [seen_eq, card_filter, seenP, val_sum, min_eq_left]
  · exact sum_congr rfl fun d _ => by rw [val_sees]; simp only [val_up, val_var_zero, bit]
  · refine (sum_le_sum (g := fun _ => 1) fun d _ => ?_).trans (by simp)
    rw [val_sees]; unfold bit; split_ifs <;> simp

/-- The bounds: S for the number of sets of positions and checks, and 2^n for the count. -/
def addedP (n S w g m a ℓ t : Program) : Program :=
  .choose t
    (sum (t+.number 1) (pow n) (sum (.min (pow (up ℓ + .number 2*up g)) (up S)) (pow (up n))
      (pow (seenP (up (up w)) (up (up g)) (up (up m)) (up (up a)) (up (up ℓ)) (up (up t)) (v 1) (v 0)))) - pow m)
    (.number 0)

lemma val_added (hS : 2^(val ℓ e + 2*val g e) ≤ val S e)
    (hn : val t e ≠ 0 → whole (val w e) (val g e) (val m e) (val a e) (val ℓ e) (val t e) ≤ 2^val n e) :
    val (addedP n S w g m a ℓ t) e =
      added (val w e) (val g e) (val m e) (val a e) (val ℓ e) (val t e) := by
  rw [addedP, val_choose]
  by_cases ht : val t e = 0
  · simp [ht, added]
  rw [if_pos ht, added, if_neg ht, val_sub, val_pow, val_sum]
  congr 1
  have inner : ∀ i ∈ range (val (t + .number 1) e),
      val (sum (.min (pow (up ℓ + .number 2*up g)) (up S)) (pow (up n))
        (pow (seenP (up (up w)) (up (up g)) (up (up m)) (up (up a)) (up (up ℓ)) (up (up t)) (v 1) (v 0)))) (i :: e) =
      ∑ T ∈ range (2^(val ℓ e + 2*val g e)),
        2^seen (val w e) (val g e) (val m e) (val a e) (val ℓ e) (val t e) i T := by
    intro i hi
    have h1 : ∀ T, val (pow (seenP (up (up w)) (up (up g)) (up (up m)) (up (up a)) (up (up ℓ)) (up (up t)) (v 1) (v 0)))
        (T :: i :: e) = 2^seen (val w e) (val g e) (val m e) (val a e) (val ℓ e) (val t e) i T := by
      intro T; rw [val_pow, val_seen]; simp only [val_up, val_var_zero, val_var_succ]
    have h2 : val (.min (pow (up ℓ + .number 2*up g)) (up S)) (i :: e) = 2^(val ℓ e + 2*val g e) := by
      simp only [val_min, val_pow, val_add, val_mul, val_up, val_number]; exact min_eq_left hS
    rw [val_sum, h2, sum_congr rfl fun T _ => h1 T, min_eq_left]
    simp only [val_pow, val_up]
    exact (single_le_sum (f := fun i => ∑ T ∈ range (2^(val ℓ e + 2*val g e)),
      2^seen (val w e) (val g e) (val m e) (val a e) (val ℓ e) (val t e) i T)
      (fun _ _ => Nat.zero_le _) hi).trans (hn ht)
  rw [sum_congr rfl inner, val_pow, min_eq_left]
  · simp only [val_add, val_number]
  · exact hn ht

def totalP (n S N s g m w : Program) : Program :=
  sum g (pow n) (pow (v 0 + .digit (up w) (v 0))) +
    sum N (pow n) (.bind (placeP (up N) (up s) (up g) (up m) (v 0))
      (addedP (up (up n)) (up (up S)) (up (up w)) (up (up g)) (up (up m)) (v 0) (wideP (up (up N)) (up (up s)) (v 1))
        (countP (up (up N)) (up (up s)) (up (up g)) (up (up m)) (v 1) (v 0))))

/-- What the loops need: places stay below m, and the counts below 2^n. -/
structure Small (n S N s g m : ℕ) : Prop where
  place : ∀ i, place N s g m i ≤ m
  sets : ∀ h, 2^(wide N s h + 2*g) ≤ S
  total : ∀ w, total N s g m w ≤ 2^n
  whole : ∀ w h, rows N s g m h ≠ 0 → whole w g m (CliqueMore.place N s g m h) (wide N s h) (rows N s g m h) ≤ 2^n

lemma val_total (H : Small (val n e) (val S e) (val N e) (val s e) (val g e) (val m e)) :
    val (totalP n S N s g m w) e = total (val N e) (val s e) (val g e) (val m e) (val w e) := by
  have ht := H.total (val w e)
  unfold total at ht ⊢
  have h1 : ∀ j, val (pow (v 0 + .digit (up w) (v 0))) (j :: e) = 2^(j + if (val w e).testBit j then 1 else 0) := by
    intro j; simp only [val_pow, val_add, val_var_zero, val_digit, val_up]
  have h2 : ∀ h, val (.bind (placeP (up N) (up s) (up g) (up m) (v 0))
      (addedP (up (up n)) (up (up S)) (up (up w)) (up (up g)) (up (up m)) (v 0) (wideP (up (up N)) (up (up s)) (v 1))
        (countP (up (up N)) (up (up s)) (up (up g)) (up (up m)) (v 1) (v 0)))) (h :: e) =
      added (val w e) (val g e) (val m e) (place (val N e) (val s e) (val g e) (val m e) h)
        (wide (val N e) (val s e) h) (rows (val N e) (val s e) (val g e) (val m e) h) := by
    intro h
    rw [val_bind, val_place (by simpa using H.place)]
    simp only [val_up, val_var_zero]
    rw [val_added]
    · simp only [val_up, val_var_zero, val_var_succ, val_wide, val_count, rows]
    · simpa only [val_up, val_var_zero, val_var_succ, val_wide] using H.sets h
    · simpa only [val_up, val_var_zero, val_var_succ, val_wide, val_count, rows] using H.whole (val w e) h
  rw [totalP, val_add, val_sum, val_sum, sum_congr rfl fun j _ => h1 j, sum_congr rfl fun h _ => h2 h,
    val_pow, min_eq_left (by omega), min_eq_left (by omega)]

def wordP (n S N s g m y b : Program) : Program :=
  .iterate b (pow n) (.number 0)
    (.choose (equal (.digit (totalP (up (up n)) (up (up S)) (up (up N)) (up (up s)) (up (up g)) (up (up m)) (v 0)) (v 1))
      (.digit (up (up y)) (v 1))) (v 0) (v 0 + pow (v 1)))

lemma val_word (H : Small (val n e) (val S e) (val N e) (val s e) (val g e) (val m e))
    (hb : ∀ p ≤ val b e, word (val N e) (val s e) (val g e) (val m e) (val y e) p ≤ 2^val n e) :
    val (wordP n S N s g m y b) e =
      word (val N e) (val s e) (val g e) (val m e) (val y e) (val b e) := by
  refine val_loop (word (val N e) (val s e) (val g e) (val m e) (val y e)) rfl (fun p _ => ?_)
    (fun p hp => by simpa using hb p hp)
  rw [val_if val_equal]
  simp only [val_digit, val_var_succ, val_var_zero, val_up, val_add, val_pow]
  rw [val_total (by simpa using H)]
  simp only [val_up, val_var_zero, word]
  refine if_congr ?_ rfl rfl
  cases (total _ _ _ _ _).testBit p <;> cases (val y e).testBit p <;> simp

/-! ## The free vertices -/

def restP (b m x j : Program) : Program :=
  .iterate j x x (v 0 - pow (.min (up (up m) + v 1 - up (up b)) (.length (v 0) - .number 1)) + .number 1)

lemma val_rest (hx : ∀ i, rest (val b e) (val m e) (val x e) i ≤ val x e) :
    val (restP b m x j) e = rest (val b e) (val m e) (val x e) (val j e) := by
  refine val_loop (rest (val b e) (val m e) (val x e)) rfl (fun i _ => ?_) (fun i _ => hx i)
  simp only [val_add, val_sub, val_min, val_pow, val_length, val_number, val_up, val_var_zero, val_var_succ, rest]

def degreeP (b m x j : Program) : Program :=
  b + .min (m+j-b) (.length (restP b m x j) - .number 1)

lemma val_degree (hx : ∀ i, rest (val b e) (val m e) (val x e) i ≤ val x e) :
    val (degreeP b m x j) e = degree (val b e) (val m e) (val x e) (val j e) := by
  simp only [degreeP, val_add, val_sub, val_min, val_length, val_number, val_rest hx, degree]

end Code
end CliqueMore
