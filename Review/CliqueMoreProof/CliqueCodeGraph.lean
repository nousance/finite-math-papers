module

public import Review.CliqueMoreProof.CliqueCodeCount
public import Review.CliqueMoreProof.CliqueCount

@[expose] public section
/-!
# The adjacency matrix and the parameters as programs
-/
namespace CliqueMore
open Finset FiniteMath.Verification.CliqueConstruction

namespace Code
variable {N s g m n h a b c w x y z d i j k t T u ℓ r f S p q : Program} {e : List ℕ}

/-! ## The adjacency matrix -/

/-- One if vertex number x of block h, and so the vertex E + x of the graph, is adjacent to v. -/
def blockP (N s g m w E h x v : Program) : Program :=
  .bind (placeP N s g m h) (
    let U := up
    .choose (.less (U v) (U m))
      (linkP (U w) (U g) (.var 0) (wideP (U N) (U s) (U h)) (countP (U N) (U s) (U g) (U m) (U h) (.var 0)) (U v) (U x))
      (both (atMost (U E) (U v)) (.less (U v) (U E + (wideP (U N) (U s) (U h) + .number 2*U g)))))

lemma val_block {E x' : Program} (hb : ∀ i, place (val N e) (val s e) (val g e) (val m e) i ≤ val m e) :
    val (blockP N s g m w E h x' d) e = bit (if val d e < val m e then
        link (val w e) (val g e) (place (val N e) (val s e) (val g e) (val m e) (val h e))
          (wide (val N e) (val s e) (val h e)) (rows (val N e) (val s e) (val g e) (val m e) (val h e)) (val d e) (val x' e) = true
      else val E e ≤ val d e ∧ val d e < val E e + (wide (val N e) (val s e) (val h e) + 2*val g e)) := by
  rw [blockP, val_bind, val_place hb, val_if val_less']
  simp only [val_up]
  split_ifs with h1
  · rw [val_link]
    simp only [val_up, val_var_zero, val_wide, val_count, rows, h1, if_true]
    exact bit_congr Iff.rfl
  · rw [val_both val_atMost val_less']
    simp only [val_up, val_add, val_mul, val_number, val_wide, h1, if_false]

/-- One if some value below `count` passes the test. -/
def someP (count body : Program) : Program := .choose (sum count count body) (.number 1) (.number 0)

lemma val_some {count body : Program} {P : ℕ → Prop} [DecidablePred P]
    (h : ∀ i ∈ range (val count e), val body (i :: e) = bit (P i)) :
    val (someP count body) e = bit (∃ i ∈ range (val count e), P i) := by
  rw [someP, val_choose, val_sum, sum_congr rfl h, min_eq_left]
  · simp only [val_number, ne_eq, sum_eq_zero_iff, not_forall, bit]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨i, hi, h⟩; exact ⟨i, hi, by by_contra hc; exact h (if_neg hc)⟩
    · rintro ⟨i, hi, h⟩; exact ⟨i, hi, by rw [if_pos h]; exact one_ne_zero⟩
  · refine (sum_le_sum (g := fun _ => 1) fun d _ => ?_).trans (by simp)
    unfold bit; split_ifs <;> simp

/-- One if some block contains the vertex u of the graph and the pair u, d is adjacent. Here F is
the first vertex of the blocks. -/
def anyP (n N s g m w F u d : Program) : Program :=
  someP N (.bind (beforeP (up n) (up N) (up s) (up g) (up m) (.var 0)) (
    let U := fun p => up (up p)
    both (atMost (.var 0) (U u - U F))
      (both (.less (U u - U F) (.var 0 + weightP (U N) (U s) (U g) (U m) (.var 1)))
        (blockP (U N) (U s) (U g) (U m) (U w) (U F + .var 0) (.var 1) (U u - U F - .var 0) (U d)))))

lemma val_any {F u : Program} (hb : ∀ i, place (val N e) (val s e) (val g e) (val m e) i ≤ val m e)
    (hn : before (val N e) (val s e) (val g e) (val m e) (val N e) ≤ val n e) :
    val (anyP n N s g m w F u d) e = bit (∃ h ∈ range (val N e),
      before (val N e) (val s e) (val g e) (val m e) h ≤ val u e - val F e ∧
      val u e - val F e < before (val N e) (val s e) (val g e) (val m e) h +
        weight (val N e) (val s e) (val g e) (val m e) h ∧
      if val d e < val m e then link (val w e) (val g e) (place (val N e) (val s e) (val g e) (val m e) h)
          (wide (val N e) (val s e) h) (rows (val N e) (val s e) (val g e) (val m e) h) (val d e)
          (val u e - val F e - before (val N e) (val s e) (val g e) (val m e) h) = true
        else val F e + before (val N e) (val s e) (val g e) (val m e) h ≤ val d e ∧
          val d e < val F e + before (val N e) (val s e) (val g e) (val m e) h +
            (wide (val N e) (val s e) h + 2*val g e)) := by
  refine val_some fun h hh => ?_
  have hh := mem_range.mp hh
  rw [val_bind, val_before (by simpa using hb)
    (by simpa using (before_mono (N := val N e) (s := val s e) (g := val g e) (m := val m e) hh.le).trans hn)]
  simp only [val_up, val_var_zero]
  rw [val_both val_atMost (val_both val_less' (val_block (by simpa using hb)))]
  simp only [val_add, val_sub, val_up, val_var_zero, val_var_succ]
  rw [val_weight (by simpa using hb)]
  simp only [val_up, val_var_zero, val_var_succ]

def edgeP (n N s g m b w x f u d : Program) : Program :=
  .choose (.less u m) (.number 1)
    (.choose (.less u (m+f)) (.less d (degreeP b m x (u-m)))
      (.choose (.less u (m+f+g)) (.less d ((u-(m+f)) + .digit w (u-(m+f))))
        (anyP n N s g m w (m+f+g) u d)))

/-- What the last loops need. -/
structure Bounded (n N s g m b x : ℕ) : Prop where
  place : ∀ i, place N s g m i ≤ m
  before : before N s g m N ≤ n
  rest : ∀ i, rest b m x i ≤ x

lemma val_edge {u : Program} (H : Bounded (val n e) (val N e) (val s e) (val g e) (val m e) (val b e) (val x e)) :
    val (edgeP n N s g m b w x f u d) e = bit (edge (val N e) (val s e) (val g e) (val m e) (val b e)
      (val w e) (val x e) (val f e) (val u e) (val d e) = true) := by
  unfold edgeP edge
  by_cases h1 : val u e < val m e
  · rw [val_if val_less', if_pos h1, if_pos h1]; rfl
  rw [val_if val_less', if_neg h1, if_neg h1]
  by_cases h2 : val u e < val m e + val f e
  · rw [val_if val_less', if_pos (show val u e < val (m+f) e from h2), if_pos h2, val_less', val_degree H.rest]
    exact bit_congr (by rw [decide_eq_true_iff, val_sub])
  rw [val_if val_less', if_neg (show ¬ val u e < val (m+f) e from h2), if_neg h2]
  by_cases h3 : val u e < val m e + val f e + val g e
  · rw [val_if val_less', if_pos (show val u e < val (m+f+g) e from h3), if_pos h3, val_less']
    exact bit_congr (by rw [decide_eq_true_iff]; exact Iff.rfl)
  rw [val_if val_less', if_neg (show ¬ val u e < val (m+f+g) e from h3), if_neg h3, val_any H.place H.before]
  refine bit_congr ?_
  rw [decide_eq_true_iff]
  refine exists_congr fun h => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  simp only [val_add]
  split_ifs <;> simp

/-- The sum of the powers 2^p over the positions p of the ones in the matrix. -/
def codeP (n y N s g m S : Program) : Program :=
  .bind (placeP N s g m N) (
  .bind (wordP (up n) (up S) (up N) (up s) (up g) (up m) (up y) (.var 0)) (
    let U := fun p => up (up p)
  .bind (U n - (U m + U g + beforeP (U n) (U N) (U s) (U g) (U m) (U N))) (
    let U := fun p => up (up (up p))
  .bind ((U y - (pow (U m) + totalP (U n) (U S) (U N) (U s) (U g) (U m) (.var 1))) / pow (.var 2) - (.var 0 - .number 1)) (
    let U := fun p => up (up (up (up p)))
    sum (U n * U n) (pow (U n * U n)) (
    let U := fun p => up (up (up (up (up p))))
    .bind (.min (.var 0 / U n) (U n)) (
    let U := fun p => up (up (up (up (up (up p)))))
    .bind (.min (.var 1 - .var 0 * U n) (U n)) (
    let U := fun p => up (up (up (up (up (up (up p))))))
    .choose
      (.choose (.less (.var 0) (.var 1))
        (edgeP (U n) (U N) (U s) (U g) (U m) (.var 6) (.var 5) (.var 3) (.var 4) (.var 1) (.var 0))
        (both (.less (.var 1) (.var 0))
          (edgeP (U n) (U N) (U s) (U g) (U m) (.var 6) (.var 5) (.var 3) (.var 4) (.var 0) (.var 1))))
      (pow (.var 2)) (.number 0))))))))

lemma bits_sum (K : ℕ) (f : ℕ → Bool) :
    (∑ p ∈ range K, if f p then 2^p else 0) < 2^K ∧
    ∀ p < K, (∑ p ∈ range K, if f p then 2^p else 0).testBit p = f p := by
  induction K with
  | zero => simp
  | succ K ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [sum_range_succ]
    cases hf : f K
    · refine ⟨by simp; exact h1.trans (Nat.pow_lt_pow_right (by decide) (by omega)), fun p hp => ?_⟩
      rcases (show p < K ∨ p = K by omega) with h | rfl
      · simpa using h2 p h
      · simp [hf, Nat.testBit_lt_two_pow h1]
    · refine ⟨by simp only [if_true, pow_succ]; omega, fun p hp => ?_⟩
      simp only [if_true]
      rw [bits_add h1]
      rcases (show p < K ∨ p = K by omega) with h | rfl
      · simp [h2 p h, h.ne]
      · simp [hf]

theorem val_code
    (H : Small (val n e) (val S e) (val N e) (val s e) (val g e) (val m e))
    (hw : ∀ p ≤ place (val N e) (val s e) (val g e) (val m e) (val N e),
      word (val N e) (val s e) (val g e) (val m e) (val y e) p ≤ 2^val n e)
    (B : ∀ b x, b = place (val N e) (val s e) (val g e) (val m e) (val N e) →
      x = excess (val y e) b (val m e) (total (val N e) (val s e) (val g e) (val m e)
        (word (val N e) (val s e) (val g e) (val m e) (val y e) b))
        (free (val n e) (val N e) (val s e) (val g e) (val m e)) →
      Bounded (val n e) (val N e) (val s e) (val g e) (val m e) b x) :
    val (codeP n y N s g m S) e = ∑ p ∈ range (val n e * val n e),
      if matrix (val n e) (val y e) (val N e) (val s e) (val g e) (val m e) (p/val n e) (p%val n e) then 2^p else 0 := by
  have B := B _ _ rfl rfl
  set b' := place (val N e) (val s e) (val g e) (val m e) (val N e) with hb'
  set w' := word (val N e) (val s e) (val g e) (val m e) (val y e) b' with hw'
  set f' := free (val n e) (val N e) (val s e) (val g e) (val m e) with hf'
  set x' := excess (val y e) b' (val m e) (total (val N e) (val s e) (val g e) (val m e) w') f' with hx'
  have e1 : val (placeP N s g m N) e = b' := val_place H.place
  have e2 : val (wordP (up n) (up S) (up N) (up s) (up g) (up m) (up y) (.var 0)) (b' :: e) = w' := by
    rw [val_word (by simpa using H) (by simpa using hw)]; simp only [val_up, val_var_zero, hw']
  have e3 : val (up (up n) - (up (up m) + up (up g) + beforeP (up (up n)) (up (up N)) (up (up s)) (up (up g)) (up (up m)) (up (up N))))
      (w' :: b' :: e) = f' := by
    simp only [val_sub, val_add, val_up]
    rw [val_before (by simpa using H.place) (by simpa using B.before)]
    simp only [val_up, hf', free]
  have e4 : val ((up (up (up y)) - (pow (up (up (up m))) + totalP (up (up (up n))) (up (up (up S))) (up (up (up N)))
      (up (up (up s))) (up (up (up g))) (up (up (up m))) (.var 1))) / pow (.var 2) - (.var 0 - .number 1))
      (f' :: w' :: b' :: e) = x' := by
    simp only [val_sub, val_add, val_div, val_pow, val_up, val_number, val_var_zero, val_var_succ]
    rw [val_total (by simpa using H)]
    simp only [val_up, val_var_zero, val_var_succ, hx', excess]
  simp only [codeP, val_bind, e1, e2, e3, e4]
  rw [val_sum]
  simp only [val_mul, val_pow, val_up]
  refine Eq.trans (congrArg (min · _) (sum_congr rfl fun p hp => ?_)) (min_eq_left (bits_sum _ fun p =>
    matrix (val n e) (val y e) (val N e) (val s e) (val g e) (val m e) (p/val n e) (p%val n e)).1.le)
  · rw [val_bind, val_bind, val_choose]
    have hp := mem_range.mp hp
    have hn : 0 < val n e := Nat.pos_of_ne_zero fun h => by simp [h] at hp
    have h0 : min (p/val n e) (val n e) = p/val n e := min_eq_left (Nat.div_le_of_le_mul hp.le)
    have hm : p - p/val n e*val n e = p%val n e := by
      have := Nat.div_add_mod' p (val n e); omega
    have h3 : min (p%val n e) (val n e) = p%val n e := min_eq_left (Nat.mod_lt _ hn).le
    simp only [val_min, val_div, val_sub, val_mul, val_pow, val_up, val_number, val_var_zero, val_var_succ]
    rw [val_if val_less', val_edge (by simpa using B), val_both val_less' (val_edge (by simpa using B))]
    simp only [val_up, val_var_zero, val_var_succ]
    simp only [h0, hm, h3]
    refine if_congr ?_ rfl rfl
    unfold matrix
    by_cases h1 : p%val n e < p/val n e
    · simp [bit_ne, h1, hb', hw', hf', hx']
    · by_cases h2 : p/val n e < p%val n e <;> simp [bit_ne, h1, h2, hb', hw', hf', hx']

end Code
end CliqueMore
