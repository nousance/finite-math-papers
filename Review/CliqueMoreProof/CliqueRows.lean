module

public import Review.CliqueMoreProof.CliqueSets
public import Mathlib.Data.Nat.Digits.Div
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Log

@[expose] public section
/-!
# Counting cliques by evaluation

A graph on the numbers is given by the smaller neighbours of each vertex, as binary digits of a
number. The counter branches on the largest vertex until only a complete set of vertices is left.
All functions are written for fast evaluation in the kernel.
-/
namespace CliqueMore
open Finset

/-- Evaluate a number before it is used. -/
@[inline] def force {α : Type} (n : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) n

@[simp] lemma force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by cases n <;> rfl

/-! ## Number of ones -/

/-- The sum of the first K pieces of w digits. -/
def pieces (K w x : ℕ) : ℕ := ∑ i ∈ range K, x / 2^(w*i) % 2^w

/-- The number with ones at the w lower places of each of K pieces of 2w digits. -/
def comb (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | K+1 => (2^w-1) + 2^(2*w)*comb w K

lemma land_split {k a b c d : ℕ} (ha : a < 2^k) (hc : c < 2^k) :
    (a + 2^k*b) &&& (c + 2^k*d) = (a &&& c) + 2^k*(b &&& d) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h : a &&& c < 2^k := Nat.and_lt_two_pow _ hc
  rw [Nat.testBit_and, add_comm a, add_comm c, add_comm (a &&& c), Nat.testBit_two_pow_mul_add _ ha,
    Nat.testBit_two_pow_mul_add _ hc, Nat.testBit_two_pow_mul_add _ h]
  split_ifs <;> simp

/-- Add neighbouring pieces. -/
def fold (w M x : ℕ) : ℕ := Nat.add (Nat.land x M) (Nat.land (Nat.shiftRight x w) M)

lemma pieces_succ (K w x : ℕ) : pieces (K+1) w x = x % 2^w + pieces K w (x/2^w) := by
  unfold pieces
  rw [sum_range_succ', add_comm]
  congr 1
  · simp
  · refine sum_congr rfl fun i _ => ?_
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    congr 3; ring

lemma pieces_fold {w : ℕ} (hw : 0 < w) (K x : ℕ) : pieces K (2*w) (fold w (comb w K) x) = pieces (2*K) w x := by
  induction K generalizing x with
  | zero => simp [pieces]
  | succ K ih =>
    have pw := Nat.two_pow_pos w
    set c := x % 2^w
    set d := x / 2^w % 2^w
    set y := x / 2^w / 2^w
    have hx : x = (c + 2^w*d) + 2^(2*w)*y := by
      rw [two_mul w, pow_add]
      have h1 := Nat.mod_add_div x (2^w)
      have h2 := Nat.mod_add_div (x/2^w) (2^w)
      have : 2^w * (2^w * y) = 2^w*2^w*y := by ring
      rw [add_assoc, mul_assoc, ← Nat.mul_add, h2, h1]
    have hc : c < 2^w := Nat.mod_lt _ pw
    have hd : d < 2^w := Nat.mod_lt _ pw
    have h2 : 2^(2*w) = 2^w*2^w := by rw [two_mul, pow_add]
    have hcd : c + 2^w*d < 2^(2*w) := by rw [h2]; nlinarith
    have hm : 2^w-1 < 2^(2*w) := by
      rw [h2]; have := Nat.le_mul_of_pos_right (2^w) pw; omega
    have low : ∀ a < 2^w, a &&& (2^w-1) = a := fun a ha => by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha]
    have e1 : x &&& comb w (K+1) = c + 2^(2*w)*(y &&& comb w K) := by
      conv_lhs => rw [hx]
      rw [comb, land_split hcd hm, Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    have e2 : x >>> w &&& comb w (K+1) = d + 2^(2*w)*(y >>> w &&& comb w K) := by
      have : x >>> w = (d + 2^w*(y % 2^w)) + 2^(2*w)*(y >>> w) := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, h2]
        have h1 := Nat.mod_add_div (x/2^w) (2^w)
        have h3 := Nat.mod_add_div y (2^w)
        have : 2^w * 2^w * (y/2^w) = 2^w*(2^w*(y/2^w)) := by ring
        rw [this, add_assoc, ← Nat.mul_add, h3, h1]
      have hy : d + 2^w*(y % 2^w) < 2^(2*w) := by
        rw [h2]; nlinarith [Nat.mod_lt y pw]
      rw [this, comb, land_split hy hm, Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
    have he : fold w (comb w (K+1)) x = (c+d) + 2^(2*w)*fold w (comb w K) y := by
      change (x &&& comb w (K+1)) + (x >>> w &&& comb w (K+1)) = _
      rw [e1, e2]
      change _ = c + d + 2^(2*w)*((y &&& comb w K) + (y >>> w &&& comb w K))
      ring
    have hs : c+d < 2^(2*w) := by
      have : 2 ≤ 2^w := by simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) hw
      rw [h2]; nlinarith
    rw [pieces_succ, he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hs, zero_add, ih,
      show 2*(K+1) = 2*K+1+1 by ring, pieces_succ, pieces_succ, add_assoc]

lemma pieces_mod (K w x : ℕ) (hx : x < 2^(w*K)) : x ≡ pieces K w x [MOD 2^w-1] := by
  induction K generalizing x with
  | zero => simp at hx; simp [hx, pieces, Nat.ModEq]
  | succ K ih =>
    rw [pieces_succ]
    have hy : x/2^w < 2^(w*K) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]; simpa [mul_add] using hx
    have h1 : 2^w ≡ 1 [MOD 2^w-1] := by
      have := Nat.add_modEq_right (n := 2^w-1) (a := 1)
      rwa [Nat.add_sub_of_le (Nat.one_le_two_pow)] at this
    conv_lhs => rw [← Nat.mod_add_div x (2^w)]
    refine Nat.ModEq.add_left _ (((h1.mul_right _).trans ?_).trans (ih _ hy))
    rw [one_mul]

/-- Number of ones among the first 2048 digits. -/
def ones (x : ℕ) : ℕ :=
  Nat.mod (fold 8 (comb 8 128) (fold 4 (comb 4 256) (fold 2 (comb 2 512) (fold 1 (comb 1 1024) x)))) 65535

lemma comb_lt {w : ℕ} (hw : 0 < w) (K : ℕ) : comb w K * 2 < 2^(2*w*K) := by
  induction K with
  | zero => simp [comb]
  | succ K ih =>
    have pw : 2 ≤ 2^w := by simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) hw
    have h2 : 2^(2*w) = 2^w*2^w := by rw [two_mul, pow_add]
    have h3 : 2^(2*w*(K+1)) = 2^(2*w)*2^(2*w*K) := by rw [← pow_add]; ring_nf
    have h4 := Nat.mul_le_mul_left (2^(2*w)) (Nat.succ_le_of_lt ih)
    have h5 : 2*2^w ≤ 2^(2*w) := by rw [h2]; exact Nat.mul_le_mul_right _ pw
    have h6 : (2^w-1 + 2^(2*w)*comb w K)*2 = 2*2^w - 2 + 2^(2*w)*(comb w K*2) := by
      rw [add_mul, mul_assoc]; omega
    rw [comb, h3, h6]
    rw [Nat.succ_eq_add_one, mul_add, mul_one] at h4
    omega

lemma fold_lt {w : ℕ} (hw : 0 < w) (K x : ℕ) : fold w (comb w K) x < 2^(2*w*K) := by
  have h1 : x &&& comb w K ≤ comb w K := Nat.and_le_right
  have h2 : x >>> w &&& comb w K ≤ comb w K := Nat.and_le_right
  have h3 := comb_lt hw K
  change (x &&& comb w K) + (x >>> w &&& comb w K) < _
  omega

lemma pieces_one (K x : ℕ) : pieces K 1 x = #((range K).filter fun i => x.testBit i) := by
  rw [card_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [one_mul, pow_one, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x/2^i) with h | h <;> simp [h]

theorem ones_eq (x : ℕ) : ones x = #((range 2048).filter fun i => x.testBit i) := by
  have h1 := pieces_fold (w := 1) (by decide) 1024 x
  have h2 := pieces_fold (w := 2) (by decide) 512 (fold 1 (comb 1 1024) x)
  have h3 := pieces_fold (w := 4) (by decide) 256 (fold 2 (comb 2 512) (fold 1 (comb 1 1024) x))
  have h4 := pieces_fold (w := 8) (by decide) 128 (fold 4 (comb 4 256) (fold 2 (comb 2 512) (fold 1 (comb 1 1024) x)))
  have h5 := pieces_mod 128 16 _ (fold_lt (w := 8) (by decide) 128 (fold 4 (comb 4 256) (fold 2 (comb 2 512) (fold 1 (comb 1 1024) x))))
  have h6 : pieces 2048 1 x ≤ 2048 := by
    rw [pieces_one]; exact (card_filter_le _ _).trans_eq (card_range _)
  rw [← pieces_one 2048]
  unfold ones
  generalize fold 8 (comb 8 128) (fold 4 (comb 4 256) (fold 2 (comb 2 512) (fold 1 (comb 1 1024) x))) = X at *
  have h7 : pieces 128 16 X = pieces 2048 1 x := h4.trans (h3.trans (h2.trans h1))
  rw [h7] at h5
  rw [show 2^16-1 = 65535 by norm_num] at h5
  have h8 : X % 65535 = pieces 2048 1 x % 65535 := h5
  exact h8.trans (Nat.mod_eq_of_lt (by omega))

/-! ## The counter -/

/-- The graph in which j < i is a neighbour of i when digit j of r i is one. -/
def lower (r : ℕ → ℕ) : SimpleGraph ℕ where
  Adj i j := (j < i ∧ (r i).testBit j) ∨ (i < j ∧ (r j).testBit i)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> exact lt_irrefl _ h.1⟩

instance (r : ℕ → ℕ) : DecidableRel (lower r).Adj := fun i j =>
  inferInstanceAs (Decidable ((j < i ∧ (r i).testBit j) ∨ (i < j ∧ (r j).testBit i)))

/-- The set with the given binary digits. -/
def bits (s : ℕ) : Finset ℕ := (range s).filter fun i => s.testBit i

lemma mem_bits {s i : ℕ} : i ∈ bits s ↔ s.testBit i := by
  simp only [bits, mem_filter, mem_range, and_iff_right_iff_imp]
  exact fun h => Nat.lt_two_pow_self.trans_le (Nat.ge_two_pow_of_testBit h)

lemma card_bits {s : ℕ} (h : s < 2^2048) : #(bits s) = ones s := by
  rw [ones_eq]
  refine congrArg card ?_
  ext i
  simp only [mem_bits, mem_filter, mem_range, iff_and_self]
  intro hi
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ((Nat.ge_two_pow_of_testBit hi).trans_lt h)

/-- Count the cliques inside s < 2^k. The vertices below m are pairwise adjacent, and M = 2^m. -/
def count (r : ℕ → ℕ) (M : ℕ) : ℕ → ℕ → ℕ := fun k =>
  Nat.rec (fun _ => 1) (fun _ next s => bif Nat.blt s M then Nat.pow 2 (ones s) else
    force (Nat.log2 s) fun v => force (Nat.sub s (Nat.pow 2 v)) fun u =>
      Nat.add (next u) (force (Nat.land u (r v)) next)) k

lemma count_succ (r : ℕ → ℕ) (M k s : ℕ) : count r M (k+1) s = if s < M then 2^ones s else
    count r M k (s - 2^s.log2) + count r M k ((s - 2^s.log2) &&& r s.log2) := by
  change (bif Nat.blt s M then Nat.pow 2 (ones s) else
    force (Nat.log2 s) fun v => force (Nat.sub s (Nat.pow 2 v)) fun u =>
      Nat.add (count r M k u) (force (Nat.land u (r v)) (count r M k))) = _
  simp only [force_eq]
  by_cases h : s < M
  · rw [if_pos h, show Nat.blt s M = true from by simpa using h]; rfl
  · have hb : Nat.blt s M = false := by rw [Bool.eq_false_iff]; simpa using h
    rw [if_neg h, hb, cond_false]
    rfl

theorem count_eq {r : ℕ → ℕ} {m : ℕ} (hm : m ≤ 2048) (core : ∀ i < m, ∀ j < i, (r i).testBit j)
    (k s : ℕ) (hs : s < 2^k) : count r (2^m) k s = cl (lower r) (bits s) := by
  induction k generalizing s with
  | zero =>
    obtain rfl : s = 0 := by simpa using hs
    simp [count, bits, cl_empty]
  | succ k ih =>
    rw [count_succ]
    split_ifs with h
    · have hc : (lower r).IsClique (bits s : Set ℕ) := by
        intro i hi j hj hne
        have small : ∀ i ∈ bits s, i < m := fun i hi =>
          (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ((Nat.ge_two_pow_of_testBit (mem_bits.mp hi)).trans_lt h)
        rcases lt_or_gt_of_ne hne with hl | hl
        · exact .inr ⟨hl, core j (small j hj) i hl⟩
        · exact .inl ⟨hl, core i (small i hi) j hl⟩
      rw [cl_complete hc, card_bits (h.trans_le (Nat.pow_le_pow_right (by decide) hm))]
    · have h0 : s ≠ 0 := by rintro rfl; exact h (Nat.two_pow_pos _)
      set v := s.log2
      have h1 : 2^v ≤ s := Nat.log2_self_le h0
      have h2 : s < 2^(v+1) := Nat.lt_log2_self
      have hv : v ≤ k := by
        by_contra hv
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k+1 ≤ v by omega)
        omega
      set u := s - 2^v
      have hu : u < 2^v := by rw [pow_succ] at h2; omega
      have huk : u < 2^k := hu.trans_le (Nat.pow_le_pow_right (by decide) hv)
      have hsu : s = 2^v + u := by omega
      have test (i : ℕ) : s.testBit i = true ↔ i = v ∨ u.testBit i = true := by
        rcases lt_trichotomy i v with hi | rfl | hi
        · rw [hsu, Nat.testBit_two_pow_add_gt hi]; simp [hi.ne]
        · rw [hsu, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hu]; simp
        · have a1 : s.testBit i = false := Nat.testBit_lt_two_pow (h2.trans_le (Nat.pow_le_pow_right (by decide) hi))
          have a2 : u.testBit i = false := Nat.testBit_lt_two_pow (hu.trans_le (Nat.pow_le_pow_right (by decide) hi.le))
          simp [a1, a2, hi.ne']
      have e1 : bits s = insert v (bits u) := by ext i; rw [mem_insert, mem_bits, mem_bits, test]
      have hn : v ∉ bits u := by rw [mem_bits, Nat.testBit_lt_two_pow hu]; simp
      have e2 : (bits u).filter ((lower r).Adj v) = bits (u &&& r v) := by
        ext i
        rw [mem_filter, mem_bits, mem_bits, Nat.testBit_and, Bool.and_eq_true]
        refine and_congr_right fun hi => ⟨?_, fun h => .inl ⟨?_, h⟩⟩
        · rintro (h | h)
          · exact h.2
          · have := (Nat.ge_two_pow_of_testBit hi).trans_lt hu
            have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp this
            omega
        · exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ((Nat.ge_two_pow_of_testBit hi).trans_lt hu)
      rw [ih _ huk, ih _ (Nat.and_le_left.trans_lt huk), e1, cl_insert hn]
      congr 2
      rw [← e2]
      congr

lemma cl_step {r : ℕ → ℕ} {m : ℕ} (hm : m ≤ 2048) (core : ∀ i < m, ∀ j < i, (r i).testBit j) (v : ℕ) :
    cl (lower r) (range (v+1)) = cl (lower r) (range v) + count r (2^m) v ((2^v-1) &&& r v) := by
  have e : (range v).filter ((lower r).Adj v) = bits ((2^v-1) &&& r v) := by
    ext i
    rw [mem_filter, mem_bits, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq,
      mem_range]
    refine and_congr_right fun hi => ⟨?_, fun h => .inl ⟨hi, h⟩⟩
    rintro (h | h)
    · exact h.2
    · omega
  rw [count_eq hm core v _ (Nat.and_le_left.trans_lt (Nat.sub_lt (Nat.two_pow_pos _) one_pos)),
    range_add_one, cl_insert (by simp), ← e]
  congr

end CliqueMore
