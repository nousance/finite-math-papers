module

public import Review.BinaryProductProof.GrowTests
public import Review.BinaryProductProof.GrowBank

@[expose] public section

/-! # Digits and the sums of the certificate -/

noncomputable section
namespace SignProjection.Grow.Six

open Finset Spanning
open scoped Classical

/-! ## Digits -/

theorem digits_lt {B : ℕ} {f : ℕ → ℕ} (N : ℕ) (hf : ∀ i < N, f i < B) : ∑ i ∈ range N, f i * B^i < B^N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, pow_succ]
    have h1 := ih fun i hi => hf i (hi.trans (Nat.lt_succ_self N))
    have h2 : f N + 1 ≤ B := hf N (Nat.lt_succ_self N)
    calc _ < B^N + f N * B^N := by omega
      _ = (f N + 1) * B^N := by ring
      _ ≤ B * B^N := Nat.mul_le_mul_right _ h2
      _ = B^N * B := mul_comm _ _

theorem digits_eq {B : ℕ} {f g : ℕ → ℕ} (N : ℕ) (hf : ∀ i < N, f i < B) (hg : ∀ i < N, g i < B)
    (h : ∑ i ∈ range N, f i * B^i = ∑ i ∈ range N, g i * B^i) : ∀ i < N, f i = g i := by
  induction N with
  | zero => exact fun i hi => absurd hi (Nat.not_lt_zero i)
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ] at h
    have lt : ∀ i < N, i < N+1 := fun i hi => hi.trans (Nat.lt_succ_self N)
    have h1 := digits_lt N fun i hi => hf i (lt i hi)
    have h2 := digits_lt N fun i hi => hg i (lt i hi)
    have pos : 0 < B^N := by omega
    have top : f N = g N := by
      have a := congrArg (· / B^N) h
      simp only [Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, zero_add] at a
      exact a
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih (fun i hi => hf i (lt i hi)) (fun i hi => hg i (lt i hi)) (by rw [top] at h; omega) i hi
    · exact top

theorem pack_eq (s : ℕ) (l : List ℕ) (N : ℕ) (hN : l.length ≤ N) :
    pack s l = ∑ i ∈ range N, l.getD i 0 * (2^s)^i := by
  induction l generalizing N with
  | nil => rw [sum_eq_zero fun i _ => by simp]; rfl
  | cons a l ih =>
    obtain ⟨N, rfl⟩ : ∃ M, N = M+1 := ⟨N-1, by simp at hN; omega⟩
    have e : pack s (a::l) = a + (pack s l) <<< s := rfl
    rw [e, Nat.shiftLeft_eq, ih N (by simpa using hN), sum_range_succ', sum_mul, add_comm]
    congr 1
    · exact sum_congr rfl fun i _ => by rw [List.getD_cons_succ, pow_succ]; ring
    · simp

theorem packTimes_eq (s n : ℕ) (l : List ℕ) (N : ℕ) (hN : l.length ≤ N) :
    packTimes s n l = ∑ i ∈ range N, (n+i) * l.getD i 0 * (2^s)^i := by
  induction l generalizing N n with
  | nil => rw [sum_eq_zero fun i _ => by simp]; rfl
  | cons a l ih =>
    obtain ⟨N, rfl⟩ : ∃ M, N = M+1 := ⟨N-1, by simp at hN; omega⟩
    have e : packTimes s n (a::l) = n * a + (packTimes s (n+1) l) <<< s := rfl
    rw [e, Nat.shiftLeft_eq, ih (n+1) N (by simpa using hN), sum_range_succ', sum_mul, add_comm]
    congr 1
    · exact sum_congr rfl fun i _ => by rw [List.getD_cons_succ, pow_succ]; ring
    · simp

theorem bounded_get {s : ℕ} {l : List ℕ} (h : bounded s l = true) (i : ℕ) : l.getD i 0 < 2^s := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    have e : bounded s (a::l) = (Nat.blt a (Nat.shiftLeft 1 s) && bounded s l) := rfl
    rw [e, Bool.and_eq_true, Nat.blt_eq, show Nat.shiftLeft 1 s = 2^s from Nat.one_shiftLeft s] at h
    cases i with
    | zero => exact h.1
    | succ i => rw [List.getD_cons_succ]; exact ih h.2 i

/-! ## The tree of sums -/

theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by cases x <;> rfl

def Bank.Shape : ℕ → Bank → Prop
  | 0, .leaf _ => True
  | k+1, .node a b => a.Shape k ∧ b.Shape k
  | _, _ => False

theorem put_spec (k i v : ℕ) {t : Bank} (ht : t.Shape k) : ∃ t' : Bank, t'.Shape k ∧ (∀ f, put k i v t f = f t') ∧
    ∀ j, look k j t' = look k j t + if (∀ m < k, i.testBit m = j.testBit m) then v else 0 := by
  induction k generalizing t with
  | zero => cases t with
    | leaf n => exact ⟨.leaf (n+v), trivial, fun f => by
        change force (n+v) (fun n => f (.leaf n)) = _
        rw [force_eq], fun j => by simp [look]⟩
    | node a b => exact ht.elim
  | succ k ih => cases t with
    | leaf n => exact ht.elim
    | node a b =>
      have lk : ∀ j (a b : Bank), look (k+1) j (.node a b) = cond (has j k) (look k j b) (look k j a) := fun _ _ _ => rfl
      have pt : ∀ f, put (k+1) i v (.node a b) f =
        cond (has i k) (put k i v b fun b => f (.node a b)) (put k i v a fun a => f (.node a b)) := fun _ => rfl
      have split : ∀ j : ℕ, (∀ m < k+1, i.testBit m = j.testBit m) ↔ i.testBit k = j.testBit k ∧ ∀ m < k, i.testBit m = j.testBit m :=
        fun j => ⟨fun h => ⟨h k (Nat.lt_succ_self k), fun m hm => h m (hm.trans (Nat.lt_succ_self k))⟩, fun h m hm =>
          (Nat.lt_succ_iff_lt_or_eq.mp hm).elim (h.2 m) fun e => e ▸ h.1⟩
      cases c : i.testBit k
      · obtain ⟨a', s, h1, h2⟩ := ih ht.1
        refine ⟨.node a' b, ⟨s, ht.2⟩, fun f => by rw [pt, has_eq, c, Bool.cond_false, h1], fun j => ?_⟩
        rw [lk, lk, has_eq]
        simp only [split, c]
        cases d : j.testBit k
        · simp [h2]
        · simp
      · obtain ⟨b', s, h1, h2⟩ := ih ht.2
        refine ⟨.node a b', ⟨ht.1, s⟩, fun f => by rw [pt, has_eq, c, Bool.cond_true, h1], fun j => ?_⟩
        rw [lk, lk, has_eq]
        simp only [split, c]
        cases d : j.testBit k
        · simp
        · simp [h2]

theorem target_lt (v : ℕ) : target v < 2048 := by
  change v &&& 2047 < 2048
  exact lt_of_le_of_lt Nat.and_le_right (by norm_num)

theorem same_index {i j : ℕ} (hi : i < 2048) (hj : j < 2048) : (∀ m < 11, i.testBit m = j.testBit m) ↔ i = j := by
  constructor
  · intro h
    refine Nat.eq_of_testBit_eq fun m => ?_
    by_cases hm : m < 11
    · exact h m hm
    · have big : 2048 ≤ 2^m := (show 2048 = 2^11 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (not_lt.mp hm)
      rw [Nat.testBit_lt_two_pow (hi.trans_le big), Nat.testBit_lt_two_pow (hj.trans_le big)]
  · rintro rfl _ _; rfl

theorem putAll_spec (v : ℕ) (l : List ℕ) {t : Bank} (ht : t.Shape 11) : ∃ t' : Bank, t'.Shape 11 ∧ (∀ f, putAll v l t f = f t') ∧
    ∀ j < 2048, look 11 j t' = look 11 j t + (l.map fun m => if target m = j then v else 0).sum := by
  induction l generalizing t with
  | nil => exact ⟨t, ht, fun _ => rfl, fun j _ => by simp⟩
  | cons m l ih =>
    obtain ⟨t1, s1, h1, h1'⟩ := put_spec 11 (target m) v ht
    obtain ⟨t2, s2, h2, h2'⟩ := ih s1
    refine ⟨t2, s2, fun f => ?_, fun j hj => ?_⟩
    · change put 11 (target m) v t (fun t => putAll v l t f) = _
      rw [h1, h2]
    · rw [h2' j hj, h1', List.map_cons, List.sum_cons, add_assoc]
      congr 2
      exact if_congr (same_index (target_lt m) hj) rfl rfl

/-- What representative `r` sends to number `j`. -/
def sent (r : Rep) (j : ℕ) : ℕ := (r.moves.map fun m => if target m = j then pack 64 r.row else 0).sum

theorem gather_spec (l : List Rep) {t : Bank} (ht : t.Shape 11) : ∃ t' : Bank, t'.Shape 11 ∧ (∀ f, gather l t f = f t') ∧
    ∀ j < 2048, look 11 j t' = look 11 j t + (l.map fun r => sent r j).sum := by
  induction l generalizing t with
  | nil => exact ⟨t, ht, fun _ => rfl, fun j _ => by simp⟩
  | cons r l ih =>
    obtain ⟨t1, s1, h1, h1'⟩ := putAll_spec (pack 64 r.row) r.moves ht
    obtain ⟨t2, s2, h2, h2'⟩ := ih s1
    refine ⟨t2, s2, fun f => ?_, fun j hj => ?_⟩
    · change force (pack 64 r.row) (fun v => putAll v r.moves t fun t => gather l t f) = _
      rw [force_eq, h1, h2]
    · rw [h2' j hj, h1' j hj, List.map_cons, List.sum_cons, add_assoc]; rfl

theorem blank_spec (k : ℕ) : (blank k).Shape k ∧ ∀ j, look k j (blank k) = 0 := by
  induction k with
  | zero => exact ⟨trivial, fun _ => rfl⟩
  | succ k ih =>
    refine ⟨⟨ih.1, ih.1⟩, fun j => ?_⟩
    change cond (has j k) (look k j (blank k)) (look k j (blank k)) = 0
    rw [ih.2]; cases has j k <;> rfl

theorem balanced_get {t : Bank} {l : List Rep} {i : ℕ} (h : balanced t l i = true) (n : ℕ) (hn : n < l.length) :
    balance t (i+n) l[n] = true := by
  induction l generalizing i n with
  | nil => exact absurd hn (by simp)
  | cons r l ih =>
    have e : balanced t (r::l) i = (balance t i r && balanced t l i.succ) := rfl
    rw [e, Bool.and_eq_true] at h
    cases n with
    | zero => exact h.1
    | succ n =>
      have := ih h.2 n (by simpa using hn)
      rwa [show i.succ+n = i+(n+1) by omega] at this

theorem list_sum {α M : Type*} [AddCommMonoid M] (l : List α) (F : α → M) (d : α) :
    (l.map F).sum = ∑ n ∈ range l.length, F (l.getD n d) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, sum_range_succ', add_comm]
    rfl

theorem nat_ops : (∀ a b, Nat.add a b = a + b) ∧ (∀ a b, Nat.mul a b = a * b) ∧ (∀ a b, Nat.sub a b = a - b) ∧
    ∀ a b, Nat.shiftLeft a b = a * 2^b :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun a b => Nat.shiftLeft_eq a b⟩

theorem left_digits (s : ℕ) (l : List ℕ) (N : ℕ) (hN : l.length ≤ N) :
    packTimes s 0 l + packTimes s 0 l * 2^s =
      (∑ a ∈ range N, ((a+1) * l.getD (a+1) 0 + a * l.getD a 0) * (2^s)^a) * 2^s := by
  have shift : packTimes s 0 l = (∑ a ∈ range N, (a+1) * l.getD (a+1) 0 * (2^s)^a) * 2^s := by
    rw [packTimes_eq s 0 l (N+1) (by omega), sum_range_succ', sum_mul, zero_add, zero_mul, zero_mul, add_zero]
    exact sum_congr rfl fun a _ => by rw [pow_succ]; ring
  conv_lhs => lhs; rw [shift]
  rw [packTimes_eq s 0 l N hN, ← add_mul, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun a _ => by rw [zero_add]; ring

theorem right_digits (s c : ℕ) (l : List ℕ) (N : ℕ) (hN : l.length ≤ N) (I : ℕ → ℕ) :
    c * pack s l + ∑ a ∈ range N, I a * (2^s)^a = ∑ a ∈ range N, (c * l.getD a 0 + I a) * (2^s)^a := by
  rw [pack_eq s l N hN, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => by ring

/-- One balance, digit by digit. -/
theorem balance_digits {t : Bank} {i : ℕ} {r : Rep} (h : balance t i r = true) {I : ℕ → ℕ} (hI : ∀ a, I a < 2^60)
    (I0 : ∀ a, 33 ≤ a → I a = 0) (look_eq : look 11 i t = ∑ a ∈ range 34, I a * (2^64)^a) :
    r.row.getD 0 0 = (if i = 0 then 1 else 0) ∧ (∀ a, r.row.getD a 0 < 2^40) ∧ (∀ a, 33 ≤ a → r.row.getD a 0 = 0) ∧
      r.moves.length ≤ 32 ∧
      ∀ a, (a+1) * r.row.getD (a+1) 0 + a * r.row.getD a 0 = (32 - r.moves.length) * r.row.getD a 0 + I a := by
  simp only [balance, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have small := bounded_get h3
  have zero : ∀ a, 33 ≤ a → r.row.getD a 0 = 0 := fun a ha => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (h4.trans ha)]; rfl
  refine ⟨?_, small, zero, h5, fun a => ?_⟩
  · rw [show r.row.getD 0 0 = r.row.headD 0 by cases r.row <;> rfl, h2]
    by_cases e : i = 0
    · subst e; rfl
    · rw [ite_eq_right e, show Nat.beq i 0 = false from Bool.eq_false_iff.mpr fun h => e (Nat.beq_eq ▸ h)]; rfl
  · by_cases ha : a < 34
    · have key : ∑ a ∈ range 34, ((a+1) * r.row.getD (a+1) 0 + a * r.row.getD a 0) * (2^64)^a =
          ∑ a ∈ range 34, ((32 - r.moves.length) * r.row.getD a 0 + I a) * (2^64)^a := by
        obtain ⟨o1, o2, o3, o4⟩ := nat_ops
        rw [o1, o1, o2, o3, o4, o4, left_digits 64 r.row 34 (by omega), look_eq, right_digits 64 _ r.row 34 (by omega)] at h1
        exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos 64) h1
      refine digits_eq 34 (fun a ha => ?_) (fun a ha => ?_) key a ha
      · have s1 := small (a+1)
        have s2 := small a
        have b1 : (a+1) * r.row.getD (a+1) 0 ≤ 34 * 2^40 := Nat.mul_le_mul (by omega) s1.le
        have b2 : a * r.row.getD a 0 ≤ 34 * 2^40 := Nat.mul_le_mul (by omega) s2.le
        calc _ ≤ 34 * 2^40 + 34 * 2^40 := Nat.add_le_add b1 b2
          _ < 2^64 := by norm_num
      · have s2 := small a
        have b2 : (32 - r.moves.length) * r.row.getD a 0 ≤ 32 * 2^40 := Nat.mul_le_mul (by omega) s2.le
        calc _ < 32 * 2^40 + 2^60 := Nat.add_lt_add_of_le_of_lt b2 (hI a)
          _ < 2^64 := by norm_num
    · rw [zero (a+1) (by omega), zero a (by omega), I0 a (by omega)]; simp

end SignProjection.Grow.Six
