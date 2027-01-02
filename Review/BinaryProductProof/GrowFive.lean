module

public import Review.BinaryProductProof.GrowSix
public import Review.BinaryProductProof.GrowJoint
public import Review.BinaryProductProof.SpanningInformation

@[expose] public section

/-! # The tables `J_5` and `C_5` -/

noncomputable section
namespace SignProjection.Grow.Six

open Finset Spanning
open scoped Classical Nat

/-! ## Sums of products of rows -/

theorem digits_pairs {B N : ℕ} {f g : ℕ → ℕ → ℕ} (M : ℕ) (hf : ∀ a < M, ∀ t < N, f a t < B) (hg : ∀ a < M, ∀ t < N, g a t < B)
    (h : ∑ a ∈ range M, (∑ t ∈ range N, f a t * B^t) * (B^N)^a = ∑ a ∈ range M, (∑ t ∈ range N, g a t * B^t) * (B^N)^a) :
    ∀ a < M, ∀ t < N, f a t = g a t := fun a ha =>
  digits_eq N (hf a ha) (hg a ha)
    (digits_eq M (fun a ha => digits_lt N (hf a ha)) (fun a ha => digits_lt N (hg a ha)) h a ha)

def pairSum (q a t : ℕ) (l : List Rep) : ℕ :=
  (l.map fun r => if r.col.length + 5 = q then r.row.getD a 0 * r.col.getD t 0 else 0).sum

/-- `23040 J / a!`. -/
def part (e : ℕ × ℕ × ℕ × ℕ) : ℕ := 23040 * e.2.2.2 / factorials e.1

def cellSum (q a t : ℕ) (T : List (ℕ × ℕ × ℕ × ℕ)) : ℕ :=
  (T.map fun e => if e.2.2.1 = q ∧ e.1 = a ∧ e.2.1 = t+6 then part e else 0).sum

theorem beq_cond {α : Type*} (a b : ℕ) (x y : α) : cond (Nat.beq a b) x y = if a = b then x else y := by
  by_cases h : a = b
  · rw [ite_eq_left h, show Nat.beq a b = true from Nat.beq_eq ▸ h]; rfl
  · rw [ite_eq_right h, show Nat.beq a b = false from Bool.eq_false_iff.mpr fun e => h (Nat.beq_eq ▸ e)]; rfl

theorem joint_spec (q : ℕ) (l : List Rep) (s : ℕ) (f : ℕ → Bool) : joint q l s f =
    f (s + (l.map fun r => if r.col.length + 5 = q then pack 4320 r.row * pack 160 r.col else 0).sum) := by
  induction l generalizing s with
  | nil => rfl
  | cons r l ih =>
    change cond (Nat.beq (r.col.length + 5) q) (force (s + pack 4320 r.row * pack 160 r.col) fun s => joint q l s f) (joint q l s f) = _
    rw [beq_cond, force_eq, ih, ih, List.map_cons, List.sum_cons]
    split_ifs
    · rw [add_assoc]
    · rw [zero_add]

theorem entries_spec (q : ℕ) (T : List (ℕ × ℕ × ℕ × ℕ)) (s : ℕ) (f : ℕ → Bool) : entries q T s f =
    f (s + (T.map fun e => if e.2.2.1 = q then part e * 2^(4320 * e.1 + 160 * (e.2.1 - 6)) else 0).sum) := by
  induction T generalizing s with
  | nil => rfl
  | cons e T ih =>
    change cond (Nat.beq e.2.2.1 q) (force (s + Nat.shiftLeft (part e) (4320 * e.1 + 160 * (e.2.1 - 6))) fun s => entries q T s f)
      (entries q T s f) = _
    rw [beq_cond, force_eq, ih, ih, List.map_cons, List.sum_cons, nat_ops.2.2.2]
    split_ifs
    · rw [add_assoc]
    · rw [zero_add]

theorem joint_digits (u N M q : ℕ) (l : List Rep) (h1 : ∀ r ∈ l, r.row.length ≤ M) (h2 : ∀ r ∈ l, r.col.length ≤ N) :
    (l.map fun r => if r.col.length + 5 = q then pack (u*N) r.row * pack u r.col else 0).sum =
      ∑ a ∈ range M, (∑ t ∈ range N, pairSum q a t l * (2^u)^t) * ((2^u)^N)^a := by
  induction l with
  | nil => simp [pairSum]
  | cons r l ih =>
    rw [List.forall_mem_cons] at h1 h2
    rw [List.map_cons, List.sum_cons, ih h1.2 h2.2]
    have e : ∀ a t, pairSum q a t (r::l) = (if r.col.length + 5 = q then r.row.getD a 0 * r.col.getD t 0 else 0) + pairSum q a t l :=
      fun a t => by rw [pairSum, List.map_cons, List.sum_cons]; rfl
    simp only [e, add_mul, sum_add_distrib]
    congr 1
    split_ifs
    · rw [pack_eq (u*N) r.row M h1.1, pack_eq u r.col N h2.1, sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [pow_mul, mul_sum, sum_mul]
      exact sum_congr rfl fun t _ => by ring
    · simp

theorem entries_digits (u N M q : ℕ) (T : List (ℕ × ℕ × ℕ × ℕ)) (h : ∀ e ∈ T, e.1 < M ∧ 6 ≤ e.2.1 ∧ e.2.1 < N+6) :
    (T.map fun e => if e.2.2.1 = q then part e * 2^(u*N * e.1 + u * (e.2.1 - 6)) else 0).sum =
      ∑ a ∈ range M, (∑ t ∈ range N, cellSum q a t T * (2^u)^t) * ((2^u)^N)^a := by
  induction T with
  | nil => simp [cellSum]
  | cons e T ih =>
    rw [List.forall_mem_cons] at h
    rw [List.map_cons, List.sum_cons, ih h.2]
    have c : ∀ a t, cellSum q a t (e::T) = (if e.2.2.1 = q ∧ e.1 = a ∧ e.2.1 = t+6 then part e else 0) + cellSum q a t T :=
      fun a t => by rw [cellSum, List.map_cons, List.sum_cons]; rfl
    simp only [c, add_mul, sum_add_distrib]
    congr 1
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := h
    by_cases hq : e.2.2.1 = q
    · rw [ite_eq_left hq, sum_eq_single e.1, sum_eq_single (e.2.1 - 6)]
      · rw [ite_eq_left ⟨hq, rfl, by omega⟩, pow_add, pow_mul, pow_mul, pow_mul]; ring
      · intro t _ ne; rw [ite_eq_right (fun h => ne (by omega)), zero_mul]
      · exact fun h => (h (mem_range.mpr (by omega))).elim
      · intro a _ ne
        rw [sum_eq_zero fun t _ => by rw [ite_eq_right fun h => ne h.2.1.symm, zero_mul], zero_mul]
      · exact fun h => (h (mem_range.mpr h1)).elim
    · rw [ite_eq_right hq]
      refine (sum_eq_zero fun a _ => ?_).symm
      rw [sum_eq_zero fun t _ => by rw [ite_eq_right fun h => hq h.1, zero_mul], zero_mul]

/-! ## The checks -/

theorem factorials_eq (n : ℕ) : factorials n = n ! := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]; rfl

theorem entriesOk_get {T : List (ℕ × ℕ × ℕ × ℕ)} (h : entriesOk T = true) : ∀ e ∈ T,
    part e * e.1 ! = 23040 * e.2.2.2 ∧ part e < 2^144 ∧ e.1 < 33 ∧ 6 ≤ e.2.1 ∧ e.2.1 < 33 ∧ e.2.2.1 < 33 := by
  induction T with
  | nil => simp
  | cons e T ih =>
    have c : entriesOk (e::T) = (Nat.beq (Nat.mul (part e) (factorials e.1)) (Nat.mul 23040 e.2.2.2) &&
      (Nat.blt (part e) (Nat.shiftLeft 1 144) && (Nat.blt e.1 33 && (Nat.ble 6 e.2.1 && (Nat.blt e.2.1 33 &&
        (Nat.blt e.2.2.1 33 && entriesOk T)))))) := rfl
    rw [c] at h
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    rw [List.forall_mem_cons]
    refine ⟨⟨by rw [← factorials_eq]; exact h1, ?_, h3, h4, h5, h6⟩, ih h7⟩
    rwa [show Nat.shiftLeft 1 144 = 2^144 from Nat.one_shiftLeft 144] at h2

theorem shortCols_get {l : List Rep} (h : shortCols l = true) : ∀ r ∈ l, (∀ t, r.col.getD t 0 < 2^100) ∧ r.col.length ≤ 27 := by
  induction l with
  | nil => simp
  | cons r l ih =>
    have c : shortCols (r::l) = (bounded 100 r.col && (Nat.ble r.col.length 27 && shortCols l)) := rfl
    rw [c, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
    rw [List.forall_mem_cons]
    exact ⟨⟨bounded_get h.1, h.2.1⟩, ih h.2.2⟩

theorem agreeFrom_get {n q : ℕ} (h : agreeFrom n q = true) : ∀ i < n, agree (q+i) = true := by
  induction n generalizing q with
  | zero => exact fun i hi => absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    rw [agreeFrom, Bool.and_eq_true] at h
    intro i hi
    cases i with
    | zero => exact h.1
    | succ i =>
      have := ih h.2 i (by omega)
      rwa [show q.succ+i = q+(i+1) by omega] at this

theorem agree_all {q : ℕ} (hq : q < 33) : agree q = true := by
  rcases (show q < 12 ∨ 12 ≤ q ∧ q < 20 ∨ 20 ≤ q by omega) with h | h | h
  · have := agreeFrom_get agree0 q h
    rwa [zero_add] at this
  · have := agreeFrom_get agree12 (q-12) (by omega)
    rwa [show 12+(q-12) = q by omega] at this
  · have := agreeFrom_get agree20 (q-20) (by omega)
    rwa [show 20+(q-20) = q by omega] at this

theorem mem_reps {r : Rep} (h : r ∈ reps) : ∃ n < 1547, r = R n := by
  obtain ⟨n, hn, e⟩ := List.mem_iff_getElem.mp h
  exact ⟨n, reps_length ▸ hn, by rw [R_eq (reps_length ▸ hn), e]⟩

theorem list_sum_le {α : Type*} (l : List α) (F : α → ℕ) (B : ℕ) (h : ∀ v ∈ l, F v ≤ B) : (l.map F).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
    calc _ ≤ B + l.length * B := Nat.add_le_add h1 h2
      _ = (l.length+1) * B := by ring

theorem two_level (u N M : ℕ) (q : ℕ) (hu : ∀ a < M, ∀ t < N, pairSum q a t reps < 2^u)
    (hv : ∀ a < M, ∀ t < N, cellSum q a t jointTable < 2^u)
    (h1 : ∀ r ∈ reps, r.row.length ≤ M) (h2 : ∀ r ∈ reps, r.col.length ≤ N)
    (h3 : ∀ e ∈ jointTable, e.1 < M ∧ 6 ≤ e.2.1 ∧ e.2.1 < N+6)
    (h : (reps.map fun r => if r.col.length + 5 = q then pack (u*N) r.row * pack u r.col else 0).sum =
      (jointTable.map fun e => if e.2.2.1 = q then part e * 2^(u*N * e.1 + u * (e.2.1 - 6)) else 0).sum) :
    ∀ a < M, ∀ t < N, pairSum q a t reps = cellSum q a t jointTable := by
  rw [joint_digits u N M q reps h1 h2, entries_digits u N M q jointTable h3] at h
  exact digits_pairs M hu hv h

theorem table_length : jointTable.length = 567 := by decide +kernel

theorem sums_agree {q a t : ℕ} (hq : q < 33) (ha : a < 33) (ht : t < 27) : pairSum q a t reps = cellSum q a t jointTable := by
  have ok := entriesOk_get jointTable_ok
  have cols := shortCols_get cols_ok
  refine two_level 160 27 33 q (fun a _ t _ => ?_) (fun a _ t _ => ?_) (fun r hr => ?_) (fun r hr => (cols r hr).2)
    (fun e he => ⟨(ok e he).2.2.1, (ok e he).2.2.2.1, (ok e he).2.2.2.2.1⟩) ?_ a ha t ht
  · refine (list_sum_le _ _ (2^40 * 2^100) fun r hr => ?_).trans_lt ?_
    · split_ifs
      · obtain ⟨n, hn, rfl⟩ := mem_reps hr
        exact Nat.mul_le_mul ((plain hn).2.1 a).le ((cols _ hr).1 t).le
      · exact Nat.zero_le _
    · rw [reps_length]; norm_num
  · refine (list_sum_le _ _ (2^144) fun e he => ?_).trans_lt ?_
    · split_ifs
      · exact (ok e he).2.1.le
      · exact Nat.zero_le _
    · rw [table_length]; norm_num
  · obtain ⟨n, hn, rfl⟩ := mem_reps hr
    exact (plain hn).1
  · have := agree_all hq
    rw [agree, joint_spec, entries_spec, Nat.beq_eq, zero_add, zero_add] at this
    exact this

/-! ## The table `J_5` -/

def jointEntry (T : List (ℕ × ℕ × ℕ × ℕ)) (a b q : ℕ) : ℕ :=
  (T.map fun e => if e.1 = a ∧ e.2.1 = b ∧ e.2.2.1 = q then e.2.2.2 else 0).sum

theorem jointEntry_zero {T : List (ℕ × ℕ × ℕ × ℕ)} {a b q : ℕ} (h : ∀ e ∈ T, ¬ (e.1 = a ∧ e.2.1 = b ∧ e.2.2.1 = q)) :
    jointEntry T a b q = 0 := by
  rw [jointEntry, List.sum_eq_zero_iff]
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  rw [ite_eq_right (h e he)]

theorem cellSum_entry (q a t : ℕ) (T : List (ℕ × ℕ × ℕ × ℕ)) (h : ∀ e ∈ T, part e * e.1 ! = 23040 * e.2.2.2) :
    a ! * cellSum q a t T = 23040 * jointEntry T a (t+6) q := by
  induction T with
  | nil => simp [cellSum, jointEntry]
  | cons e T ih =>
    rw [List.forall_mem_cons] at h
    have c : cellSum q a t (e::T) = (if e.2.2.1 = q ∧ e.1 = a ∧ e.2.1 = t+6 then part e else 0) + cellSum q a t T := by
      rw [cellSum, List.map_cons, List.sum_cons]; rfl
    have d : jointEntry (e::T) a (t+6) q = (if e.1 = a ∧ e.2.1 = t+6 ∧ e.2.2.1 = q then e.2.2.2 else 0) + jointEntry T a (t+6) q := by
      rw [jointEntry, List.map_cons, List.sum_cons]; rfl
    rw [c, d, mul_add, mul_add, ih h.2]
    congr 1
    by_cases p : e.1 = a ∧ e.2.1 = t+6 ∧ e.2.2.1 = q
    · rw [ite_eq_left p, ite_eq_left ⟨p.2.2, p.1, p.2.1⟩, ← p.1, mul_comm, h.1]
    · rw [ite_eq_right p, ite_eq_right fun h => p ⟨h.2.1, h.2.2, h.1⟩, mul_zero, mul_zero]

theorem total_pairSum (q a t : ℕ) : total 6 a (columnWeight q t) = (pairSum q a t reps : ℚ) := by
  rw [total_eq a (columnWeight_invariant (by norm_num) q t), pairSum, list_sum _ _ ⟨0, 0, [], [], [], [], [], []⟩, reps_length,
    Nat.cast_sum]
  refine sum_congr rfl fun n hn => ?_
  have hn := mem_range.mp hn
  obtain ⟨b, k, S⟩ := sound hn
  have w := S.weight_eq q t
  rw [mask_eq hn] at w
  rw [show D n = pts (maskOf n) from rfl, w]
  change _ = ((if (R n).col.length + 5 = q then (R n).row.getD a 0 * (R n).col.getD t 0 else 0 : ℕ) : ℚ)
  rw [ℓ]
  split_ifs
  · push_cast; rfl
  · simp

/-- The enumerated table is the refinement at rank six. -/
theorem joint_table {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (q : ℕ) : J 5 a b q = jointEntry jointTable a b q := by
  have ok := entriesOk_get jointTable_ok
  rcases (show b < 6 ∨ ∃ t, b = t+6 from (lt_or_ge b 6).imp_right fun h => ⟨b-6, by omega⟩) with h | ⟨t, rfl⟩
  · rw [show (5 : ℕ) = 6-1 from rfl, few_columns (by norm_num) ha hb h q, jointEntry_zero]
    intro e he c
    have := (ok e he).2.2.2.1
    omega
  · have main := pivot_total (r := 6) (by norm_num) ha t q
    rw [total_pairSum, show 6-1 = 5 from rfl, show 6+t = t+6 from add_comm _ _] at main
    have whole : J 5 a (t+6) q * 23040 = a ! * pairSum q a t reps := by
      have f : (2^5 * 6 ! : ℚ) = 23040 := by norm_num [Nat.factorial]
      rw [f] at main
      exact_mod_cast main
    have fin : a ! * pairSum q a t reps = 23040 * jointEntry jointTable a (t+6) q := by
      by_cases c : q < 33 ∧ a < 33 ∧ t < 27
      · rw [sums_agree c.1 c.2.1 c.2.2, cellSum_entry q a t _ fun e he => (ok e he).1]
      · have z : pairSum q a t reps = 0 := by
          rw [pairSum, List.sum_eq_zero_iff]
          intro x hx
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
          have short := (shortCols_get cols_ok r hr).2
          obtain ⟨n, hn, rfl⟩ := mem_reps hr
          have long := (plain hn).1
          by_cases p : (R n).col.length + 5 = q
          · rw [ite_eq_left p]
            rcases (show 33 ≤ a ∨ 27 ≤ t by omega) with h | h
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (long.trans h)]; simp
            · rw [List.getD_eq_getElem?_getD (l := (R n).col), List.getElem?_eq_none (short.trans h)]; simp
          · rw [ite_eq_right p]
        rw [z, jointEntry_zero, mul_zero, mul_zero]
        intro e he p
        obtain ⟨-, -, h1, -, h3, h4⟩ := ok e he
        exact c ⟨by omega, by omega, by omega⟩
    omega

/-! ## The table `C_5` -/

def within' (T : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  T.all fun e => Nat.ble e.2.1 e.2.2.1 && Nat.ble e.2.2.1 (2^(e.1-1))

theorem joint_within : within' jointTable = true := by decide +kernel

def rowOf (a : ℕ) (T : List (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ × ℕ) := T.filter fun e => Nat.beq e.1 a

def colSum (b : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | e::T => cond (Nat.beq e.2.1 b) (Nat.add e.2.2.2 (colSum b T)) (colSum b T)

theorem margin : ∀ i < 32, ∀ j < 32, i ≤ j → colSum (j+1) (rowOf (i+1) jointTable) = Tables.entry Tables.table5 i j := by
  decide +kernel

theorem colSum_eq (a b : ℕ) (T : List (ℕ × ℕ × ℕ × ℕ)) :
    colSum b (rowOf a T) = (T.map fun e => if e.1 = a ∧ e.2.1 = b then e.2.2.2 else 0).sum := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    rw [List.map_cons, List.sum_cons, ← ih, rowOf, List.filter_cons]
    by_cases h : e.1 = a
    · rw [ite_eq_left (show Nat.beq e.1 a = true from Nat.beq_eq ▸ h), colSum, beq_cond]
      by_cases h' : e.2.1 = b
      · rw [ite_eq_left h', ite_eq_left ⟨h, h'⟩]; rfl
      · rw [ite_eq_right h', ite_eq_right fun c => h' c.2, zero_add]; rfl
    · rw [ite_eq_right (show ¬ Nat.beq e.1 a = true from fun c => h (Nat.beq_eq ▸ c)), ite_eq_right fun c => h c.1, zero_add]; rfl

theorem margin_sum (T : List (ℕ × ℕ × ℕ × ℕ)) (a b : ℕ) (h : ∀ e ∈ T, e.2.1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 2^(e.1-1)) :
    ∑ q ∈ Icc b (2^(a-1)), jointEntry T a b q = (T.map fun e => if e.1 = a ∧ e.2.1 = b then e.2.2.2 else 0).sum := by
  induction T with
  | nil => simp [jointEntry]
  | cons e T ih =>
    rw [List.forall_mem_cons] at h
    have d : ∀ q, jointEntry (e::T) a b q = (if e.1 = a ∧ e.2.1 = b ∧ e.2.2.1 = q then e.2.2.2 else 0) + jointEntry T a b q :=
      fun q => by rw [jointEntry, List.map_cons, List.sum_cons]; rfl
    simp only [d, sum_add_distrib]
    rw [ih h.2, List.map_cons, List.sum_cons]
    congr 1
    by_cases p : e.1 = a ∧ e.2.1 = b
    · rw [ite_eq_left p, sum_eq_single e.2.2.1]
      · rw [ite_eq_left ⟨p.1, p.2, rfl⟩]
      · intro q _ ne; rw [ite_eq_right fun c => ne c.2.2.symm]
      · intro no
        refine (no (mem_Icc.mpr ?_)).elim
        rw [← p.1, ← p.2]
        exact h.1
    · rw [ite_eq_right p]
      exact sum_eq_zero fun q _ => ite_eq_right fun c => p ⟨c.1, c.2.1⟩

theorem entry_far {T : List (ℕ × ℕ × ℕ)} (h : (T.all fun t => Nat.blt t.2.1 32) = true) {i j : ℕ} (hij : 32 ≤ max i j) :
    Tables.entry T i j = 0 := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    rw [List.all_cons, Bool.and_eq_true, Nat.blt_eq] at h
    rw [Tables.entry, ite_eq_right (by omega), ih h.2]

/-- The table `C_5`. -/
theorem table_five (i j : ℕ) : basics 5 i j = Tables.entry Tables.table5 i j := by
  have half' : ∀ i j, i ≤ j → basics 5 i j = Tables.entry Tables.table5 i j := by
    intro i j hij
    have w : ∀ e ∈ jointTable, e.2.1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 2^(e.1-1) := fun e he => by
      have := List.all_eq_true.mp joint_within e he
      rwa [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at this
    rw [(refinement_symmetric 5 i j).2.1, sum_congr rfl fun q _ => joint_table (by omega) (by omega) q]
    have m := margin_sum jointTable (i+1) (j+1) w
    rw [Nat.add_sub_cancel] at m
    rw [m, ← colSum_eq]
    by_cases hj : j < 32
    · exact margin i (by omega) j hj hij
    · rw [entry_far (by decide +kernel) (by omega), colSum_eq, List.sum_eq_zero_iff]
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      have := (entriesOk_get jointTable_ok e he).2.2.2.2.1
      rw [ite_eq_right (by omega)]
  rcases le_total i j with h | h
  · exact half' i j h
  · have sym : ∀ T : List (ℕ × ℕ × ℕ), Tables.entry T i j = Tables.entry T j i := by
      intro T
      induction T with
      | nil => rfl
      | cons t T ih => rw [Tables.entry, Tables.entry, min_comm, max_comm, ih]
    rw [sym, ← half' j i h, (refinement_symmetric 5 i j).1]

end SignProjection.Grow.Six
