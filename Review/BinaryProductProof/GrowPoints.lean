module

public import Review.BinaryProductProof.GrowPivots
public import Review.BinaryProductProof.GrowCheck

@[expose] public section

/-! # What the numbers of the certificate mean -/

noncomputable section
namespace SignProjection.Grow.Six

open Finset Spanning
open scoped Classical

/-! ## Bits -/

theorem has_eq (m z : ℕ) : has m z = m.testBit z := by
  rw [Nat.testBit_eq_decide_div_mod_eq, has]
  change ((m >>> z) &&& 1).beq 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  exact Bool.eq_iff_iff.mpr (by rw [Nat.beq_eq]; simp)

theorem dot_bit (x z : ℕ) : (dot x).testBit z = decide (x = z) := by
  rw [show dot x = 2^x from Nat.one_shiftLeft x, Nat.testBit_two_pow]

theorem full_bit (z : ℕ) : full.testBit z = decide (z < 32) := by
  rw [show full = 2^32-1 from rfl, Nat.testBit_two_pow_sub_one]

theorem inside_iff {m n : ℕ} : inside m n = true ↔ ∀ z, m.testBit z = true → n.testBit z = true := by
  rw [inside, Nat.beq_eq]
  change m &&& n = m ↔ _
  constructor
  · intro h z hz
    rw [← h, Nat.testBit_and, Bool.and_eq_true] at hz
    exact hz.2
  · intro h
    refine Nat.eq_of_testBit_eq fun z => ?_
    rw [Nat.testBit_and]
    cases e : m.testBit z
    · rfl
    · rw [h z e]; rfl

theorem inside_dot {x n : ℕ} : inside (dot x) n = true ↔ n.testBit x = true := by
  rw [inside_iff]
  constructor
  · intro h; exact h x (by rw [dot_bit]; simp)
  · intro h z hz
    rw [dot_bit, decide_eq_true_eq] at hz
    exact hz ▸ h

/-! ## Points -/

def sg (z i : ℕ) : ℝ := if z.testBit i then -1 else 1

def pt (z : ℕ) : Space 6 := ![sg z 0, sg z 1, sg z 2, sg z 3, sg z 4, 1]

def pts (m : ℕ) : Finset (Space 6) := ((range 32).filter fun z => m.testBit z = true).image pt

theorem mem_pts {m : ℕ} {x : Space 6} : x ∈ pts m ↔ ∃ z < 32, m.testBit z = true ∧ pt z = x := by
  simp only [pts, mem_image, mem_filter, mem_range, and_assoc]

theorem sg_inj {z w i : ℕ} (h : sg z i = sg w i) : z.testBit i = w.testBit i := by
  unfold sg at h
  cases a : z.testBit i <;> cases b : w.testBit i <;> simp [a, b] at h ⊢ <;> norm_num at h

theorem pt_inj {z w : ℕ} (hz : z < 32) (hw : w < 32) (h : pt z = pt w) : z = w := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < 5
  · have := congrFun h ⟨i, by omega⟩
    interval_cases i <;> exact sg_inj this
  · have big : 32 ≤ 2^i := (show 32 = 2^5 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi)
    rw [Nat.testBit_lt_two_pow (hz.trans_le big), Nat.testBit_lt_two_pow (hw.trans_le big)]

theorem sg_sign (z i : ℕ) : IsSign (sg z i) := by
  unfold sg; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem pt_half (z : ℕ) : pt z ∈ half 6 := by
  refine mem_half.mpr ⟨fun k => ?_, fun i hi => ?_⟩
  · fin_cases k
    exacts [sg_sign z 0, sg_sign z 1, sg_sign z 2, sg_sign z 3, sg_sign z 4, Or.inl rfl]
  · obtain rfl : i = 5 := Fin.ext (by omega)
    rfl

theorem all_bits : ∀ b0 b1 b2 b3 b4 : Bool, ∃ z < 32, z.testBit 0 = b0 ∧ z.testBit 1 = b1 ∧ z.testBit 2 = b2 ∧
    z.testBit 3 = b3 ∧ z.testBit 4 = b4 := by decide +kernel

theorem exists_pt {x : Space 6} (hx : x ∈ half 6) : ∃ z < 32, pt z = x := by
  obtain ⟨h1, h2⟩ := mem_half.mp hx
  have pick : ∀ i, ∃ b : Bool, x i = if b then -1 else 1 := fun i => by
    rcases h1 i with h | h
    · exact ⟨false, by simpa using h⟩
    · exact ⟨true, by simpa using h⟩
  obtain ⟨b0, e0⟩ := pick 0
  obtain ⟨b1, e1⟩ := pick 1
  obtain ⟨b2, e2⟩ := pick 2
  obtain ⟨b3, e3⟩ := pick 3
  obtain ⟨b4, e4⟩ := pick 4
  obtain ⟨z, hz, c0, c1, c2, c3, c4⟩ := all_bits b0 b1 b2 b3 b4
  refine ⟨z, hz, funext fun k => ?_⟩
  fin_cases k
  · change sg z 0 = x 0; rw [sg, c0, e0]
  · change sg z 1 = x 1; rw [sg, c1, e1]
  · change sg z 2 = x 2; rw [sg, c2, e2]
  · change sg z 3 = x 3; rw [sg, c3, e3]
  · change sg z 4 = x 4; rw [sg, c4, e4]
  · exact (h2 5 rfl).symm

theorem pts_half (m : ℕ) : pts m ⊆ half 6 := by
  intro x hx
  obtain ⟨z, -, -, rfl⟩ := mem_pts.mp hx
  exact pt_half z

theorem pt_mem {m z : ℕ} (hz : z < 32) : pt z ∈ pts m ↔ m.testBit z = true := by
  rw [mem_pts]
  constructor
  · rintro ⟨w, hw, h, e⟩
    exact pt_inj hw hz e ▸ h
  · exact fun h => ⟨z, hz, h, rfl⟩

/-- Two sets of points agree if they have the same numbers. -/
theorem half_ext {S T : Finset (Space 6)} (hS : S ⊆ half 6) (hT : T ⊆ half 6)
    (h : ∀ z < 32, pt z ∈ S ↔ pt z ∈ T) : S = T := by
  ext x
  constructor
  · intro hx
    obtain ⟨z, hz, rfl⟩ := exists_pt (hS hx)
    exact (h z hz).mp hx
  · intro hx
    obtain ⟨z, hz, rfl⟩ := exists_pt (hT hx)
    exact (h z hz).mpr hx

theorem pts_insert {m x : ℕ} (hx : x < 32) : insert (pt x) (pts m) = pts (Nat.lor m (dot x)) := by
  refine half_ext (insert_subset (pt_half x) (pts_half m)) (pts_half _) fun z hz => ?_
  rw [mem_insert, pt_mem hz, pt_mem hz]
  change _ ↔ (m ||| dot x).testBit z = true
  rw [Nat.testBit_or, dot_bit, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · exact Or.inr (pt_inj hx hz h.symm)
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl (h ▸ rfl)

theorem pts_zero : pts 0 = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨z, -, h, -⟩ := mem_pts.mp hx
  simp at h

/-- Sums over the points outside a set. -/
theorem sum_outside_range {M : Type*} [AddCommMonoid M] (m : ℕ) (F : Space 6 → M) :
    ∑ x ∈ half 6 \ pts m, F x = ∑ z ∈ range 32, if m.testBit z = true then 0 else F (pt z) := by
  rw [← sum_filter_ne_zero, ← sum_filter_ne_zero (s := range 32)]
  symm
  refine sum_bij (fun z _ => pt z) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨h1, h2⟩ := mem_filter.mp hz
    have hz := mem_range.mp h1
    split_ifs at h2 with h
    · exact (h2 rfl).elim
    · exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨pt_half z, fun h' => h ((pt_mem hz).mp h')⟩, h2⟩
  · intro z hz w hw e
    exact pt_inj (mem_range.mp (mem_filter.mp hz).1) (mem_range.mp (mem_filter.mp hw).1) e
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_filter.mp hx
    obtain ⟨h3, h4⟩ := mem_sdiff.mp h1
    obtain ⟨z, hz, rfl⟩ := exists_pt h3
    have no : ¬ m.testBit z = true := fun h => h4 ((pt_mem hz).mpr h)
    exact ⟨z, mem_filter.mpr ⟨mem_range.mpr hz, by rw [ite_eq_right no]; exact h2⟩, rfl⟩
  · intro z hz
    have h2 := (mem_filter.mp hz).2
    split_ifs at h2 with h
    · exact (h2 rfl).elim
    · rw [ite_eq_right h]

/-! ## Forms -/

/-- The form of six numbers with offset `o`. -/
def vec (o : ℕ) (f : Form) : Space 6 :=
  ![((o : ℝ) - f.a0)/2, ((o : ℝ) - f.a1)/2, ((o : ℝ) - f.a2)/2, ((o : ℝ) - f.a3)/2, ((o : ℝ) - f.a4)/2,
    (f.c : ℝ) - 3*o - (((o : ℝ) - f.a0)/2 + ((o : ℝ) - f.a1)/2 + ((o : ℝ) - f.a2)/2 + ((o : ℝ) - f.a3)/2 + ((o : ℝ) - f.a4)/2)]

theorem value_eq (o : ℕ) (f : Form) (z : ℕ) : (value o f z : ℝ) = 8*o + vec o f ⬝ᵥ pt z := by
  have term : ∀ (a : ℕ) (i : ℕ), ((cond (has z i) a o : ℕ) : ℝ) = o - ((o : ℝ) - a)/2 * (1 - sg z i) := by
    intro a i
    rw [has_eq, sg]
    cases z.testBit i
    · simp
    · simp; ring
  have e : value o f z = f.c + cond (has z 0) f.a0 o + cond (has z 1) f.a1 o + cond (has z 2) f.a2 o +
    cond (has z 3) f.a3 o + cond (has z 4) f.a4 o := rfl
  rw [e]
  push_cast
  rw [term, term, term, term, term]
  simp only [vec, pt, dotProduct, Fin.sum_univ_six, Matrix.cons_val]
  ring

theorem vec_add (o o' : ℕ) (f g : Form) : vec (o+o') (add f g) = vec o f + vec o' g := by
  have e : ∀ a b : ℕ, ((Nat.add a b : ℕ) : ℝ) = a + b := fun a b => Nat.cast_add a b
  funext k
  fin_cases k <;> simp only [vec, add, e, Pi.add_apply, Matrix.cons_val, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
    Nat.cast_add] <;> ring

theorem small_iff {f : Form} : small f = true ↔ f.c ≤ 384 ∧ f.a0 ≤ 128 ∧ f.a1 ≤ 128 ∧ f.a2 ≤ 128 ∧ f.a3 ≤ 128 ∧ f.a4 ≤ 128 := by
  simp only [small, Bool.and_eq_true, Nat.ble_eq]

theorem vec_neg {f : Form} (h : small f = true) : vec 64 (neg f) = -vec 64 f := by
  obtain ⟨h, h0, h1, h2, h3, h4⟩ := small_iff.mp h
  have e : ∀ {a n : ℕ}, a ≤ n → ((Nat.sub n a : ℕ) : ℝ) = n - a := fun h => Nat.cast_sub h
  funext k
  fin_cases k <;> simp only [vec, neg, e h, e h0, e h1, e h2, e h3, e h4, Pi.neg_apply, Matrix.cons_val, Fin.mk_one,
    Fin.reduceFinMk, Fin.zero_eta] <;> push_cast <;> ring

theorem neg_value {f : Form} (h : small f = true) (z : ℕ) : value 64 (neg f) z = 1024 - value 64 f z ∧ value 64 f z ≤ 1024 := by
  have a := value_eq 64 (neg f) z
  have b := value_eq 64 f z
  rw [vec_neg h, neg_dotProduct] at a
  have : (value 64 (neg f) z + value 64 f z : ℕ) = 1024 := by
    have : ((value 64 (neg f) z + value 64 f z : ℕ) : ℝ) = (1024 : ℕ) := by push_cast; rw [a, b]; push_cast; ring
    exact_mod_cast this
  omega

theorem value_add (o o' : ℕ) (f g : Form) (z : ℕ) : value (o+o') (add f g) z = value o f z + value o' g z := by
  have : ((value (o+o') (add f g) z : ℕ) : ℝ) = (value o f z + value o' g z : ℕ) := by
    push_cast
    rw [value_eq, value_eq, value_eq, vec_add, add_dotProduct]; push_cast; ring
  exact_mod_cast this

/-! ## Level sets -/

theorem join {w A B : ℕ} {P R : ℕ → Prop} (hA : ∀ z, A.testBit z = true ↔ z < w ∧ P z)
    (hB : ∀ z, B.testBit z = true ↔ z < w ∧ R z) (z : ℕ) :
    (Nat.lor A (Nat.shiftLeft B w)).testBit z = true ↔ z < 2*w ∧ if z < w then P z else R (z-w) := by
  change (A ||| B <<< w).testBit z = true ↔ _
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hA, hB]
  split_ifs with h
  · constructor
    · rintro (h' | h')
      · exact ⟨by omega, h'.2⟩
      · omega
    · exact fun h' => Or.inl ⟨h, h'.2⟩
  · constructor
    · rintro (h' | h')
      · omega
      · exact ⟨by omega, h'.2.2⟩
    · exact fun h' => Or.inr ⟨by omega, by omega, h'.2⟩

/-- The value of an affine function of the lowest `k` bits. -/
def total' (g : ℕ → ℕ × ℕ) (k c z : ℕ) : ℕ := c + ∑ i ∈ range k, if z.testBit i = true then (g i).2 else (g i).1

theorem total_low (g : ℕ → ℕ × ℕ) {k c z : ℕ} (h : z < 2^k) : total' g k (c + (g k).1) z = total' g (k+1) c z := by
  rw [total', total', sum_range_succ, Nat.testBit_lt_two_pow h, ite_eq_right (by simp)]; ring

theorem total_high (g : ℕ → ℕ × ℕ) {k c z : ℕ} (h : 2^k ≤ z) (h' : z < 2*2^k) :
    total' g k (c + (g k).2) (z-2^k) = total' g (k+1) c z := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le h
  have hy : y < 2^k := by omega
  have low : ∀ i ∈ range k, (2^k+y).testBit i = y.testBit i := fun i hi => Nat.testBit_two_pow_add_gt (mem_range.mp hi) y
  rw [Nat.add_sub_cancel_left, total', total', sum_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hy,
    ite_eq_left (by rfl), sum_congr rfl fun i hi => congrArg (fun b : Bool => if b = true then (g i).2 else (g i).1) (low i hi)]
  ring

theorem level_step {lo hi : ℕ} (g : ℕ → ℕ × ℕ) {k : ℕ} {t : ℕ → ℕ}
    (ht : ∀ c z, (t c).testBit z = true ↔ z < 2^k ∧ (total' g k c z = lo ∨ total' g k c z = hi)) (c z : ℕ) :
    (Nat.lor (t (Nat.add c (g k).1)) (Nat.shiftLeft (t (Nat.add c (g k).2)) (2^k))).testBit z = true ↔
      z < 2^(k+1) ∧ (total' g (k+1) c z = lo ∨ total' g (k+1) c z = hi) := by
  rw [join (ht _) (ht _), pow_succ, mul_comm (2^k) 2]
  refine and_congr_right fun lt => ?_
  split_ifs with h
  · rw [← total_low g h]; rfl
  · rw [← total_high g (not_lt.mp h) lt]; rfl

theorem t5_bit (lo hi p q p1 q1 p2 q2 p3 q3 p4 q4 c z : ℕ) :
    (t5 lo hi p q p1 q1 p2 q2 p3 q3 p4 q4 c).testBit z = true ↔ z < 32 ∧
      ∀ s, s = c + (if z.testBit 0 = true then q else p) + (if z.testBit 1 = true then q1 else p1) +
        (if z.testBit 2 = true then q2 else p2) + (if z.testBit 3 = true then q3 else p3) +
        (if z.testBit 4 = true then q4 else p4) → s = lo ∨ s = hi := by
  let g : ℕ → ℕ × ℕ := fun i => [(p, q), (p1, q1), (p2, q2), (p3, q3), (p4, q4)].getD i (0, 0)
  have h0 : ∀ c z, (t0 lo hi c).testBit z = true ↔ z < 2^0 ∧ (total' g 0 c z = lo ∨ total' g 0 c z = hi) := by
    intro c z
    have e : total' g 0 c z = c := by simp [total']
    have one : ∀ z, (1 : ℕ).testBit z = true ↔ z < 1 := fun z => by
      rw [show (1 : ℕ) = 2^0 from rfl, Nat.testBit_two_pow, decide_eq_true_eq]; omega
    rw [e, pow_zero, t0]
    cases a : Nat.beq c lo
    · cases b : Nat.beq c hi
      · have a' := Nat.ne_of_beq_eq_false a
        have b' := Nat.ne_of_beq_eq_false b
        simp [a', b']
      · have b' := Nat.eq_of_beq_eq_true b
        rw [Bool.cond_false, Bool.cond_true, one]; exact ⟨fun h => ⟨h, Or.inr b'⟩, fun h => h.1⟩
    · have a' := Nat.eq_of_beq_eq_true a
      rw [Bool.cond_true, one]; exact ⟨fun h => ⟨h, Or.inl a'⟩, fun h => h.1⟩
  have h1 := level_step g (t := t0 lo hi) h0
  have h2 := level_step g (t := t1 lo hi p q) h1
  have h3 := level_step g (t := t2 lo hi p q p1 q1) h2
  have h4 := level_step g (t := t3 lo hi p q p1 q1 p2 q2) h3
  have h5 := level_step g (t := t4 lo hi p q p1 q1 p2 q2 p3 q3) h4
  refine (h5 c z).trans (and_congr_right fun _ => ?_)
  rw [forall_eq]
  have e : total' g (4+1) c z = c + (if z.testBit 0 = true then q else p) + (if z.testBit 1 = true then q1 else p1) +
        (if z.testBit 2 = true then q2 else p2) + (if z.testBit 3 = true then q3 else p3) +
        (if z.testBit 4 = true then q4 else p4) := by
    simp only [total', sum_range_succ, range_zero, sum_empty, zero_add, g, List.getD_cons_zero, List.getD_cons_succ]
    ring
  rw [e]

theorem level_bit (o lo hi : ℕ) (f : Form) (z : ℕ) :
    (level o lo hi f).testBit z = true ↔ z < 32 ∧ (value o f z = lo ∨ value o f z = hi) := by
  rw [level, t5_bit, forall_eq]
  refine and_congr_right fun _ => ?_
  have e : value o f z = f.c + (if z.testBit 0 = true then f.a0 else o) + (if z.testBit 1 = true then f.a1 else o) +
        (if z.testBit 2 = true then f.a2 else o) + (if z.testBit 3 = true then f.a3 else o) +
        (if z.testBit 4 = true then f.a4 else o) := by
    change f.c + cond (has z 0) f.a0 o + cond (has z 1) f.a1 o + cond (has z 2) f.a2 o +
      cond (has z 3) f.a3 o + cond (has z 4) f.a4 o = _
    simp only [has_eq, Bool.cond_eq_ite]
  rw [e]

end SignProjection.Grow.Six
