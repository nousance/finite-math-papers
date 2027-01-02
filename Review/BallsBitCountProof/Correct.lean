module

public import Review.BallsBitCountProof.Program
public import Review.BallsFiniteSearchProof.Final
public import Batteries.Data.Nat.Lemmas

@[expose] public section

/-! # The search is correct -/

noncomputable section
namespace BallsBits
open Finset BallsMove BallsSw
open scoped Classical

def ss (m A : ℕ) : Finset (Fin m) := {i | A.testBit i = true}

/-- The table coded by y. -/
def tab (m y : ℕ) : Board (Fin m) := fun i j => y.testBit (m * i + j)

lemma sum_masks (m : ℕ) (g : Finset (Fin m) → ℕ) : ∑ A ∈ range (2 ^ m), g (ss m A) = ∑ S : Finset (Fin m), g S := by
  refine sum_bij' (fun A _ => ss m A) (fun S _ => Nat.ofBits fun i : Fin m => decide (i ∈ S)) (fun _ _ => mem_univ _)
    (fun S _ => mem_range.mpr (Nat.ofBits_lt_two_pow _)) (fun A hA => ?_) (fun S _ => ?_) fun _ _ => rfl
  · have : (fun i : Fin m => decide (i ∈ ss m A)) = fun i : Fin m => A.testBit i := by
      funext i; simp [ss]
    simp only [this]
    rw [Nat.ofBits_testBit, Nat.mod_eq_of_lt (mem_range.mp hA)]
  · ext i; simp [ss]

lemma tab_onto {m : ℕ} (Y : Board (Fin m)) : ∃ y < 2 ^ (m * m), tab m y = Y := by
  let f : Fin (m * m) → Bool := fun k => Y ⟨k / m, Nat.div_lt_of_lt_mul k.2⟩ ⟨k % m, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by
    subst h; exact absurd k.2 (by simp))⟩
  refine ⟨Nat.ofBits f, Nat.ofBits_lt_two_pow f, ?_⟩
  funext i j
  have hk : m * i.val + j.val < m * m := by
    have := i.2; have := j.2
    calc _ < m * i.val + m := by omega
      _ = m * (i.val + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have mp : 0 < m := by have := i.2; omega
  unfold tab
  rw [Nat.testBit_ofBits_lt f _ hk]
  simp only [f]
  congr 1 <;> apply Fin.ext <;> simp only
  · rw [Nat.mul_add_div mp, Nat.div_eq_of_lt j.2, add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]

lemma sum_fin (m : ℕ) (g : ℕ → ℕ) : ∑ i ∈ range m, g i = ∑ i : Fin m, g i := (Fin.sum_univ_eq_sum_range g m).symm

lemma toNat_ite (b : Bool) : b.toNat = if b = true then 1 else 0 := by cases b <;> rfl

lemma size_val (m A : ℕ) : (size m A).val = #(ss m A) := by
  unfold size; rw [sum_val, sum_fin, ss, card_filter]
  exact sum_congr rfl fun i _ => toNat_ite _

lemma cell_val (m y : ℕ) (i j : Fin m) : (cell m y i j).val = (tab m y i j).toNat := rfl

lemma count_eq (m : ℕ) (p : Fin m → Prop) [DecidablePred p] : (∑ i, if p i then 1 else 0) ≤ m ∧ ((∑ i, if p i then 1 else 0) = m ↔ ∀ i, p i) := by
  have : (∑ i, if p i then 1 else 0) = #{i | p i} := by rw [card_filter]
  rw [this]
  have h := card_filter_le (univ : Finset (Fin m)) p
  rw [card_univ, Fintype.card_fin] at h
  refine ⟨h, fun e => ?_, fun e => ?_⟩
  · have := card_filter_eq_iff.mp (e.trans (by rw [card_univ, Fintype.card_fin] : m = #(univ : Finset (Fin m))))
    exact fun i => this i (mem_univ i)
  · rw [filter_true_of_mem fun i _ => e i, card_univ, Fintype.card_fin]

lemma regular_val (m y d : ℕ) : (regular m y d).val = if Regular (tab m y) d then 1 else 0 := by
  have e1 : ∀ i : Fin m, (∑ j ∈ range m, (cell m y i j).val) = #(row (tab m y) i) := fun i => by
    rw [sum_fin, row, card_filter]; exact sum_congr rfl fun j _ => toNat_ite _
  have e2 : ∀ j : Fin m, (∑ i ∈ range m, (cell m y i j).val) = #(col (tab m y) j) := fun j => by
    rw [sum_fin, col, card_filter]; exact sum_congr rfl fun i _ => toNat_ite _
  unfold regular
  simp only [bind_val, op_val, Op.add, Op.sub, Op.mul, Op.div, Op.mod, Op.eq, Op.le, Op.bit, sum_val]
  rw [sum_fin m fun i => if (∑ j ∈ range m, (cell m y i j).val) = d then 1 else 0,
    sum_fin m fun j => if (∑ i ∈ range m, (cell m y i j).val) = d then 1 else 0]
  simp_rw [e1, e2]
  have c1 := count_eq m fun i => #(row (tab m y) i) = d
  have c2 := count_eq m fun j => #(col (tab m y) j) = d
  have : (Regular (tab m y) d) ↔ ((∑ i : Fin m, if #(row (tab m y) i) = d then 1 else 0) + ∑ j : Fin m, if #(col (tab m y) j) = d then 1 else 0) = m + m := by
    unfold Regular; rw [← c1.2, ← c2.2]
    have := c1.1; have := c2.1
    constructor
    · rintro ⟨h1, h2⟩; omega
    · intro h; constructor <;> omega
  exact if_congr this.symm rfl rfl

/-- The entries on the four products of line sets. -/
def Fits (X : Board (Fin m)) (A B C D : Finset (Fin m)) : Prop :=
  (∀ i ∈ A, ∀ j ∈ C, X i j = true) ∧ (∀ i ∈ A, ∀ j ∈ D, X i j = false) ∧
  (∀ i ∈ B, ∀ j ∈ C, X i j = false) ∧ (∀ i ∈ B, ∀ j ∈ D, X i j = true)

lemma wrong_val (m y A B C D : ℕ) : (wrong m y A B C D).val = 0 ↔ Fits (tab m y) (ss m A) (ss m B) (ss m C) (ss m D) := by
  unfold wrong
  simp only [bind_val, op_val, Op.add, Op.sub, Op.mul, Op.div, Op.mod, Op.eq, Op.le, Op.bit, sum_val]
  rw [sum_fin m fun i => ∑ j ∈ range m, ((((A.testBit i).toNat * (C.testBit j).toNat + (B.testBit i).toNat * (D.testBit j).toNat) * (1 - (cell m y i j).val)) +
    ((A.testBit i).toNat * (D.testBit j).toNat + (B.testBit i).toNat * (C.testBit j).toNat) * (cell m y i j).val), sum_eq_zero_iff]
  have : ∀ i : Fin m, (∑ j ∈ range m, ((((A.testBit i).toNat * (C.testBit j).toNat + (B.testBit i).toNat * (D.testBit j).toNat) * (1 - (cell m y i j).val)) +
    ((A.testBit i).toNat * (D.testBit j).toNat + (B.testBit i).toNat * (C.testBit j).toNat) * (cell m y i j).val)) = 0 ↔
      ∀ j : Fin m, (A.testBit i = true → C.testBit j = true → tab m y i j = true) ∧ (A.testBit i = true → D.testBit j = true → tab m y i j = false) ∧
        (B.testBit i = true → C.testBit j = true → tab m y i j = false) ∧ (B.testBit i = true → D.testBit j = true → tab m y i j = true) := by
    intro i
    rw [sum_fin, sum_eq_zero_iff]
    refine ⟨fun h j => ?_, fun h j _ => ?_⟩
    · have := h j (mem_univ _); rw [cell_val] at this; revert this
      cases A.testBit i <;> cases B.testBit i <;> cases C.testBit j <;> cases D.testBit j <;> cases tab m y i j <;> simp
    · have := h j; rw [cell_val]; revert this
      cases A.testBit i <;> cases B.testBit i <;> cases C.testBit j <;> cases D.testBit j <;> cases tab m y i j <;> simp
  simp only [mem_univ, true_imp_iff, this]
  simp only [Fits, ss, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    exact ⟨fun i hi j hj => (h i j).1 hi hj, fun i hi j hj => (h i j).2.1 hi hj, fun i hi j hj => (h i j).2.2.1 hi hj,
      fun i hi j hj => (h i j).2.2.2 hi hj⟩
  · rintro ⟨h1, h2, h3, h4⟩ i j
    exact ⟨fun hi hj => h1 i hi j hj, fun hi hj => h2 i hi j hj, fun hi hj => h3 i hi j hj, fun hi hj => h4 i hi j hj⟩

lemma good_iff (X : Board (Fin m)) (A B C D : Finset (Fin m)) : Good X ((A, B), (C, D)) ↔
    #A = #B ∧ #C = #D ∧ 1 ≤ #A ∧ 1 ≤ #C ∧ Fits X A B C D := by
  constructor
  · rintro ⟨h1, h2, h3, h4, -, -, h5⟩; exact ⟨h3, h4, card_pos.mpr h1, card_pos.mpr h2, h5⟩
  · rintro ⟨h3, h4, h1, h2, h5⟩
    obtain ⟨a, ha⟩ := card_pos.mp h1; obtain ⟨c, hc⟩ := card_pos.mp h2
    refine ⟨⟨a, ha⟩, ⟨c, hc⟩, h3, h4, ?_, ?_, h5⟩
    · rw [disjoint_left]; intro i h6 h7
      have := h5.1 i h6 c hc; rw [h5.2.2.1 i h7 c hc] at this; simp at this
    · rw [disjoint_left]; intro j h6 h7
      have := h5.1 a ha j h6; rw [h5.2.1 a ha j h7] at this; simp at this

lemma flags (p q r s t : Prop) [Decidable p] [Decidable q] [Decidable r] [Decidable s] [Decidable t] :
    (if p then 1 else 0) * (if q then 1 else 0) * ((if r then 1 else 0) * (if s then 1 else 0)) * (if t then 1 else 0) =
      if p ∧ q ∧ r ∧ s ∧ t then 1 else 0 := by
  by_cases h1 : p <;> by_cases h2 : q <;> by_cases h3 : r <;> by_cases h4 : s <;> by_cases h5 : t <;> simp [h1, h2, h3, h4, h5]

lemma isMove_val (m y A B C D : ℕ) : (isMove m y A B C D).val =
    if Good (tab m y) ((ss m A, ss m B), (ss m C, ss m D)) then 1 else 0 := by
  unfold isMove
  simp only [bind_val, op_val, Op.add, Op.sub, Op.mul, Op.div, Op.mod, Op.eq, Op.le, Op.bit, size_val, wrong_val]
  rw [if_congr (good_iff _ _ _ _ _) rfl rfl]
  exact flags _ _ _ _ _

lemma moves_val {m y d : ℕ} (h : Regular (tab m y) d) : (moves m y).val = #(changes (tab m y) d) := by
  unfold moves
  simp only [bind_val, op_val, Op.add, Op.sub, Op.mul, Op.div, Op.mod, Op.eq, Op.le, Op.bit, sum_val, pow2_val, isMove_val]
  have e : ∑ A ∈ range (2 ^ m), ∑ B ∈ range (2 ^ m), ∑ C ∈ range (2 ^ m), ∑ D ∈ range (2 ^ m),
      (if Good (tab m y) ((ss m A, ss m B), (ss m C, ss m D)) then 1 else 0) = #(boxes (tab m y)) := by
    rw [sum_masks m fun A => ∑ B ∈ range (2 ^ m), ∑ C ∈ range (2 ^ m), ∑ D ∈ range (2 ^ m),
      (if Good (tab m y) ((A, ss m B), (ss m C, ss m D)) then 1 else 0)]
    simp_rw [fun A => sum_masks m fun B => ∑ C ∈ range (2 ^ m), ∑ D ∈ range (2 ^ m),
      (if Good (tab m y) ((A, B), (ss m C, ss m D)) then 1 else 0)]
    simp_rw [fun A B => sum_masks m fun C => ∑ D ∈ range (2 ^ m),
      (if Good (tab m y) ((A, B), (C, ss m D)) then 1 else 0)]
    simp_rw [fun A B C => sum_masks m fun D => (if Good (tab m y) ((A, B), (C, D)) then 1 else 0)]
    rw [boxes, card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
    rw [Fintype.sum_prod_type]
  rw [e, double_count (tab m y) d (update_mem _ d h) (represents _ d h)]
  omega

lemma choose_val (d k : ℕ) : (choose d k).val = d.choose k := by
  unfold choose
  simp only [bind_val, op_val, Op.add, Op.sub, Op.mul, Op.div, Op.mod, Op.eq, Op.le, Op.bit, sum_val, pow2_val, size_val]
  rw [sum_masks d fun S => if #S = k then 1 else 0, ← card_filter]
  have : (univ.filter fun S : Finset (Fin d) => #S = k) = univ.powersetCard k := by ext; simp [mem_powersetCard]
  rw [this, card_powersetCard, card_univ, Fintype.card_fin]

lemma ss_zero (m : ℕ) : ss m 0 = ∅ := by ext; simp [ss]

lemma rectangle_val (m y d I J : ℕ) : (rectangle m y d I J).val =
    if (ss m I, ss m J) ∈ BallsFin.rects (tab m y) then d.choose #(ss m I) * d.choose #(ss m J) else 0 := by
  unfold rectangle
  simp only [bind_val, op_val, Op.add, Op.sub, Op.mul, Op.div, Op.mod, Op.eq, Op.le, Op.bit, size_val, wrong_val, choose_val, ss_zero]
  have : (ss m I, ss m J) ∈ BallsFin.rects (tab m y) ↔ 1 ≤ #(ss m I) ∧ 1 ≤ #(ss m J) ∧ Fits (tab m y) (ss m I) ∅ (ss m J) ∅ := by
    simp only [BallsFin.rects, mem_filter, mem_univ, true_and, Fits, notMem_empty, false_imp_iff, implies_true, and_true,
      Nat.one_le_iff_ne_zero, ← nonempty_iff_ne_empty, card_ne_zero]
  rw [if_congr this rfl rfl]
  by_cases h1 : 1 ≤ #(ss m I) <;> by_cases h2 : 1 ≤ #(ss m J) <;> by_cases h3 : Fits (tab m y) (ss m I) ∅ (ss m J) ∅ <;> simp [h1, h2, h3]

lemma rectangles_val (m y d : ℕ) : (rectangles m y d).val = BallsFin.F (tab m y) d := by
  unfold rectangles
  simp only [bind_val, sum_val, pow2_val, rectangle_val]
  rw [sum_masks m fun I => ∑ J ∈ range (2 ^ m), if (I, ss m J) ∈ BallsFin.rects (tab m y) then d.choose #I * d.choose #(ss m J) else 0]
  simp_rw [fun I => sum_masks m fun J => if (I, J) ∈ BallsFin.rects (tab m y) then d.choose #I * d.choose #J else 0]
  rw [BallsFin.F, ← Fintype.sum_prod_type (f := fun p : Finset (Fin m) × Finset (Fin m) =>
    if p ∈ BallsFin.rects (tab m y) then d.choose #p.1 * d.choose #p.2 else 0), ← sum_filter]
  exact sum_congr (by ext; simp) fun _ _ => rfl

/-- The computed value is the size of the ball. -/
lemma value_val {n d m y t : ℕ} (hd : 0 < d) (hn : n = t * d + m) (h : Regular (tab m y) d) :
    (value n d m y).val = ball 1 (BallsFin.withBlocks d t (tab m y)) := by
  obtain ⟨h1, h2⟩ := BallsFin.residual hd (tab m y) h t
  have h3 := ball_eq (instDecidableEqFin _) h1
  have h4 := ball_eq (instDecidableEqFin _) h
  unfold value
  simp only [bind_val, op_val, Op.add, Op.sub, Op.mul, Op.div, Op.mod, Op.eq, Op.le, Op.bit, choose_val, rectangles_val, moves_val h]
  have e : (n - m) / d = t := by rw [hn, Nat.add_sub_cancel, Nat.mul_div_cancel _ hd]
  rw [e, ← Nat.choose_two_right, ← two_mul, ← sq]
  omega

/-! The loops. -/

lemma scan_spec {N : ℕ} {f : ℕ → Run (ℕ × ℕ × ℕ)} (P : ℕ × ℕ × ℕ → Prop) (h0 : P (0, 0, 0)) (h : ∀ i < N, P (f i).val) :
    P (scan N f).val ∧ ∀ i < N, (f i).val.1 ≤ (scan N f).val.1 := by
  induction N with
  | zero => exact ⟨h0, fun i hi => by omega⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (by omega)
    have e : (scan (k + 1) f).val = if Op.le (scan k f).val.1 (f k).val.1 = 1 then (f k).val else (scan k f).val := by
      change (if Op.le (scan k f).val.1 (f k).val.1 = 1 then (f k).val else (scan k f).val) = _; rfl
    rw [e]
    by_cases c : (scan k f).val.1 ≤ (f k).val.1
    · rw [if_pos (by simp [Op.add, Op.sub, Op.mul, Op.div, Op.mod, Op.eq, Op.le, Op.bit, c])]
      exact ⟨h k (by omega), fun i hi => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact (h2 i hi).trans c
        · exact le_rfl⟩
    · rw [if_neg (by simp [Op.add, Op.sub, Op.mul, Op.div, Op.mod, Op.eq, Op.le, Op.bit, c])]
      exact ⟨h1, fun i hi => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact h2 i hi
        · exact (not_le.mp c).le⟩

attribute [local irreducible] value regular in
theorem search_correct {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) : ∃ t : ℕ,
    n = t * d + (search n d).val.2.1 ∧ Regular (tab (search n d).val.2.1 (search n d).val.2.2) d ∧
      (search n d).val.1 = BallsFin.M n d ∧
      BallsFin.M n d = ball 1 (BallsFin.withBlocks d t (tab (search n d).val.2.1 (search n d).val.2.2)) := by
  let P : ℕ × ℕ × ℕ → Prop := fun c => c = (0, 0, 0) ∨ ∃ t, n = t * d + c.2.1 ∧ Regular (tab c.2.1 c.2.2) d ∧
    c.1 = ball 1 (BallsFin.withBlocks d t (tab c.2.1 c.2.2))
  let inner (m : ℕ) : ℕ → Run (ℕ × ℕ × ℕ) := fun y => do
    let reg ← regular m y d
    if reg = 1 then do
      let v ← value n d m y
      pure (v, m, y)
    else pure (0, 0, 0)
  have hin (m y t) (ht : n = t * d + m) : P (inner m y).val ∧ (Regular (tab m y) d → (inner m y).val.1 = ball 1 (BallsFin.withBlocks d t (tab m y))) := by
    have e : (inner m y).val = (if (regular m y d).val = 1 then ((value n d m y).val, m, y) else (0, 0, 0)) := by
      simp only [inner]
      rw [bind_val]
      by_cases h : (regular m y d).val = 1
      · rw [if_pos h, if_pos h]; rfl
      · rw [if_neg h, if_neg h]; rfl
    rw [e, regular_val]
    by_cases h : Regular (tab m y) d
    · rw [if_pos h, if_pos rfl]
      exact ⟨.inr ⟨t, ht, h, value_val hd ht h⟩, fun _ => value_val hd ht h⟩
    · rw [if_neg h, if_neg (by norm_num)]; exact ⟨.inl rfl, fun h' => absurd h' h⟩
  let outer : ℕ → Run (ℕ × ℕ × ℕ) := fun m => do
    let a ← op .le m n
    let r ← op .sub n m
    let q ← op .mod r d
    let z ← op .eq q 0
    let g ← op .mul a z
    if g = 1 then do
      let mm ← op .mul m m
      let K ← pow2 mm
      scan K (inner m)
    else pure (0, 0, 0)
  have hout (m) : (outer m).val = if (m ≤ n ∧ (n - m) % d = 0) then (scan (2 ^ (m * m)) (inner m)).val else (0, 0, 0) := by
    change (if (if m ≤ n then 1 else 0) * (if (n - m) % d = 0 then 1 else 0) = 1 then (do
      let mm ← op .mul m m
      let K ← pow2 mm
      scan K (inner m) : Run (ℕ × ℕ × ℕ)) else pure (0, 0, 0)).val = _
    by_cases h1 : m ≤ n <;> by_cases h2 : (n - m) % d = 0 <;> simp [h1, h2, Op.add, Op.sub, Op.mul, Op.div, Op.mod, Op.eq, Op.le, Op.bit]
  have form {m} (h : m ≤ n ∧ (n - m) % d = 0) : ∃ t, n = t * d + m := by
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h.2
    exact ⟨t, by rw [mul_comm, ← ht]; omega⟩
  have hP (m) : P (outer m).val := by
    rw [hout]; split_ifs with h
    · obtain ⟨t, ht⟩ := form h
      exact (scan_spec P (.inl rfl) fun y _ => (hin m y t ht).1).1
    · exact .inl rfl
  have se : search n d = (do let N ← op .mul 100 d; scan N outer) := rfl
  have sv : (search n d).val = (scan (100 * d) outer).val := by rw [se]; rfl
  obtain ⟨s1, s2⟩ := scan_spec (N := 100 * d) P (.inl rfl) fun m _ => hP m
  have top := BallsFin.maximum hd hn
  obtain ⟨t, m, Y, h1, h2, h3, -, h5⟩ := top.1
  obtain ⟨y, hy, rfl⟩ := tab_onto Y
  have cond : m ≤ n ∧ (n - m) % d = 0 := ⟨by omega, by rw [h1, Nat.add_sub_cancel]; exact Nat.mul_mod_left _ _⟩
  have low : BallsFin.M n d ≤ (scan (100 * d) outer).val.1 := by
    refine le_trans ?_ (s2 m h2)
    rw [hout, if_pos cond]
    refine le_trans ?_ ((scan_spec (N := 2 ^ (m * m)) P (.inl rfl) fun y _ => (hin m y t h1).1).2 y hy)
    rw [(hin m y t h1).2 h3, h5]
  rw [sv]
  have pos : 0 < BallsFin.M n d := by rw [h5, ball_eq (instDecidableEqFin _) (BallsFin.residual hd _ h3 t).1]; omega
  rcases s1 with h | ⟨t', g1, g2, g3⟩
  · rw [h] at low; simp only at low; omega
  · have up : ball 1 (BallsFin.withBlocks d t' (tab (scan (100 * d) outer).val.2.1 (scan (100 * d) outer).val.2.2)) ≤ BallsFin.M n d := by
      have r := (BallsFin.residual hd _ g2 t').1
      generalize BallsFin.withBlocks d t' (tab (scan (100 * d) outer).val.2.1 (scan (100 * d) outer).val.2.2) = X at r ⊢
      have key : ∀ k (X : Table k), k = n → BallsMove.Regular X d → ball 1 X ≤ BallsFin.M n d := by
        rintro k X rfl r
        exact le_sup (f := fun X : Table k => ball 1 X) (mem_filter.mpr ⟨mem_univ _, r⟩)
      exact key _ X g1.symm r
    have eq := le_antisymm up (g3 ▸ low)
    exact ⟨t', g1, g2, g3.trans eq, eq.symm⟩

end BallsBits
