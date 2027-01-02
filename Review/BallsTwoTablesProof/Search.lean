module

public import Review.BallsSwitchProof.Final
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Choose.Vandermonde

@[expose] public section

/-! # Counting all moves of a table of order twelve by a search over signed row sets -/

namespace BallsTwo
open Finset BallsMove

def pop : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, A => pop k A + (A.testBit k).toNat

/-- Rows are bit masks. A holds the columns with ones at the plus rows and zeros at the minus rows so far,
B the columns with the reverse, p and m the numbers of plus and minus rows. -/
def dfs (n F : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | [], A, B, p, m => bif p == m && Nat.blt 0 p then (pop n A + pop n B).choose (pop n A) - 1 else 0
  | x :: l, A, B, p, m => bif A == 0 || B == 0 then 0 else
      dfs n F l A B p m + dfs n F l (A &&& x) (B &&& (x ^^^ F)) (p + 1) m + dfs n F l (A &&& (x ^^^ F)) (B &&& x) p (m + 1)

noncomputable section
open scoped Classical

variable {n F : ℕ}

def ms (n A : ℕ) : Finset (Fin n) := {j | A.testBit j = true}

lemma pop_card (k A : ℕ) : pop k A = #{j : Fin k | A.testBit j = true} := by
  rw [card_filter]
  induction k with
  | zero => simp [pop]
  | succ k ih => rw [pop, ih, Fin.sum_univ_castSucc]; congr 1; cases h : A.testBit k <;> simp [h]

lemma ms_and (A x : ℕ) : (ms n (A &&& x) : Finset (Fin n)) = (ms n A).filter fun j : Fin n => x.testBit j = true := by
  ext j; simp [ms, Nat.testBit_land]
lemma ms_not (hF : ∀ j : Fin n, F.testBit j = true) (A x : ℕ) : (ms n (A &&& (x ^^^ F)) : Finset (Fin n)) = (ms n A).filter fun j : Fin n => x.testBit j = false := by
  ext j; simp [ms, Nat.testBit_land, Nat.testBit_xor, hF j]

def val (P N : Finset (Fin n)) (p m : ℕ) : ℕ := if p = m ∧ 0 < p then (#P + #N).choose #P - 1 else 0

lemma val_empty {P N : Finset (Fin n)} {p m : ℕ} (h : P = ∅ ∨ N = ∅) : val P N p m = 0 := by
  unfold val; rcases h with rfl | rfl <;> simp

/-- The columns that suit the signed rows. -/
def cols {k : ℕ} (x : Fin k → ℕ) (u : Fin k → Option Bool) (b : Bool) (A : Finset (Fin n)) : Finset (Fin n) :=
  A.filter fun j => ∀ i s, u i = some s → (x i).testBit j = (s == b)

lemma dfs_eq (hF : ∀ j : Fin n, F.testBit j = true) : ∀ (k : ℕ) (x : Fin k → ℕ) (A B p m : ℕ), dfs n F (List.ofFn x) A B p m =
    ∑ u : Fin k → Option Bool, val (cols x u true (ms n A)) (cols x u false (ms n B)) (p + #{i | u i = some true}) (m + #{i | u i = some false}) := by
  intro k
  induction k with
  | zero =>
    intro x A B p m
    rw [Fintype.sum_unique]
    simp only [List.ofFn_zero, dfs, val, cols, univ_eq_empty, filter_empty, card_empty, add_zero, IsEmpty.forall_iff,
      filter_true, pop_card, ms]
    by_cases h : p = m ∧ 0 < p
    · rw [if_pos h, h.1]; have : Nat.blt 0 m = true := by rw [Nat.blt_eq]; omega
      rw [beq_self_eq_true, this]; rfl
    · rw [if_neg h]
      have : (p == m && Nat.blt 0 p) = false := by
        rw [Bool.eq_false_iff]; intro c; rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at c; exact h c
      rw [this]; rfl
  | succ k ih =>
    intro x A B p m
    rw [List.ofFn_succ, dfs]
    have split : ∀ f : (Fin (k + 1) → Option Bool) → ℕ, ∑ u, f u = ∑ v : Fin k → Option Bool, f (Fin.cons none v) +
        ∑ v : Fin k → Option Bool, f (Fin.cons (some true) v) + ∑ v : Fin k → Option Bool, f (Fin.cons (some false) v) := by
      intro f
      rw [← (Fin.consEquiv fun _ : Fin (k + 1) => Option Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_option,
        Fintype.sum_bool, add_assoc]; rfl
    have cnt (s t : Option Bool) (v : Fin k → Option Bool) (n : ℕ) : n + #{i | (Fin.cons s v : Fin (k + 1) → Option Bool) i = t} =
        (n + if s = t then 1 else 0) + #{i | v i = t} := by
      rw [card_filter, card_filter, Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
    have cc (s : Option Bool) (v : Fin k → Option Bool) (b : Bool) (S : Finset (Fin n)) : cols x (Fin.cons s v) b S =
        cols (fun i => x i.succ) v b (S.filter fun j => ∀ t, s = some t → (x 0).testBit j = (t == b)) := by
      ext j; simp only [cols, mem_filter, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, and_assoc]
    rw [split]
    simp_rw [cnt, cc]
    by_cases h : A = 0 ∨ B = 0
    · have hb : (A == 0 || B == 0) = true := by simpa using h
      rw [hb, cond_true]
      symm
      have em : (ms n 0 : Finset (Fin n)) = ∅ := by ext; simp [ms]
      have : ∀ (s : Option Bool) (v : Fin k → Option Bool) p m, val
          (cols (fun i => x i.succ) v true ((ms n A).filter fun j => ∀ t, s = some t → (x 0).testBit j = (t == true)))
          (cols (fun i => x i.succ) v false ((ms n B).filter fun j => ∀ t, s = some t → (x 0).testBit j = (t == false))) p m = 0 := by
        intro s v p m
        refine val_empty (h.imp ?_ ?_) <;> rintro rfl <;> simp [em, cols]
      rw [sum_eq_zero fun v _ => this none v _ _, sum_eq_zero fun v _ => this (some true) v _ _, sum_eq_zero fun v _ => this (some false) v _ _]; rfl
    · have hb : (A == 0 || B == 0) = false := by simpa using h
      rw [hb, cond_false, ih, ih, ih]
      simp_rw [ms_not hF, ms_and]
      simp

/-! From signed row sets to boxes. -/

def table (x : Fin n → ℕ) : Fin n → Fin n → Bool := fun i j => (x i).testBit j

lemma vander (P N : Finset (Fin n)) : #{q ∈ P.powerset ×ˢ N.powerset | #q.1 = #q.2} = (#P + #N).choose #P := by
  have : {q ∈ P.powerset ×ˢ N.powerset | #q.1 = #q.2} = (range (#N + 1)).biUnion fun k => P.powersetCard k ×ˢ N.powersetCard k := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨#b, by have := card_le_card h2; omega, ⟨h1, h3⟩, h2, rfl⟩
    · rintro ⟨k, -, ⟨h1, h3⟩, h2, h4⟩; exact ⟨⟨h1, h2⟩, h3.trans h4.symm⟩
  rw [this, card_biUnion]
  · simp_rw [card_product, card_powersetCard]
    rw [Nat.choose_symm_add, Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (#P).choose i * (#N).choose j)]
    refine sum_congr rfl fun k hk => ?_
    rw [Nat.choose_symm (by have := mem_range.mp hk; omega)]
  · intro k _ l _ h
    rw [Function.onFun, disjoint_left]; rintro ⟨a, b⟩ h1 h2
    simp only [mem_product, mem_powersetCard] at h1 h2
    exact h (h1.1.2.symm.trans h2.1.2)

/-- The rows with sign b. -/
def pl (u : Fin n → Option Bool) (b : Bool) : Finset (Fin n) := {i | u i = some b}

lemma mem_pl {u : Fin n → Option Bool} {b : Bool} {i : Fin n} : i ∈ pl u b ↔ u i = some b := by simp [pl]

lemma fiber_val (x : Fin n → ℕ) (K : ℕ) (u : Fin n → Option Bool) :
    #{q : Finset (Fin n) × Finset (Fin n) | Good (table x) ((pl u true, pl u false), q) ∧ q.1 ⊆ ms n K ∧ q.2 ⊆ ms n K} =
      val (cols x u true (ms n K)) (cols x u false (ms n K)) #(pl u true) #(pl u false) := by
  unfold val
  split_ifs with h
  · set P := cols x u true (ms n K); set N := cols x u false (ms n K)
    have ins : {q ∈ P.powerset ×ˢ N.powerset | #q.1 = #q.2} = insert (∅, ∅)
        ({q : Finset (Fin n) × Finset (Fin n) | Good (table x) ((pl u true, pl u false), q) ∧ q.1 ⊆ ms n K ∧ q.2 ⊆ ms n K} : Finset _) := by
      have mP {S : Finset (Fin n)} (b : Bool) : S ⊆ cols x u b (ms n K) ↔ S ⊆ ms n K ∧ ∀ i s, u i = some s → ∀ j ∈ S, table x i j = (s == b) := by
        constructor
        · intro h; exact ⟨fun j hj => (mem_filter.mp (h hj)).1, fun i s hi j hj => (mem_filter.mp (h hj)).2 i s hi⟩
        · rintro ⟨h1, h2⟩ j hj; exact mem_filter.mpr ⟨h1 hj, fun i s hi => h2 i s hi j hj⟩
      ext ⟨a, b⟩
      simp only [mem_filter, mem_product, mem_powerset, mem_insert, mem_univ, true_and, P, N, mP, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
        rcases a.eq_empty_or_nonempty with rfl | ha
        · left; exact ⟨rfl, card_eq_zero.mp (by rw [← h5]; rfl)⟩
        · right
          refine ⟨⟨card_pos.mp h.2, ha, h.1, h5, ?_, ?_, ?_, ?_, ?_, ?_⟩, h1, h3⟩
          · rw [disjoint_left]; intro i h6 h7
            have h6 := mem_pl.mp h6; have h7 := mem_pl.mp h7; rw [h6] at h7; simp at h7
          · rw [disjoint_left]; intro j h6 h7
            obtain ⟨i, hi⟩ := card_pos.mp h.2
            have hi := mem_pl.mp hi
            have e1 := h2 i _ hi j h6; have e2 := h4 i _ hi j h7
            rw [e1] at e2; simp at e2
          · intro i hi j hj; exact h2 i _ (mem_pl.mp hi) j hj
          · intro i hi j hj; exact h4 i _ (mem_pl.mp hi) j hj
          · intro i hi j hj; exact h2 i _ (mem_pl.mp hi) j hj
          · intro i hi j hj; exact h4 i _ (mem_pl.mp hi) j hj
      · rintro (⟨rfl, rfl⟩ | ⟨⟨-, -, -, h5, -, -, g1, g2, g3, g4⟩, h1, h3⟩)
        · simp
        · refine ⟨⟨⟨h1, fun i s hi j hj => ?_⟩, h3, fun i s hi j hj => ?_⟩, h5⟩
          · cases s
            · exact g3 i (mem_pl.mpr hi) j hj
            · exact g1 i (mem_pl.mpr hi) j hj
          · cases s
            · exact g4 i (mem_pl.mpr hi) j hj
            · exact g2 i (mem_pl.mpr hi) j hj
    have := vander P N
    rw [ins, card_insert_of_notMem (by simp only [mem_filter, not_and]; intro _ h; exact absurd h.2.1 (by simp))] at this
    omega
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro q - ⟨⟨h1, -, h2, -⟩, -⟩
    exact h ⟨h2, card_pos.mpr h1⟩

theorem boxes_dfs (hF : ∀ j : Fin n, F.testBit j = true) (x : Fin n → ℕ) (K : ℕ) : dfs n F (List.ofFn x) K K 0 0 =
    #{p : Box (Fin n) | Good (table x) p ∧ p.2.1 ⊆ ms n K ∧ p.2.2 ⊆ ms n K} := by
  rw [dfs_eq hF]
  have fv := fiber_val x K
  unfold pl at fv
  simp_rw [zero_add, ← fv]
  change ∑ u, #{q : Finset (Fin n) × Finset (Fin n) | Good (table x) ((pl u true, pl u false), q) ∧ q.1 ⊆ ms n K ∧ q.2 ⊆ ms n K} = _
  rw [← card_sigma]
  refine card_bij (fun s _ => ((pl s.1 true, pl s.1 false), s.2))
    (fun s hs => ?_) (fun s _ t _ h => ?_) fun p hp => ?_
  · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_sigma.mp hs).2).2⟩
  · obtain ⟨u, q⟩ := s; obtain ⟨v, q'⟩ := t
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, rfl⟩ := h
    have : u = v := by
      funext i
      have e1 := Finset.ext_iff.mp h1 i; have e2 := Finset.ext_iff.mp h2 i
      simp only [mem_pl] at e1 e2
      rcases hu : u i with _ | _ | _ <;> rcases hv : v i with _ | _ | _ <;> simp [hu, hv] at e1 e2 ⊢
    rw [this]
  · obtain ⟨g, k⟩ := (mem_filter.mp hp).2
    let u : Fin n → Option Bool := fun i => if i ∈ p.1.1 then some true else if i ∈ p.1.2 then some false else none
    have dj : ∀ i ∈ p.1.2, i ∉ p.1.1 := fun i h1 h2 => disjoint_left.mp g.2.2.2.2.1 h2 h1
    have e1 : pl u true = p.1.1 := by
      ext i; rw [mem_pl]; simp only [u]; split_ifs with c c' <;> simp [c]
    have e2 : pl u false = p.1.2 := by
      ext i; rw [mem_pl]; simp only [u]; split_ifs with c c'
      · simp only [Option.some.injEq, Bool.true_eq_false, false_iff]; exact fun h => dj i h c
      · simp [c']
      · simp [c']
    refine ⟨⟨u, p.2⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩, ?_⟩
    · simp only [e1, e2]; exact ⟨g, k⟩
    · simp only [e1, e2]

/-- Twice the changes with a given property. -/
lemma double_part (X : Board (Fin n)) (d : ℕ) (hX : Regular X d) (Pr : Board (Fin n) → Prop) :
    #{p ∈ boxes X | Pr (update X p)} = 2 * #{Y ∈ changes X d | Pr Y} := by
  have hm : Set.MapsTo (update X) (↑{p ∈ boxes X | Pr (update X p)}) (↑{Y ∈ changes X d | Pr Y}) := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_filter.mp (mem_coe.mp hp)
    exact mem_coe.mpr (mem_filter.mpr ⟨update_mem X d hX p (mem_filter.mp h1).2, h2⟩)
  rw [card_eq_sum_card_fiberwise hm, Nat.mul_comm]
  refine sum_const_nat fun Y hY => ?_
  obtain ⟨hY, hP⟩ := mem_filter.mp hY
  obtain ⟨p, hp, hpY⟩ := represents X d hX Y hY
  have hf : ({p ∈ boxes X | Pr (update X p)}).filter (fun q => update X q = Y) = {p, doubleFlip p} := by
    ext q
    simp only [boxes, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · exact fun h => double_alternatives hp hpY h.1.1 h.2
    · rintro (rfl | rfl)
      · exact ⟨⟨hp, hpY ▸ hP⟩, hpY⟩
      · exact ⟨⟨doubleFlip_good hp, by rw [doubleFlip_update, hpY]; exact hP⟩, (doubleFlip_update X p).trans hpY⟩
  rw [hf]
  exact card_pair_eq_two_iff.mpr (doubleFlip_ne hp)

theorem all_moves (hF : ∀ j : Fin n, F.testBit j = true) {x : Fin n → ℕ} {d : ℕ} (hX : Regular (table x) d) :
    2 * #(changes (table x) d) = dfs n F (List.ofFn x) F F 0 0 := by
  have f : (ms n F : Finset (Fin n)) = univ := by ext j; simp [ms, hF j]
  rw [boxes_dfs hF, f]
  have := double_part (table x) d hX fun _ => True
  simp only [filter_true] at this
  rw [← this]; congr 1; ext p; simp [boxes]

/-- Moves inside the first e rows and columns. -/
theorem inside_moves (hF : ∀ j : Fin n, F.testBit j = true) {e K : ℕ} (f : ∀ j : Fin n, K.testBit j = decide (j.val < e)) {x : Fin n → ℕ} {d : ℕ} (hX : Regular (table x) d) :
    2 * #{Y ∈ changes (table x) d | ∀ i j : Fin n, ¬ (i.val < e ∧ j.val < e) → Y i j = table x i j} =
      dfs n F (List.ofFn fun i : Fin n => if i.val < e then x i else 0) K K 0 0 := by
  have dp := double_part (table x) d hX fun Y => ∀ i j : Fin n, ¬ (i.val < e ∧ j.val < e) → Y i j = table x i j
  refine Eq.trans (Eq.trans ?_ dp.symm) ?_
  · congr!
  rw [boxes_dfs hF]
  congr 1; ext p
  have tb : ∀ i j, table (fun i : Fin n => if i.val < e then x i else 0) i j = if i.val < e then table x i j else false := by
    intro i j; unfold table; by_cases h : i.val < e
    · simp only [if_pos h]
    · simp only [if_neg h, Nat.zero_testBit]
  simp only [boxes, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨g, h⟩
    have ins : ∀ i j, (i ∈ p.1.1 ∨ i ∈ p.1.2) → (j ∈ p.2.1 ∨ j ∈ p.2.2) → i.val < e ∧ j.val < e := by
      intro i j hi hj; by_contra c
      exact (double_changed _ p i j).mpr ⟨hi, hj⟩ (h i j c)
    obtain ⟨a, ha⟩ := g.1; obtain ⟨b, hb⟩ := g.2.1
    refine ⟨⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, g.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i hi j hj; rw [tb, if_pos (ins i b (.inl hi) (.inl hb)).1]; exact g.2.2.2.2.2.2.1 i hi j hj
    · intro i hi j hj; rw [tb, if_pos (ins i b (.inl hi) (.inl hb)).1]; exact g.2.2.2.2.2.2.2.1 i hi j hj
    · intro i hi j hj; rw [tb, if_pos (ins i b (.inr hi) (.inl hb)).1]; exact g.2.2.2.2.2.2.2.2.1 i hi j hj
    · intro i hi j hj; rw [tb, if_pos (ins i b (.inr hi) (.inl hb)).1]; exact g.2.2.2.2.2.2.2.2.2 i hi j hj
    · intro j hj; exact mem_filter.mpr ⟨mem_univ _, by rw [f]; simpa using (ins a j (.inl ha) (.inl hj)).2⟩
    · intro j hj; exact mem_filter.mpr ⟨mem_univ _, by rw [f]; simpa using (ins a j (.inl ha) (.inr hj)).2⟩
  · rintro ⟨g, h1, h2⟩
    have c8 : ∀ j, j ∈ ms n K → j.val < e := fun j hj => by have := (mem_filter.mp hj).2; rw [f] at this; simpa using this
    obtain ⟨a, ha⟩ := g.1; obtain ⟨b, hb⟩ := g.2.1
    obtain ⟨b', hb'⟩ : p.2.2.Nonempty := card_pos.mp (by rw [← g.2.2.2.1]; exact card_pos.mpr g.2.1)
    have r1 : ∀ i ∈ p.1.1, i.val < e := fun i hi => by
      by_contra c; have := g.2.2.2.2.2.2.1 i hi b hb; rw [tb, if_neg c] at this; simp at this
    have r2 : ∀ i ∈ p.1.2, i.val < e := fun i hi => by
      by_contra c; have := g.2.2.2.2.2.2.2.2.2 i hi b' hb'; rw [tb, if_neg c] at this; simp at this
    refine ⟨⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, g.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i hi j hj; have := g.2.2.2.2.2.2.1 i hi j hj; rwa [tb, if_pos (r1 i hi)] at this
    · intro i hi j hj; have := g.2.2.2.2.2.2.2.1 i hi j hj; rwa [tb, if_pos (r1 i hi)] at this
    · intro i hi j hj; have := g.2.2.2.2.2.2.2.2.1 i hi j hj; rwa [tb, if_pos (r2 i hi)] at this
    · intro i hi j hj; have := g.2.2.2.2.2.2.2.2.2 i hi j hj; rwa [tb, if_pos (r2 i hi)] at this
    · intro i j c; by_contra q
      obtain ⟨hi, hj⟩ := (double_changed _ p i j).mp q
      exact c ⟨hi.elim (r1 i) (r2 i), hj.elim (fun h => c8 j (h1 h)) fun h => c8 j (h2 h)⟩

end
end BallsTwo
