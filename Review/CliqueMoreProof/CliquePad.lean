module

public import Review.CliqueMoreProof.CliqueBuild
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.List.GetD

@[expose] public section
/-!
# Replacing an edge by a vertex, and counting edges, by evaluation
-/
namespace CliqueMore
open Finset

/-- The graph given by a list of rows. -/
def listGraph (L : List ℕ) : SimpleGraph ℕ := lower fun i => L.getD i 0

instance (L : List ℕ) : DecidableRel (listGraph L).Adj := fun i j =>
  inferInstanceAs (Decidable ((lower fun i => L.getD i 0).Adj i j))

section abstract
variable {G H : SimpleGraph ℕ} {U : Finset ℕ} {x y v : ℕ}
open scoped Classical

/-- Replace the edge xy by a new vertex v that sees the common neighbours of x and y. -/
theorem cl_replace (hx : x ∈ U) (hy : y ∈ U) (hv : v ∉ U) (he : G.Adj x y)
    (old : ∀ a ∈ U, ∀ b ∈ U, H.Adj a b ↔ G.Adj a b ∧ ¬(a = x ∧ b = y) ∧ ¬(a = y ∧ b = x))
    (new : ∀ a ∈ U, H.Adj v a ↔ G.Adj x a ∧ G.Adj y a) :
    cl H (insert v U) = cl G U := by
  have hne := he.ne
  set A := U.erase x
  have hA : U = insert x A := (insert_erase hx).symm
  have xA : x ∉ A := notMem_erase x U
  set B := (A.filter (G.Adj x)).erase y
  have hyA : y ∈ A.filter (G.Adj x) := mem_filter.mpr ⟨mem_erase.mpr ⟨hne.symm, hy⟩, he⟩
  have hB : A.filter (G.Adj x) = insert y B := (insert_erase hyA).symm
  have yB : y ∉ B := notMem_erase y _
  have g1 : cl G U = cl G A + (cl G B + cl G (B.filter (G.Adj y))) := by
    conv_lhs => rw [hA]
    rw [cl_insert xA, hB, cl_insert yB]
  have sub : B ⊆ U := fun z hz => mem_of_mem_erase (mem_filter.mp (mem_of_mem_erase hz)).1
  have h1 : cl H A = cl G A := cl_congr fun a ha b hb => by
    rw [old a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)]
    have := ne_of_mem_erase ha
    have := ne_of_mem_erase hb
    tauto
  have h2 : A.filter (H.Adj x) = B := by
    ext z
    simp only [B, mem_erase, mem_filter]
    constructor
    · rintro ⟨hz, h⟩
      have := (old x hx z (mem_of_mem_erase hz)).mp h
      exact ⟨fun e => this.2.1 ⟨rfl, e⟩, hz, this.1⟩
    · rintro ⟨h1, hz, h⟩
      exact ⟨hz, (old x hx z (mem_of_mem_erase hz)).mpr ⟨h, fun e => h1 e.2, fun e => hne e.1⟩⟩
  have h3 : cl H B = cl G B := cl_congr fun a ha b hb => by
    rw [old a (sub ha) b (sub hb)]
    have h1 := ne_of_mem_erase ha
    have h2 := ne_of_mem_erase hb
    tauto
  have h4 : U.filter (H.Adj v) = B.filter (G.Adj y) := by
    ext z
    simp only [B, A, mem_erase, mem_filter]
    constructor
    · rintro ⟨hz, h⟩
      obtain ⟨a, b⟩ := (new z hz).mp h
      exact ⟨⟨b.ne.symm, ⟨a.ne.symm, hz⟩, a⟩, b⟩
    · rintro ⟨⟨_, ⟨_, hz⟩, a⟩, b⟩
      exact ⟨hz, (new z hz).mpr ⟨a, b⟩⟩
  have h5 : cl H (B.filter (G.Adj y)) = cl G (B.filter (G.Adj y)) := cl_congr fun a ha b hb => by
    have ha := (mem_filter.mp ha).1
    have hb := (mem_filter.mp hb).1
    rw [old a (sub ha) b (sub hb)]
    have h1 := ne_of_mem_erase ha
    have h2 := ne_of_mem_erase hb
    tauto
  rw [cl_insert hv, h4, h5, g1]
  conv_lhs => rw [hA]
  rw [cl_insert xA, h2, h1, h3]
  ring

end abstract

/-- All neighbours of v, where the rows of the list start with vertex i. -/
def upward (v : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | i, r :: L => Nat.lor (bif Nat.blt i v then 0 else bif Nat.beq i v then r else
      bif r.testBit v then Nat.pow 2 i else 0) (upward v (i+1) L)

/-- Replace the edge xy, where x < y. -/
def padStep (x y : ℕ) (L : List ℕ) : List ℕ :=
  L.set y (L.getD y 0 ^^^ 2^x) ++ [upward x 0 L &&& upward y 0 L]

/-- Row j has only digits below j. -/
def Low (L : List ℕ) : Prop := ∀ j, L.getD j 0 < 2^j

lemma upward_test (v a i : ℕ) (L : List ℕ) : (upward v i L).testBit a = true ↔
    ∃ k < L.length, (i+k = v ∧ (L.getD k 0).testBit a = true) ∨
      (v < i+k ∧ (L.getD k 0).testBit v = true ∧ a = i+k) := by
  induction L generalizing i with
  | nil => simp [upward]
  | cons r L ih =>
    have head : (bif Nat.blt i v then 0 else bif Nat.beq i v then r else
        bif r.testBit v then Nat.pow 2 i else 0).testBit a = true ↔
        (i = v ∧ r.testBit a = true) ∨ (v < i ∧ r.testBit v = true ∧ a = i) := by
      rcases lt_trichotomy i v with h | rfl | h
      · rw [show Nat.blt i v = true by simpa using h, cond_true, Nat.zero_testBit]
        constructor
        · exact fun h => absurd h (by decide)
        · rintro (h1 | h1) <;> omega
      · rw [show Nat.blt i i = false by rw [Bool.eq_false_iff]; simp, show Nat.beq i i = true by simp,
          cond_false, cond_true]
        exact ⟨fun h => .inl ⟨rfl, h⟩, fun h => h.elim (·.2) fun h => absurd h.1 (lt_irrefl _)⟩
      · rw [show Nat.blt i v = false by rw [Bool.eq_false_iff]; simpa using h.le,
          show Nat.beq i v = false by rw [Bool.eq_false_iff]; simpa using h.ne']
        rw [cond_false, cond_false]
        cases hr : r.testBit v
        · rw [cond_false, Nat.zero_testBit]
          constructor
          · exact fun h => absurd h (by decide)
          · rintro (h1 | h1)
            · omega
            · exact absurd h1.2.1 (by decide)
        · rw [cond_true]
          change (2^i).testBit a = true ↔ _
          rw [Nat.testBit_two_pow, decide_eq_true_eq]
          exact ⟨fun e => .inr ⟨h, rfl, e.symm⟩, fun h1 => h1.elim (by omega) fun h1 => h1.2.2.symm⟩
    change (_ ||| upward v (i+1) L).testBit a = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, head, ih]
    constructor
    · rintro (h | ⟨k, hk, h⟩)
      · exact ⟨0, by simp, by simpa using h⟩
      · refine ⟨k+1, by simpa using hk, ?_⟩
        rw [List.getD_cons_succ, show i+(k+1) = i+1+k by omega]; exact h
    · rintro ⟨k, hk, h⟩
      cases k with
      | zero => exact .inl (by simpa using h)
      | succ k =>
        refine .inr ⟨k, by simpa using hk, ?_⟩
        rwa [List.getD_cons_succ, show i+(k+1) = i+1+k by omega] at h

lemma lt_of_test {r j i : ℕ} (h : r < 2^j) (hi : r.testBit i = true) : i < j :=
  (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ((Nat.ge_two_pow_of_testBit hi).trans_lt h)

lemma upward_adj {L : List ℕ} (h : Low L) {v a : ℕ} (hv : v < L.length) (ha : a < L.length) :
    (upward v 0 L).testBit a = true ↔ (listGraph L).Adj v a := by
  rw [upward_test]
  simp only [zero_add]
  constructor
  · rintro ⟨k, _, ⟨rfl, h1⟩ | ⟨h1, h2, rfl⟩⟩
    · exact .inl ⟨lt_of_test (h _) h1, h1⟩
    · exact .inr ⟨h1, h2⟩
  · rintro (⟨_, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨v, hv, .inl ⟨rfl, h2⟩⟩
    · exact ⟨a, ha, .inr ⟨h1, h2, rfl⟩⟩

lemma upward_lt {L : List ℕ} (h : Low L) (v : ℕ) : upward v 0 L < 2^L.length := by
  apply Nat.lt_pow_two_of_testBit
  intro a ha
  rw [Bool.eq_false_iff]
  intro ht
  obtain ⟨k, hk, ⟨_, h1⟩ | ⟨_, _, h1⟩⟩ := (upward_test ..).mp ht
  · have := lt_of_test (h _) h1; omega
  · omega

theorem padStep_spec {L : List ℕ} (h : Low L) {x y : ℕ} (hxy : x < y) (hy : y < L.length)
    (he : (L.getD y 0).testBit x = true) :
    Low (padStep x y L) ∧ (padStep x y L).length = L.length+1 ∧
      cl (listGraph (padStep x y L)) (range (L.length+1)) = cl (listGraph L) (range L.length) := by
  have len : (L.set y (L.getD y 0 ^^^ 2^x)).length = L.length := List.length_set
  have get (j : ℕ) (hj : j < L.length) : (padStep x y L).getD j 0 =
      if j = y then L.getD y 0 ^^^ 2^x else L.getD j 0 := by
    unfold padStep
    rw [List.getD_append _ _ _ _ (by rwa [len]), List.getD_eq_getElem _ _ (by rwa [len]), List.getElem_set]
    by_cases hc : y = j
    · rw [if_pos hc, if_pos hc.symm]
    · rw [if_neg hc, if_neg (Ne.symm hc), List.getD_eq_getElem _ _ hj]
  have last : (padStep x y L).getD L.length 0 = upward x 0 L &&& upward y 0 L := by
    unfold padStep
    rw [List.getD_append_right _ _ _ _ (by rw [len]), len, Nat.sub_self]; rfl
  have test (j a : ℕ) (hj : j < L.length) : ((padStep x y L).getD j 0).testBit a = true ↔
      (L.getD j 0).testBit a = true ∧ ¬(j = y ∧ a = x) := by
    rw [get j hj]
    split_ifs with hc
    · subst hc
      rw [Nat.testBit_xor, Nat.testBit_two_pow]
      by_cases ha : x = a
      · subst ha; rw [he]; simp
      · simp [ha, Ne.symm ha]
    · simp [hc]
  have hx : x < L.length := hxy.trans hy
  refine ⟨fun j => ?_, by simp [padStep], ?_⟩
  · rcases lt_trichotomy j L.length with hj | rfl | hj
    · rw [get j hj]
      split_ifs with hc
      · subst hc
        exact Nat.xor_lt_two_pow (h _) (Nat.pow_lt_pow_right (by decide) hxy)
      · exact h j
    · rw [last]
      exact Nat.and_le_left.trans_lt (upward_lt h x)
    · rw [List.getD_eq_default _ _ (by simp [padStep]; omega)]; exact Nat.two_pow_pos _
  · rw [range_add_one]
    refine cl_replace (x := x) (y := y) (mem_range.mpr hx) (mem_range.mpr hy) (by simp) (.inr ⟨hxy, he⟩) ?_ ?_
    · intro a ha b hb
      have ha := mem_range.mp ha
      have hb := mem_range.mp hb
      change (_ ∧ ((padStep x y L).getD a 0).testBit b = true) ∨ (_ ∧ ((padStep x y L).getD b 0).testBit a = true) ↔
        ((_ ∧ (L.getD a 0).testBit b = true) ∨ (_ ∧ (L.getD b 0).testBit a = true)) ∧ _
      rw [test a b ha, test b a hb]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨.inl ⟨h1, h2⟩, by omega, h3⟩
        · exact ⟨.inr ⟨h1, h2⟩, fun h => h3 ⟨h.2, h.1⟩, by omega⟩
      · rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, h3, h4⟩
        · exact .inl ⟨h1, h2, h4⟩
        · exact .inr ⟨h1, h2, fun h => h3 ⟨h.2, h.1⟩⟩
    · intro a ha
      have ha := mem_range.mp ha
      rw [← upward_adj h hx ha, ← upward_adj h hy ha, ← Bool.and_eq_true, ← Nat.testBit_and, ← last]
      exact ⟨fun h => h.elim (·.2) fun h => absurd h.1 (by omega), fun h => .inl ⟨ha, h⟩⟩

/-- Several replacements. The result is empty if a pair is not an edge. -/
def padAll : List (ℕ × ℕ) → List ℕ → Option (List ℕ)
  | [], L => some L
  | p :: l, L => bif Nat.blt p.1 p.2 && Nat.blt p.2 L.length && (L.getD p.2 0).testBit p.1 then
      padAll l (padStep p.1 p.2 L) else none

theorem padAll_spec : ∀ {l : List (ℕ × ℕ)} {L K : List ℕ}, Low L → padAll l L = some K →
    Low K ∧ K.length = L.length + l.length ∧ cl (listGraph K) (range K.length) = cl (listGraph L) (range L.length)
  | [], L, K, h, e => by obtain rfl := Option.some.inj e; exact ⟨h, rfl, rfl⟩
  | p :: l, L, K, h, e => by
    unfold padAll at e
    by_cases hc : (Nat.blt p.1 p.2 && Nat.blt p.2 L.length && (L.getD p.2 0).testBit p.1) = true
    · rw [hc, cond_true] at e
      simp only [Bool.and_eq_true, Nat.blt_eq] at hc
      obtain ⟨h1, h2, h3⟩ := padStep_spec h hc.1.1 hc.1.2 hc.2
      obtain ⟨k1, k2, k3⟩ := padAll_spec h1 e
      refine ⟨k1, by rw [k2, h2, List.length_cons]; omega, ?_⟩
      rw [k3, h2, h3]
    · rw [Bool.eq_false_iff.mpr hc, cond_false] at e
      cases e

/-- Check the size of all rows, where the list starts with vertex i. -/
def lowCheck : ℕ → List ℕ → Bool
  | _, [] => true
  | i, r :: L => Nat.blt r (Nat.pow 2 i) && lowCheck (i+1) L

lemma lowCheck_spec : ∀ {i : ℕ} {L : List ℕ}, lowCheck i L = true → ∀ k, L.getD k 0 < 2^(i+k)
  | i, [], _, k => by simp
  | i, r :: L, h, k => by
    simp only [lowCheck, Bool.and_eq_true, Nat.blt_eq] at h
    cases k with
    | zero => simpa using h.1
    | succ k => rw [List.getD_cons_succ, show i+(k+1) = i+1+k by omega]; exact lowCheck_spec h.2 k

/-- Number of pairs without an edge, where the list starts with vertex i. -/
def missing : ℕ → List ℕ → ℕ
  | _, [] => 0
  | i, r :: L => Nat.add (Nat.sub i (ones r)) (missing (Nat.succ i) L)

lemma missing_sum : ∀ (i : ℕ) (L : List ℕ), missing i L = ∑ k ∈ range L.length, (i+k - ones (L.getD k 0))
  | i, [] => by simp [missing]
  | i, r :: L => by
    rw [List.length_cons, sum_range_succ', add_comm]
    change i - ones r + missing (i+1) L = _
    rw [missing_sum (i+1) L]
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    congr 1
    exact sum_congr rfl fun k _ => by rw [show i+(k+1) = i+1+k by omega]

/-- The graph on Fin n given by a list of n rows. -/
def finGraph (L : List ℕ) (n : ℕ) : SimpleGraph (Fin n) := (listGraph L).comap Fin.val

open scoped Classical in
theorem finGraph_count (L : List ℕ) (n : ℕ) :
    #(univ.filter fun S : Finset (Fin n) => (finGraph L n).IsClique (S : Set (Fin n))) =
      cl (listGraph L) (range n) := card_cl _ _ fun _ _ => Iff.rfl

open scoped Classical in
theorem finGraph_missing {L : List ℕ} (h : Low L) (hL : L.length ≤ 2048) :
    #(univ.filter fun p : Fin L.length × Fin L.length => p.1 < p.2 ∧ ¬(finGraph L L.length).Adj p.1 p.2) =
      missing 0 L := by
  rw [missing_sum, ← Fin.sum_univ_eq_sum_range (fun k => 0+k - ones (L.getD k 0)), card_filter,
    Fintype.sum_prod_type_right]
  refine sum_congr rfl fun j _ => ?_
  rw [← card_filter, zero_add]
  have hr : L.getD j 0 < 2^2048 := (h j).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [← card_bits hr]
  have sub : bits (L.getD j 0) ⊆ range j := fun a ha => mem_range.mpr (lt_of_test (h j) (mem_bits.mp ha))
  rw [show j.val - #(bits (L.getD j 0)) = #(range j \ bits (L.getD j 0)) by
    rw [card_sdiff_of_subset sub, card_range]]
  apply card_bij (fun i _ => i.val)
  · intro i hi
    obtain ⟨h1, h2⟩ := (mem_filter.mp hi).2
    refine mem_sdiff.mpr ⟨mem_range.mpr h1, fun hb => h2 (.inr ⟨h1, mem_bits.mp hb⟩)⟩
  · exact fun _ _ _ _ e => Fin.ext e
  · intro a ha
    obtain ⟨h1, h2⟩ := mem_sdiff.mp ha
    have h1 := mem_range.mp h1
    refine ⟨⟨a, h1.trans j.isLt⟩, mem_filter.mpr ⟨mem_univ _, h1, ?_⟩, rfl⟩
    rintro (h3 | h3)
    · exact absurd h3.1 (by change ¬(j.val < a); omega)
    · exact h2 (mem_bits.mpr h3.2)

end CliqueMore
