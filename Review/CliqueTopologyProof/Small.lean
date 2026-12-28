module

public import Review.CliqueTopologyProof.Basic
public import Review.CliqueMoreProof.CliqueExampleProof

@[expose] public section

/-! # Small cases by evaluation

A graph on `0, …, n-1` is given by the list of the sets of smaller neighbours, as binary digits. An
order in which smaller elements have smaller numbers is given by the list of the sets of elements
below each element. The functions run in the kernel. -/

noncomputable section
namespace CliqueTopology

open Finset CliqueMore
open scoped Classical

/-- The row of vertex `x` in a list, zero beyond its end. -/
def row (L : List ℕ) (x : ℕ) : ℕ := L.getD x 0

/-- The number of cliques of the graph with these rows. -/
def graphCount (n : ℕ) (L : List ℕ) : ℕ := count (row L) 1 n (2^n-1)

theorem graph_mem (n : ℕ) (L : List ℕ) : graphCount n L ∈ CliqueCounts.spectrum n := by
  let H : SimpleGraph (Fin n) := (lower (row L)).comap fun i => i.val
  have h : FiniteMath.Verification.CliqueExamples.cliqueCount H = graphCount n L :=
    cliqueCount_rows H (row L) fun i j => Iff.rfl
  rw [← h]
  refine CliqueCounts.mem_spectrum.mpr ⟨H, ?_⟩
  unfold CliqueCounts.cliques FiniteMath.Verification.CliqueExamples.cliqueCount
  congr

theorem graph_mem_of {n k : ℕ} {L : List ℕ} (h : graphCount n L = k) : k ∈ CliqueCounts.spectrum n :=
  h ▸ graph_mem n L

/-- All lists of `n` rows with row `x` below `2^x`. -/
def allRows : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (allRows n).flatMap fun L => (List.range (2^n)).map fun a => L ++ [a]

lemma mem_allRows {f : ℕ → ℕ} (h : ∀ i, f i < 2^i) (n : ℕ) : (List.range n).map f ∈ allRows n := by
  induction n with
  | zero => simp [allRows]
  | succ n ih =>
    rw [List.range_succ, List.map_append, allRows]
    exact List.mem_flatMap.mpr ⟨_, ih, List.mem_map.mpr ⟨f n, List.mem_range.mpr (h n), rfl⟩⟩

/-- An upper bound for the clique counts on `n` vertices, by looking at all graphs. -/
theorem spectrum_sub {n : ℕ} {S : List ℕ}
    (h : (allRows n).all (fun L => S.elem (graphCount n L)) = true) :
    ∀ y ∈ CliqueCounts.spectrum n, y ∈ S := by
  intro y hy
  obtain ⟨G, rfl⟩ := CliqueCounts.mem_spectrum.mp hy
  let near (x y : ℕ) : Prop := ∃ (hx : x < n) (hy : y < n), G.Adj ⟨x, hx⟩ ⟨y, hy⟩
  let f : ℕ → ℕ := fun x => ∑ y ∈ range x, if near x y then 2^y else 0
  have hf (x y : ℕ) := (sum_test (near x) x y).2
  have hL := List.all_eq_true.mp h _ (mem_allRows (fun i => (sum_test (near i) i 0).1) n)
  have hc : #(CliqueCounts.cliques G) = graphCount n ((List.range n).map f) := by
    have e : ∀ i j : Fin n, G.Adj i j ↔ (lower (row ((List.range n).map f))).Adj i j := by
      intro i j
      have get (x : Fin n) : row ((List.range n).map f) x = f x := by
        rw [row, List.getD_eq_getElem _ _ (by simp)]; simp
      change _ ↔ (_ ∧ _) ∨ (_ ∧ _)
      rw [get, get, hf, hf]
      constructor
      · intro hij
        rcases lt_or_gt_of_ne (fun e => G.ne_of_adj hij (Fin.ext e) : i.val ≠ j.val) with hl | hl
        · exact .inr ⟨hl, hl, j.2, i.2, hij.symm⟩
        · exact .inl ⟨hl, hl, i.2, j.2, hij⟩
      · rintro (⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩)
        · exact h
        · exact h.symm
    rw [graphCount, ← cliqueCount_rows G _ e]
    unfold CliqueCounts.cliques FiniteMath.Verification.CliqueExamples.cliqueCount
    congr
  rw [hc]
  exact List.elem_iff.mp hL

/-- Row `j` lists the elements below `j`. It must have only smaller numbers and be transitive. -/
def isOrder (n : ℕ) (L : List ℕ) : Bool :=
  (List.range n).all fun j => Nat.blt (row L j) (2^j) && (List.range j).all fun i =>
    !(row L j).testBit i || Nat.beq (row L i &&& row L j) (row L i)

/-- The number of antichains of the order with these rows. -/
def orderCount (n : ℕ) (L : List ℕ) : ℕ := count (fun x => 2^x-1-row L x) 1 n (2^n-1)

theorem order_mem {n : ℕ} {L : List ℕ} (h : isOrder n L = true) : orderCount n L ∈ T₀ n := by
  have H : ∀ j < n, row L j < 2^j ∧ ∀ i < j, (row L j).testBit i = true → row L i &&& row L j = row L i := by
    intro j hj
    have h1 := List.all_eq_true.mp h j (List.mem_range.mpr hj)
    rw [Bool.and_eq_true] at h1
    refine ⟨by simpa using h1.1, fun i hi ht => ?_⟩
    have h2 := List.all_eq_true.mp h1.2 i (List.mem_range.mpr hi)
    rw [ht] at h2
    simpa using h2
  have small : ∀ j < n, ∀ i, (row L j).testBit i = true → i < j := by
    intro j hj i hi
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ((Nat.ge_two_pow_of_testBit hi).trans_lt (H j hj).1)
  let P : PartialOrder (Fin n) :=
    { le := fun i j => i = j ∨ (row L j).testBit i = true
      lt := fun i j => (i = j ∨ (row L j).testBit i = true) ∧ ¬(j = i ∨ (row L i).testBit j = true)
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_refl := fun i => .inl rfl
      le_trans := by
        rintro i j k (rfl | hij) (rfl | hjk)
        · exact .inl rfl
        · exact .inr hjk
        · exact .inr hij
        · refine .inr ?_
          have h1 := (H k k.2).2 j (small k k.2 j hjk) hjk
          have h2 := congrArg (Nat.testBit · i) h1
          simp only [Nat.testBit_and, hij, Bool.true_and] at h2
          exact h2
      le_antisymm := by
        rintro i j (rfl | hij) (h | hji)
        · rfl
        · rfl
        · exact h.symm
        · have h1 := small j j.2 i hij
          have h2 := small i i.2 j hji
          omega }
  have hP : ∀ i j : Fin n, P.le i j ↔ i = j ∨ (row L j).testBit i = true := fun _ _ => Iff.rfl
  have hc : antichainCount P = orderCount n L := by
    rw [← clique_eq_antichain, orderCount]
    have e : ∀ i j : Fin n, (incomparable P).Adj i j ↔ (lower fun x => 2^x-1-row L x).Adj i j := by
      have test (x : Fin n) (y : Fin n) : (2^x.val-1-row L x).testBit y = true ↔ y.val < x.val ∧ ¬(row L x).testBit y = true := by
        rw [show 2^x.val-1-row L x = 2^x.val-(row L x+1) by omega, Nat.testBit_two_pow_sub_succ (H x x.2).1]
        simp
      intro i j
      change ¬_ ∧ ¬_ ↔ (_ ∧ _) ∨ (_ ∧ _)
      rw [hP, hP, test, test]
      have s1 := small j j.2 i
      have s2 := small i i.2 j
      rcases lt_trichotomy i.val j.val with hl | hl | hl
      · have : i ≠ j := fun e => by simp [e] at hl
        have h3 : ¬(row L i).testBit j = true := fun h => by have := s2 h; omega
        simp [this, this.symm, h3, hl, not_lt.mpr hl.le]
      · have : i = j := Fin.ext hl
        simp [this]
      · have : i ≠ j := fun e => by simp [e] at hl
        have h3 : ¬(row L j).testBit i = true := fun h => by have := s1 h; omega
        simp [this, this.symm, h3, hl, not_lt.mpr hl.le]
    rw [← cliqueCount_rows (incomparable P) _ e]
    unfold CliqueCounts.cliques FiniteMath.Verification.CliqueExamples.cliqueCount
    congr
  rw [T₀_eq]
  exact ⟨P, hc⟩

theorem order_mem_of {n k : ℕ} {L : List ℕ} (h : isOrder n L = true) (h' : orderCount n L = k) :
    k ∈ T₀ n := h' ▸ order_mem h

/-- Both sets on `n` points equal the list `S`, if all graphs give elements of `S` and each element
of `S` comes from one of the orders. -/
theorem sets_eq {n : ℕ} {S : List ℕ} {W : List (List ℕ)}
    (h : (allRows n).all (fun L => S.elem (graphCount n L)) = true)
    (hW : W.all (isOrder n) = true) (hS : W.map (orderCount n) = S) :
    T₀ n = {y | y ∈ S} ∧ (CliqueCounts.spectrum n : Set ℕ) = {y | y ∈ S} := by
  have h1 : (CliqueCounts.spectrum n : Set ℕ) ⊆ {y | y ∈ S} := fun y hy => spectrum_sub h y hy
  have h2 : {y | y ∈ S} ⊆ T₀ n := by
    intro y hy
    obtain ⟨L, hL, rfl⟩ := List.mem_map.mp (hS ▸ hy : y ∈ W.map (orderCount n))
    exact order_mem (List.all_eq_true.mp hW L hL)
  exact ⟨((T₀_sub n).trans h1).antisymm h2, h1.antisymm (h2.trans (T₀_sub n))⟩

end CliqueTopology
