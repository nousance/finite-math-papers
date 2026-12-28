module

public import Review.CliqueTopologyProof.WalkDefs
public import Review.CliqueTopologyProof.SearchOk
public import Mathlib.Combinatorics.SimpleGraph.Basic

@[expose] public section

/-! # The numbers of the walk through the graphs

`H` is the complement of the graph, `C` is the core, a set without an edge of `H`, and `l` is the list of
the placed points. -/

noncomputable section
namespace CliqueTopology.Walk

open Finset CliqueTopology.Search
open scoped Classical

variable {V : Type*} {H : SimpleGraph V} {C S Q D : Finset V} {l : List V} {x y c : V} {n b : ℕ}

/-- Only the sets of core points of a system are used here, not its order. -/
def sys (H : SimpleGraph V) (C : Finset V) : Sys V V where
  lt _ _ := False
  irrefl _ h := h
  trans _ _ _ h _ := h
  W := ∅
  near p := C.filter (H.Adj p)
  up _ := False
  above p hp := absurd hp (notMem_empty p)
  below p hp := absurd hp (notMem_empty p)
  across p hp := absurd hp (notMem_empty p)
  size S hS _ := by rw [subset_empty.mp hS, card_empty]; exact Nat.zero_le _

/-- No edge of `H` inside of the set. -/
def Ind (H : SimpleGraph V) (S : Finset V) : Prop := ∀ p ∈ S, ∀ q ∈ S, ¬H.Adj p q

/-- The placed neighbours of a point. -/
def nb (H : SimpleGraph V) (l : List V) (x : V) : Finset V := l.toFinset.filter (H.Adj x)

lemma nb_sub : nb H l x ⊆ l.toFinset := filter_subset _ _

lemma Ind.mono (h : Ind H S) (h' : Q ⊆ S) : Ind H Q := fun p hp q hq => h p (h' hp) q (h' hq)

lemma ind_insert (hS : S ⊆ l.toFinset) : Ind H (insert x S) ↔ Ind H S ∧ Disjoint (nb H l x) S := by
  constructor
  · intro h
    refine ⟨h.mono (subset_insert _ _), disjoint_right.mpr fun y hy hy' => ?_⟩
    exact h x (mem_insert_self _ _) y (mem_insert_of_mem hy) (mem_filter.mp hy').2
  · rintro ⟨h, h'⟩ p hp q hq hl
    have key : ∀ y ∈ S, ¬H.Adj x y := fun y hy hy' => disjoint_right.mp h' hy (mem_filter.mpr ⟨hS hy, hy'⟩)
    rcases mem_insert.mp hp with e | hp1 <;> rcases mem_insert.mp hq with e' | hq1
    · subst e; subst e'; exact H.irrefl hl
    · subst e; exact key q hq1 hl
    · subst e'; exact key p hp1 hl.symm
    · exact h p hp1 q hq1 hl

lemma mem_near : c ∈ (sys H C).near x ↔ c ∈ C ∧ H.Adj x c := mem_filter

/-- A core point has a neighbour in a set of placed points. -/
lemma reach_iff (hc : c ∈ C) (hS : S ⊆ l.toFinset) : c ∈ (sys H C).reach S ↔ ¬Disjoint (nb H l c) S := by
  rw [mem_reach, not_disjoint_iff]
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y, mem_filter.mpr ⟨hS hy, (mem_near.mp h).2.symm⟩, hy⟩
  · rintro ⟨y, hy, hy'⟩
    exact ⟨y, hy', mem_near.mpr ⟨hc, (mem_filter.mp hy).2.symm⟩⟩

lemma reach_core : (sys H C).reach S ⊆ C := biUnion_subset.mpr fun _ _ => filter_subset _ _

/-! ## The sums -/

/-- The term of a set. -/
def term (H : SimpleGraph V) (C : Finset V) (n : ℕ) (S : Finset V) : ℕ :=
  if Ind H S then 2^(n - (sys H C).d S) else 0

/-- The sum over all sets of placed points. -/
def total (H : SimpleGraph V) (C : Finset V) (n : ℕ) (l : List V) : ℕ := ∑ S ∈ l.toFinset.powerset, term H C n S

/-- The sum over the sets with a new point. -/
def added (H : SimpleGraph V) (C : Finset V) (n : ℕ) (l : List V) (x : V) : ℕ :=
  ∑ S ∈ l.toFinset.powerset, term H C n (insert x S)

lemma total_cons (hx : x ∉ l) : total H C n (x :: l) = total H C n l + added H C n l x := by
  rw [total, List.toFinset_cons, sum_powerset_insert (by simpa using hx)]
  rfl

lemma term_insert_le : term H C n (insert x S) ≤ term H C n S := by
  rw [term, term]
  by_cases h : Ind H (insert x S)
  · rw [ite_eq_left h, ite_eq_left (h.mono (subset_insert _ _))]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (Sys.d_mono (subset_insert _ _)) _)
  · rw [ite_eq_right h]; exact Nat.zero_le _

lemma added_le : added H C n l x ≤ total H C n l := sum_le_sum fun _ _ => term_insert_le

lemma term_le : term H C n S ≤ 2^n := by
  rw [term]
  split_ifs
  · exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  · exact Nat.zero_le _

/-- With every new point the sum becomes at most twice as large. -/
lemma total_append (n : ℕ) : ∀ (t : List V), (t ++ l).Nodup → total H C n (t ++ l) ≤ 2^t.length * total H C n l
  | [], _ => by simp
  | x :: t, h => by
    obtain ⟨hx, h⟩ := List.nodup_cons.mp h
    have ih := total_append n t h
    have h1 := added_le (H := H) (C := C) (n := n) (l := t ++ l) (x := x)
    have h2 : total H C n (x :: t ++ l) = total H C n (t ++ l) + added H C n (t ++ l) x := total_cons hx
    rw [h2, List.length_cons, pow_succ]
    linarith

/-! ## The fields during a step -/

/-- The value of a field, if of the neighbours of the new point only those in `Q` and `D` are counted. -/
def pval (H : SimpleGraph V) (C : Finset V) (n : ℕ) (Q D S : Finset V) : ℕ :=
  if Ind H S ∧ Disjoint Q S then 2^(n - ((sys H C).d S + #(D \ (sys H C).reach S))) else 0

def part (H : SimpleGraph V) (C : Finset V) (n b : ℕ) (l : List V) (Q D : Finset V) : ℕ := pk b l (pval H C n Q D)

lemma pval_le : pval H C n Q D S ≤ 2^n := by
  rw [pval]
  split_ifs
  · exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  · exact Nat.zero_le _

lemma pval_lt (hb : n+8 ≤ b) : pval H C n Q D S < 2^b :=
  pval_le.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

lemma part_start : pk b l (term H C n) = part H C n b l ∅ ∅ := by
  refine pk_congr fun S _ => ?_
  rw [term, pval, empty_sdiff, card_empty, add_zero]
  simp

/-- A placed point is a neighbour. -/
lemma part_land (hb : n+8 ≤ b) : Nat.land (part H C n b l Q D) (dmask b l {y}) = part H C n b l (insert y Q) D := by
  rw [part, dmask, mask, pk_land (fun S _ => pval_lt hb), part]
  · refine pk_congr fun S _ => ?_
    by_cases h : Disjoint {y} S
    · rw [ite_eq_left h, land_mask (pval_lt hb), pval, pval]
      simp only [insert_eq, disjoint_union_left, h, true_and]
    · have h' : ¬(Ind H S ∧ Disjoint (insert y Q) S) := fun h' => h (disjoint_of_subset_left
        (singleton_subset_iff.mpr (mem_insert_self _ _)) h'.2)
      rw [ite_eq_right h]
      refine (Nat.and_zero _).trans ?_
      rw [pval, ite_eq_right h']
  · intro S _
    have := Nat.two_pow_pos b
    split_ifs <;> omega

/-- A core point in use is a neighbour. -/
lemma part_one (hb : n+8 ≤ b) (hn : #((sys H C).reach l.toFinset) ≤ n) (hD : D ⊆ (sys H C).reach l.toFinset)
    (hc : c ∈ (sys H C).reach l.toFinset) (hc' : c ∉ D) :
    Nat.sub (part H C n b l Q D) (Nat.shiftRight (Nat.land (part H C n b l Q D) (dmask b l (nb H l c))) 1) =
      part H C n b l Q (insert c D) := by
  have e1 : Nat.land (part H C n b l Q D) (dmask b l (nb H l c)) = pk b l (fun S =>
      if c ∈ (sys H C).reach S then 0 else pval H C n Q D S) := by
    rw [part, dmask, mask, pk_land (fun S _ => pval_lt hb)]
    · refine pk_congr fun S hS => ?_
      by_cases h : Disjoint (nb H l c) S
      · rw [ite_eq_left h, land_mask (pval_lt hb), ite_eq_right fun h' => (reach_iff (reach_core hc) hS).mp h' h]
      · rw [ite_eq_right h, ite_eq_left ((reach_iff (reach_core hc) hS).mpr h)]
        exact Nat.and_zero _
    · intro S _
      have := Nat.two_pow_pos b
      split_ifs <;> omega
  -- the exponents do not go below zero
  have room : ∀ S ⊆ l.toFinset, c ∉ (sys H C).reach S →
      (sys H C).d S + #(D \ (sys H C).reach S) + 1 ≤ n ∧
      #(insert c D \ (sys H C).reach S) = #(D \ (sys H C).reach S) + 1 := by
    intro S hS h
    have e : #(insert c D \ (sys H C).reach S) = #(D \ (sys H C).reach S) + 1 := by
      rw [insert_sdiff_of_notMem _ h, card_insert_of_notMem fun h' => hc' (mem_sdiff.mp h').1]
    refine ⟨?_, e⟩
    rw [add_assoc, ← e]
    refine le_trans ?_ hn
    rw [Sys.d, ← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]
    exact card_le_card (union_subset (Sys.reach_mono hS) (insert_subset hc hD))
  have half : ∀ S ⊆ l.toFinset, c ∉ (sys H C).reach S → pval H C n Q D S = 2 * pval H C n Q (insert c D) S := by
    intro S hS h
    obtain ⟨h1, h2⟩ := room S hS h
    rw [pval, pval, h2]
    split_ifs
    · rw [← pow_succ']; congr 1; omega
    · rfl
  rw [e1, pk_shift, part, pk_sub, part]
  · refine pk_congr fun S hS => ?_
    by_cases h : c ∈ (sys H C).reach S
    · rw [ite_eq_left h, Nat.zero_div, Nat.sub_zero, pval, pval, insert_sdiff_of_mem _ h]
    · rw [ite_eq_right h, half S hS h, pow_one]; omega
  · intro S _
    split_ifs
    · exact (Nat.zero_div _).trans_le (Nat.zero_le _)
    · exact Nat.div_le_self _ _
  · intro S hS
    split_ifs with h
    · exact dvd_zero _
    · rw [half S hS h, pow_one]; exact Nat.dvd_mul_right _ _

lemma part_mod (hb : n+8 ≤ b) (h : l.Nodup) (hl : l.length ≤ 7) :
    Nat.mod (part H C n b l Q D) (2^b-1) = ∑ S ∈ l.toFinset.powerset, pval H C n Q D S :=
  pk_mod h (small_sum hb hl h fun _ _ => pval_le)

lemma term_insert (hS : S ⊆ l.toFinset) : term H C n (insert x S) =
    if Ind H S ∧ Disjoint (nb H l x) S then 2^(n - (sys H C).d (insert x S)) else 0 := by
  rw [term]; simp only [ind_insert hS]

/-- During a step the sum is at least the final one. -/
lemma part_ge (hb : n+8 ≤ b) (h : l.Nodup) (hl : l.length ≤ 7) (hQ : Q ⊆ nb H l x) (hD : D ⊆ (sys H C).near x) :
    added H C n l x ≤ Nat.mod (part H C n b l Q D) (2^b-1) := by
  rw [part_mod hb h hl]
  refine sum_le_sum fun S hS => ?_
  rw [term_insert (mem_powerset.mp hS), pval]
  split_ifs with h1 h2 h2
  · refine Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left ?_ _)
    rw [Sys.d_insert]
    exact Nat.add_le_add_left (card_le_card (sdiff_subset_sdiff hD subset_rfl)) _
  · exact absurd ⟨h1.1, disjoint_of_subset_left hQ h1.2⟩ h2
  · exact Nat.zero_le _
  · exact le_rfl

/-- With the new core points the fields are the final ones. -/
lemma part_final (hn : #((sys H C).reach l.toFinset) + #((sys H C).near x \ (sys H C).reach l.toFinset) ≤ n)
    (hS : S ⊆ l.toFinset) : pval H C n (nb H l x) ((sys H C).near x ∩ (sys H C).reach l.toFinset) S =
      term H C n (insert x S) * 2^#((sys H C).near x \ (sys H C).reach l.toFinset) := by
  have h1 := d_new_le (σ := sys H C) (x := x) hS
  have h2 := d_new (σ := sys H C) (x := x) hS
  rw [term_insert hS, pval]
  split_ifs
  · rw [← pow_add]; congr 1; omega
  · rw [zero_mul]

lemma part_shift (hn : #((sys H C).reach l.toFinset) + #((sys H C).near x \ (sys H C).reach l.toFinset) ≤ n) :
    Nat.shiftRight (part H C n b l (nb H l x) ((sys H C).near x ∩ (sys H C).reach l.toFinset))
      #((sys H C).near x \ (sys H C).reach l.toFinset) = pk b l (fun S => term H C n (insert x S)) := by
  rw [part, pk_shift]
  · refine pk_congr fun S hS => ?_
    rw [part_final hn hS, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  · intro S hS
    rw [part_final hn hS]; exact Dvd.intro_left _ rfl

lemma sum_shift (hb : n+8 ≤ b) (h : l.Nodup) (hl : l.length ≤ 7)
    (hn : #((sys H C).reach l.toFinset) + #((sys H C).near x \ (sys H C).reach l.toFinset) ≤ n) :
    Nat.mod (part H C n b l (nb H l x) ((sys H C).near x ∩ (sys H C).reach l.toFinset)) (2^b-1) =
      added H C n l x * 2^#((sys H C).near x \ (sys H C).reach l.toFinset) := by
  rw [part_mod hb h hl, added, sum_mul]
  exact sum_congr rfl fun S hS => part_final hn (mem_powerset.mp hS)

end CliqueTopology.Walk
