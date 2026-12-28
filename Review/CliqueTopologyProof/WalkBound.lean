module

public import Review.CliqueTopologyProof.WalkPrune

@[expose] public section

/-! # A bound for the states of the shorter walk

The shorter walk looks only at graphs in which every core point has a neighbour among the placed points. If
a state has `r` points that are neither placed nor core points in use, then each of them still costs a factor.
So the sum of the state must be larger than for the other graphs. -/

noncomputable section
namespace CliqueTopology.Walk

open Finset CliqueTopology.Search
open scoped Classical

variable {V : Type*} {H : SimpleGraph V} {C S L' : Finset V} {l L : List V} {x : V} {n : ℕ}

/-! ## The sums as numbers of independent sets -/

/-- The independent sets with a given part outside of the core. -/
lemma cnt_fibre (hC : Ind H C) (hd : Disjoint C L') (hS : S ⊆ L') :
    #(((C ∪ L').powerset.filter (Ind H)).filter fun T => T ∩ L' = S) = if Ind H S then 2^(#C - (sys H C).d S) else 0 := by
  split_ifs with hi
  · rw [Sys.d, ← card_sdiff_of_subset reach_core, ← card_powerset]
    symm
    refine card_bij (fun K _ => S ∪ K) ?_ ?_ ?_
    · intro K hK
      have hK := mem_powerset.mp hK
      have hKC : K ⊆ C := hK.trans sdiff_subset
      refine mem_filter.mpr ⟨mem_cnt.mpr ⟨union_subset (hS.trans subset_union_right) (hKC.trans subset_union_left), ?_⟩, ?_⟩
      · have key : ∀ p ∈ S, ∀ q ∈ K, ¬H.Adj p q := fun p hp q hq h =>
          (mem_sdiff.mp (hK hq)).2 (mem_reach.mpr ⟨p, hp, mem_near.mpr ⟨hKC hq, h⟩⟩)
        intro p hp q hq h
        rcases mem_union.mp hp with h1 | h1 <;> rcases mem_union.mp hq with h2 | h2
        · exact hi p h1 q h2 h
        · exact key p h1 q h2 h
        · exact key q h2 p h1 h.symm
        · exact hC p (hKC h1) q (hKC h2) h
      · rw [union_inter_distrib_right, inter_eq_left.mpr hS,
          disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left hKC hd), union_empty]
    · intro K hK K' hK' e
      have h : ∀ K ∈ (C \ (sys H C).reach S).powerset, (S ∪ K) ∩ C = K := fun K hK => by
        rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left hS hd.symm), empty_union,
          inter_eq_left.mpr ((mem_powerset.mp hK).trans sdiff_subset)]
      have e : S ∪ K = S ∪ K' := e
      rw [← h K hK, e, h K' hK']
    · intro T hT
      obtain ⟨h1, h2⟩ := mem_filter.mp hT
      obtain ⟨h1, h3⟩ := mem_cnt.mp h1
      refine ⟨T ∩ C, mem_powerset.mpr fun c hc => ?_, ?_⟩
      · obtain ⟨h4, h5⟩ := mem_inter.mp hc
        refine mem_sdiff.mpr ⟨h5, fun h => ?_⟩
        obtain ⟨p, hp, h6⟩ := mem_reach.mp h
        exact h3 p (mem_inter.mp (h2 ▸ hp)).1 c h4 (mem_near.mp h6).2
      · rw [← h2, ← inter_union_distrib_left, union_comm L' C, inter_eq_left.mpr h1]
  · refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun T hT e => hi ?_)
    exact (mem_cnt.mp hT).2.mono (e ▸ inter_subset_left)

/-- The sum of a state is a multiple of the number of independent sets of the core and the placed points. -/
theorem total_cnt (hC : Ind H C) (hd : Disjoint C l.toFinset) (hn : #C ≤ n) :
    2^#C * total H C n l = 2^n * cnt H (C ∪ l.toFinset) := by
  rw [cnt, card_eq_sum_card_fiberwise (f := fun T => T ∩ l.toFinset) (t := l.toFinset.powerset)
    fun T _ => mem_powerset.mpr inter_subset_right, total, mul_sum, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [cnt_fibre hC hd (mem_powerset.mp hS), term]
  split_ifs
  · have h1 : (sys H C).d S ≤ #C := card_le_card reach_core
    rw [← pow_add, ← pow_add]; congr 1; omega
  · rfl

theorem added_cnt (hC : Ind H C) (hd : Disjoint C (x :: l).toFinset) (hn : #C ≤ n) (hx : x ∉ l) :
    2^#C * added H C n l x = 2^n * cnt H (off H (C ∪ l.toFinset) x) := by
  have hd' : x ∉ C ∧ Disjoint C l.toFinset := by rwa [List.toFinset_cons, disjoint_insert_right] at hd
  have h1 := total_cnt hC hd hn
  have h2 := total_cnt hC hd'.2 hn
  have h3 : x ∉ C ∪ l.toFinset := fun h => (mem_union.mp h).elim hd'.1 fun h => hx (by simpa using h)
  rw [total_cons hx, List.toFinset_cons, union_insert, cnt_insert h3, mul_add, mul_add, h2] at h1
  exact Nat.add_left_cancel h1

/-! ## One more point -/

/-- With a point of largest degree that has a neighbour, as in `Greedy`, the sum grows at most by the factor 9/5. -/
theorem added_share (hC : Ind H C) (hd : Disjoint C (x :: l).toFinset) (hn : #C ≤ n) (h15 : #C + l.length ≤ 14)
    (g : Greedy H C (x :: l)) : 5 * added H C n l x ≤ 4 * total H C n l := by
  obtain ⟨hx, pos, core, old, _⟩ := g
  have hd' : x ∉ C ∧ Disjoint C l.toFinset := by rwa [List.toFinset_cons, disjoint_insert_right] at hd
  have deg : ∀ y, #((C ∪ l.toFinset).filter (H.Adj y)) = pdeg H C l y := fun y => degree_split hd'.2 rfl
  have h : 5 * cnt H (off H (C ∪ l.toFinset) x) ≤ 4 * cnt H (C ∪ l.toFinset) := by
    refine share ?_ (by rwa [deg]) fun v hv ha => ?_
    · exact (card_union_le _ _).trans ((Nat.add_le_add_left (List.toFinset_card_le l) _).trans h15)
    · rw [deg, deg]
      rcases mem_union.mp hv with hv | hv
      · have h1 := core v hv
        have h2 : #((sys H C).near v) = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun q hq => hC v hv q hq)
        rw [nb_card hx, ite_eq_left ha.symm] at h1
        rw [pdeg, h2, zero_add]; exact h1
      · have h1 := old v (by simpa using hv)
        rwa [pdeg, nb_card hx, ite_eq_left ha.symm, ← add_assoc] at h1
  refine Nat.le_of_mul_le_mul_left (?_ : 2^#C * _ ≤ 2^#C * _) (Nat.two_pow_pos _)
  rw [mul_left_comm, added_cnt hC hd hn hx, mul_left_comm (2^#C), total_cnt hC hd'.2 hn, mul_left_comm, mul_left_comm 4]
  exact Nat.mul_le_mul_left _ h

/-- The new core points of `x`. -/
def newCore (H : SimpleGraph V) (C : Finset V) (l : List V) (x : V) : ℕ :=
  #((sys H C).near x \ (sys H C).reach l.toFinset)

lemma reach_new : #((sys H C).reach (x :: l).toFinset) = #((sys H C).reach l.toFinset) + newCore H C l x := by
  rw [List.toFinset_cons, Sys.reach_insert, ← sdiff_union_self_eq_union, card_union_of_disjoint sdiff_disjoint, add_comm]
  rfl

lemma room_core : #((sys H C).reach l.toFinset) + newCore H C l x ≤ #C := by
  rw [← reach_new]; exact card_le_card reach_core

/-- Each new core point halves the sum of the sets with `x`. -/
theorem added_fresh (hn : #C ≤ n) : added H C n l x * 2^newCore H C l x ≤ total H C n l := by
  rw [added, total, sum_mul]
  refine sum_le_sum fun S hS => ?_
  rw [newCore, ← part_final (room_core.trans hn) (mem_powerset.mp hS), pval, term]
  split_ifs with h1 h2 h2
  · exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (Nat.le_add_right _ _) _)
  · exact absurd h1.1 h2
  · exact Nat.zero_le _
  · exact le_rfl

/-! ## The bound -/

/-- What the numbers `u r` must satisfy. A state with `r` unused points and `s` placed points is looked at only if
its sum is at least `2^s * u r`. -/
structure Table (f n : ℕ) (u : ℕ → ℕ) : Prop where
  start : u 0 ≤ f
  one : ∀ r < n, 9*u (r+1) ≤ 10*u r
  more : ∀ g < n, ∀ r < n, 1 ≤ g → (2^g+1)*u (r+1+g) ≤ 2^(g+1)*u r

/-- The points that are neither placed nor core points in use. -/
def unused (H : SimpleGraph V) (C : Finset V) (n : ℕ) (l : List V) : ℕ := n - (l.length + #((sys H C).reach l.toFinset))

/-- What is known of a graph with all its placed points. -/
structure Whole (H : SimpleGraph V) (C : Finset V) (n f : ℕ) (L : List V) : Prop where
  ind : Ind H C
  dis : Disjoint C L.toFinset
  card : #C + L.length = n
  greedy : Greedy H C L
  many : f * 2^L.length ≤ total H C n L
  full : (sys H C).reach L.toFinset = C

lemma unused_cons (h : #C + (l.length+1) ≤ n) : unused H C n l = unused H C n (x :: l) + 1 + newCore H C l x := by
  have h1 := room_core (H := H) (C := C) (l := l) (x := x)
  rw [unused, unused, reach_new, List.length_cons]
  omega

theorem state_bound {f : ℕ} {u : ℕ → ℕ} (hu : Table f n u) (h15 : n ≤ 15) (w : Whole H C n f L) :
    ∀ t l : List V, t ++ l = L → 2^l.length * u (unused H C n l) ≤ total H C n l := by
  intro t
  induction t using List.reverseRecOn with
  | nil =>
    rintro l rfl
    have h1 : unused H C n ([] ++ l) = 0 := by rw [unused, w.full, add_comm, w.card, Nat.sub_self]
    rw [List.nil_append] at h1
    have h2 := w.many
    rw [List.nil_append] at h2
    rw [h1, mul_comm]
    exact (Nat.mul_le_mul_right _ hu.start).trans h2
  | append_singleton t x ih =>
    intro l ht
    have ht : t ++ (x :: l) = L := by rw [← ht]; simp
    have ih := ih (x :: l) ht
    have g1 : Greedy H C (x :: l) := Greedy.tail (t := t) (ht ▸ w.greedy)
    have len : #C + (l.length+1) ≤ n := by
      have := w.card; rw [← ht, List.length_append, List.length_cons] at this; omega
    have dis : Disjoint C (x :: l).toFinset := disjoint_of_subset_right (fun y hy => by
      rw [List.mem_toFinset] at hy ⊢; rw [← ht]; exact List.mem_append_right _ hy) w.dis
    have hr := unused_cons (H := H) (x := x) len
    have lt : unused H C n (x :: l) < n := by rw [unused, List.length_cons]; omega
    rw [total_cons g1.1, List.length_cons, pow_succ] at ih
    rcases Nat.eq_zero_or_pos (newCore H C l x) with h0 | h0
    · rw [h0, add_zero] at hr
      have h1 := hu.one _ lt
      rw [← hr] at h1
      have h2 := added_share w.ind dis (n := n) (by omega) (by omega) g1
      have h3 := Nat.mul_le_mul_left (2^l.length) h1
      nlinarith
    · have h1 := hu.more _ (by have := room_core (H := H) (C := C) (l := l) (x := x); omega) _ lt h0
      rw [← hr] at h1
      have h2 := added_fresh (H := H) (C := C) (l := l) (x := x) (n := n) (by omega)
      have h3 := Nat.mul_le_mul_left (2^l.length) h1
      have h4 := Nat.mul_le_mul_left (2^newCore H C l x) ih
      rw [pow_succ] at h3
      refine Nat.le_of_mul_le_mul_left (?_ : (2^newCore H C l x + 1) * _ ≤ (2^newCore H C l x + 1) * _) (Nat.succ_pos _)
      nlinarith

end CliqueTopology.Walk
