module

public import Review.CliqueCountProof.CliqueInterval
public import Review.CubeSectionProof.Clique127
public import Mathlib.Data.Finset.Sum

@[expose] public section

/-! # The first missing clique count on nine vertices

Work with cliques, or equivalently with independent sets in the complement.
When a later construction needs a clique of a given size, keep one with the witness.
-/

noncomputable section
namespace CliqueCounts.Small
open Finset
open scoped Classical

variable {V W : Type} {k l n m d e t : ℕ}

/-- All edges between two graphs. -/
private def joined (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj
    | .inl a, .inl b => G.Adj a b
    | .inr a, .inr b => H.Adj a b
    | _, _ => True
  symm := ⟨by rintro (a|a) (b|b) h <;> first | exact h | exact G.adj_symm h | exact H.adj_symm h⟩
  loopless := ⟨by rintro (a|a) h; exacts [G.irrefl h, H.irrefl h]⟩

private lemma joined_clique {G : SimpleGraph V} {H : SimpleGraph W}
    {A : Finset V} {B : Finset W}
    (ha : G.IsClique (A : Set V)) (hb : H.IsClique (B : Set W)) :
    (joined G H).IsClique ((A.disjSum B : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
  rintro (a|a) hx (b|b) hy h
  · exact ha (inl_mem_disjSum.mp hx) (inl_mem_disjSum.mp hy) (fun e => h (by rw [e]))
  · trivial
  · trivial
  · exact hb (inr_mem_disjSum.mp hx) (inr_mem_disjSum.mp hy) (fun e => h (by rw [e]))

private lemma joined_count [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    #(cliques (joined G H)) = #(cliques G) * #(cliques H) := by
  rw [← card_product]
  symm
  refine card_bij (fun p _ => p.1.disjSum p.2) ?_ ?_ ?_
  · intro p hp
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    exact mem_cliques.mpr (joined_clique (mem_cliques.mp ha) (mem_cliques.mp hb))
  · intro p _ q _ h
    exact Prod.ext (disjSum_inj.mp h).1 (disjSum_inj.mp h).2
  · intro S hs
    have hc := mem_cliques.mp hs
    refine ⟨(S.toLeft, S.toRight), mem_product.mpr ⟨mem_cliques.mpr ?_, mem_cliques.mpr ?_⟩,
      toLeft_disjSum_toRight⟩
    · exact fun a ha b hb h =>
        hc (mem_toLeft.mp ha) (mem_toLeft.mp hb) (fun e => h (Sum.inl.inj e))
    · exact fun a ha b hb h =>
        hc (mem_toRight.mp ha) (mem_toRight.mp hb) (fun e => h (Sum.inr.inj e))

/-- Add a vertex whose neighbourhood is exactly A. -/
private def extra (G : SimpleGraph V) (A : Finset V) : SimpleGraph (Option V) where
  Adj
    | some x, some y => G.Adj x y
    | none, some x => x ∈ A
    | some x, none => x ∈ A
    | none, none => False
  symm := ⟨by rintro (_|a) (_|b) h <;> first | exact h | exact G.adj_symm h⟩
  loopless := ⟨by rintro (_|a) h; exacts [h, G.irrefl h]⟩

private lemma extra_clique {G : SimpleGraph V} {A C : Finset V}
    (hc : G.IsClique (C : Set V)) :
    (extra G A).IsClique (↑(C.map Function.Embedding.some) : Set (Option V)) := by
  intro x hx y hy h
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
  exact hc ha hb (fun e => h (by rw [e]))

private lemma num_contained [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    Deletion.num G S = #(contained G S) := by
  have e : Deletion.family G S = contained G S := by ext; simp [and_comm]
  rw [Deletion.num, e]

private lemma extra_count [Fintype V] {G : SimpleGraph V} {A : Finset V}
    (ha : G.IsClique (A : Set V)) :
    #(cliques (extra G A)) = #(cliques G) + 2^#A := by
  let H := extra G A
  have h := Deletion.split_count H (mem_univ none)
  have hu : contained H univ = cliques H := by ext; simp
  have hu' (i : DecidableEq (Option V)) :
      @Finset.erase _ i univ none = univ.map Function.Embedding.some := by
    ext x
    cases x <;> simp
  have hr : Deletion.rest H univ none = A.map Function.Embedding.some := by
    ext x
    cases x <;> simp [Deletion.rest, H, extra]
  have ho : #(contained H (univ.map Function.Embedding.some)) = #(cliques G) :=
    induced_count _ (fun _ _ => Iff.rfl)
  rw [num_contained, num_contained, num_contained, hu, hu', ho, hr,
    complete_count (extra_clique (A := A) ha), card_map] at h
  exact h

/-- There is a graph on k vertices with n cliques, one of size d. -/
private def Attains (k n d : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (C : Finset V),
    Fintype.card V = k ∧ #(cliques G) = n ∧ #C = d ∧ G.IsClique (C : Set V)

private lemma Attains.mem (h : Attains k n d) : n ∈ spectrum k := by
  obtain ⟨V, inst, G, C, hk, hn, -⟩ := h
  exact graph_mem G hk hn

private lemma Attains.of_mem (h : n ∈ spectrum k) : Attains k n 0 := by
  obtain ⟨G, hn⟩ := mem_spectrum.mp h
  exact ⟨Fin k, inferInstance, G, ∅, Fintype.card_fin k, hn, rfl, by simp⟩

private lemma Attains.complete (k : ℕ) : Attains k (2^k) k := by
  have hc : (⊤ : SimpleGraph (Fin k)).IsClique (↑(univ : Finset (Fin k)) : Set (Fin k)) :=
    fun _ _ _ _ h => h
  refine ⟨Fin k, inferInstance, ⊤, univ, Fintype.card_fin k, ?_, by simp, hc⟩
  simpa [contained] using complete_count hc

private lemma Attains.mul (a : Attains k n d) (b : Attains l m e) :
    Attains (k+l) (n*m) (d+e) := by
  obtain ⟨V, i, G, A, rfl, rfl, rfl, ha⟩ := a
  obtain ⟨W, j, H, B, rfl, rfl, rfl, hb⟩ := b
  exact ⟨V ⊕ W, inferInstance, joined G H, A.disjSum B, Fintype.card_sum,
    joined_count G H, card_disjSum A B, joined_clique ha hb⟩

private lemma Attains.more (a : Attains k n d) (ht : t ≤ d) :
    Attains (k+1) (n+2^t) d := by
  obtain ⟨V, i, G, C, rfl, rfl, rfl, hc⟩ := a
  obtain ⟨A, ha, rfl⟩ := exists_subset_card_eq ht
  exact ⟨Option V, inferInstance, extra G A, C.map Function.Embedding.some, Fintype.card_option,
    extra_count (hc.subset (coe_subset.mpr ha)), card_map _, extra_clique hc⟩

/-! ## A finite certificate for the initial intervals

The certificate tests natural numbers alone. The parameters `a`, `p`, `q`
describe adding `a` vertices and sending `x` to `x*p+q`.
We take q=0 for joins and q=1 to append an isolated vertex after the join.
The remaining five counts need a neighbourhood with two to four vertices.
-/

/-- Right ends of the intervals we construct, with zero outside the table. -/
def bound : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 6
  | 4 => 10
  | 5 => 18
  | 6 => 28
  | 7 => 46
  | 8 => 64
  | 9 => 126
  | _ => 0

private abbrev Step (k n a p q : ℕ) :=
  0 < a ∧ a ≤ k ∧ k-a < (n-q)/p ∧ (n-q)/p ≤ bound (k-a) ∧ n = (n-q)/p*p+q

private abbrev Star (k n t : ℕ) :=
  4 ≤ k ∧ t ≤ k-3 ∧ n = 3 * (2^(k-4)+1) + 2^t

private abbrev Covered (k n : ℕ) :=
  n = k+1 ∨ Step k n 1 1 1 ∨ Step k n 1 2 0 ∨
  Step k n 2 2 1 ∨ Step k n 3 4 1 ∨ Step k n 4 8 1 ∨
  Step k n 2 3 0 ∨ Step k n 3 5 0 ∨ Step k n 4 7 0 ∨
  Star k n 2 ∨ Star k n 3 ∨ Star k n 4

private theorem certificate :
    ∀ k : Fin 10, ∀ i : Fin (bound k - k.val), Covered k (k.val+1+i.val) := by
  decide

private lemma step {a p q : ℕ} (ih : ∀ j < k, Initial j (bound j))
    (hp : Attains a p d) (hq : q ≤ 1) (hs : Step k n (a+q) p q) :
    n ∈ spectrum k := by
  obtain ⟨hpos, hle, lo, hi, eq⟩ := hs
  have h := (Attains.of_mem (ih (k-(a+q)) (by omega) _ lo hi)).mul hp
  rw [eq]
  rcases Nat.eq_zero_or_pos q with rfl|h1
  · rw [show k-(a+0)+a = k by omega] at h
    exact h.mem
  · have e : q = 1 := by omega
    subst q
    have r := (h.more (Nat.zero_le _)).mem
    rw [show k-(a+1)+a+1 = k by omega] at r
    exact r

/-- In the complement, take an edge and a star, then a vertex whose non-neighbours
are t independent vertices chosen among one endpoint of the edge and the leaves. -/
private lemma star (hs : Star k n t) : n ∈ spectrum k := by
  obtain ⟨hk, ht, rfl⟩ := hs
  have edge : Attains 2 3 1 := (Attains.complete 1).more (Nat.zero_le _)
  have leaves := (Attains.complete (k-4)).more (Nat.zero_le _)
  have h := ((edge.mul leaves).more (show t ≤ 1+(k-4) by omega)).mem
  rw [show 2+(k-4+1)+1 = k by omega] at h
  exact h

/-- All initial intervals in the table, also including k = 0. -/
theorem initial {k : ℕ} (hk : k ≤ 9) : Initial k (bound k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have previous (j : ℕ) (hj : j < k) : Initial j (bound j) := ih j hj (by omega)
    intro n hn h
    have hc : Covered k n := by
      have e : k+1+(n-(k+1)) = n := by omega
      exact e ▸ certificate ⟨k, by omega⟩ ⟨n-(k+1), by change n-(k+1) < bound k-k; omega⟩
    rcases hc with rfl|h|h|h|h|h|h|h|h|h|h|h
    · exact minimum_mem _
    · exact step previous (Attains.complete 0) le_rfl h
    · exact step previous (Attains.complete 1) (Nat.zero_le _) h
    · exact step previous (Attains.complete 1) le_rfl h
    · exact step previous (Attains.complete 2) le_rfl h
    · exact step previous (Attains.complete 3) le_rfl h
    · exact step previous (Attains.of_mem (minimum_mem 2)) (Nat.zero_le _) h
    · have five : Attains 3 5 2 := (Attains.complete 2).more (Nat.zero_le _)
      exact step previous five (Nat.zero_le _) h
    · have six : Attains 3 6 1 := (Attains.of_mem (minimum_mem 2)).mul (Attains.complete 1)
      have seven : Attains 4 7 1 := six.more (Nat.zero_le _)
      exact step previous seven (Nat.zero_le _) h
    · exact star h
    · exact star h
    · exact star h

-- Prevent elaboration from expanding the set of graphs on nine vertices.
attribute [local irreducible] CliqueCounts.spectrum CliqueCounts.endpoint

/-- Every count from 10 through 126 occurs on nine vertices. -/
theorem nine {n : ℕ} (lo : 10 ≤ n) (hi : n ≤ 126) : n ∈ spectrum 9 :=
  initial (by decide : 9 ≤ 9) n lo hi

/-- In smaller dimensions the initial interval contains the entire range in question. -/
theorem smaller {k n : ℕ} (hk : k ≤ 8) (lo : k+1 ≤ n) (hi : 4*n ≤ 2^k) :
    n ∈ spectrum k := by
  have table : ∀ j : Fin 9, 2^j.val ≤ 4*bound j := by decide
  have h : 2^k ≤ 4*bound k := table ⟨k, by omega⟩
  exact initial (by omega : k ≤ 9) n lo (by omega)

/-- The next count is excluded, so the upper endpoint is exact. -/
theorem endpoint_nine : endpoint 9 = 126 := by
  apply Nat.le_antisymm _ (initial (by decide : 9 ≤ 9)).le
  by_contra! h
  exact Deletion.not_in_spectrum (initial_endpoint 9 127 (by decide) h)

end CliqueCounts.Small
