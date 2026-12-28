module

public import Review.CliqueCountProof.CliquePrice

@[expose] public section
/-!
# Finite upper bound for the range of all clique counts

A scale parameter s and a number of scales t suffice to bound the number
of integers attained by graphs on n vertices. No graph is supplied to the
statement. All hypotheses of the finite bound are integer inequalities.
-/
noncomputable section
namespace CliqueCounts
open Finset
open scoped Classical

/-- All numbers of cliques, including the empty clique, on n vertices. -/
def spectrum (n : ℕ) : Finset ℕ :=
  univ.image fun G : SimpleGraph (Fin n) => #(cliques G)

@[simp] theorem mem_spectrum {n y : ℕ} :
    y ∈ spectrum n ↔ ∃ G : SimpleGraph (Fin n), #(cliques G) = y := by
  simp [spectrum]

theorem pos_cliques {V : Type*} [Fintype V] (G : SimpleGraph V) : 0 < #(cliques G) :=
  card_pos.mpr ⟨∅, by simp⟩

def cut (s i : ℕ) := 2^((11+i)*s)

private lemma cut_next (s i : ℕ) : cut s (i+1) = cut s i * 2^s := by
  unfold cut
  rw [←pow_add]
  congr 1
  ring

private lemma cut_eq (s i : ℕ) : cut s (i+1) = (2^s)^12 * 2^(s*i) := by
  unfold cut
  rw [← pow_mul,←pow_add]
  congr 1
  ring

private lemma load {s D t : ℕ}
    (h : 2*(s+4)*D + s^2*t < s^2*t^2) :
    (s+1)*D + 3*D < s * ∑ i ∈ range t, s*i := by
  have ht : 2*s*(∑ i ∈ range t, s*i) + s^2*t = s^2*t^2 := by
    clear h
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ]
      calc
        _ = 2*s*(∑ i ∈ range t, s*i) + s^2*t + s^2*(2*t+1) := by ring
        _ = _ := by rw [ih]; ring
  rw [← ht] at h
  rw [mul_assoc 2 s,show 2*(s+4)*D = 2*((s+1)*D+3*D) by ring] at h
  omega

def collection (n D s t : ℕ) :=
  (range t).biUnion fun i =>
    prefixValues (Fin n) (3*D) (s*i) (cut s (i+1)/(16*s)) (cut s (i+1))

private lemma encode_cut {V : Type*} [Fintype V] {G : SimpleGraph V} {C : Finset V}
    (hc : G.IsClique (C : Set V)) {p q w m F : ℕ}
    (pq : p ≤ q) (hq : q ≤ Fintype.card V) (hw : #(Cᶜ) ≤ w)
    (hm : #(middle G C p q) ≤ m) (he : mass G C p ≤ F) :
    #(cliques G) ∈ prefixValues V w m F q := by
  refine encode_prefix hc hq hw (middle G C p q) sdiff_subset hm ?_
  unfold middle
  rw [Finset.sdiff_sdiff_eq_self (active_mono G C pq)]
  exact he

private lemma in_collection {n D s t : ℕ} (hs : 0 < s) (hD : D ≤ (2^s)^2)
    (fit : 2^((11+t)*s) ≤ n) (gap : 16*s^3*t < 2^s)
    (work : 2*(s+4)*D + s^2*t < s^2*t^2)
    (G : SimpleGraph (Fin n)) (large : 2^(n-D) < #(cliques G)) :
    #(cliques G) ∈ collection n D s t := by
  obtain ⟨C,hC,mx⟩ := exists_max_image (cliques G) card (card_pos.mp (pos_cliques G))
  have hc := mem_cliques.mp hC
  have large : 2^(Fintype.card (Fin n)-D) < #(cliques G) := by simpa using large
  have hw := small_exterior hc mx large
  have hd : D+1 ≤ cut s 0 := by
    apply Nat.lt_of_le_of_lt hD
    rw [←pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hh := (card_le_card (expensive_anti G C hd)).trans (few_expensive hc large)
  have room (i : ℕ) (hi : i < t) : s*(s*i)*(16*s)+1 ≤ 2^s := by
    have eq : s*(s*i)*(16*s) = 16*s^3*i := by ring
    rw [eq]
    exact (Nat.mul_le_mul_left _ hi.le).trans_lt gap
  have tot := (Nat.add_le_add (Nat.mul_le_mul_left (s+1) hh) hw).trans_lt (load work)
  obtain ⟨i,hi,hm,he⟩ := find_scale G C (cut s) (fun i => s*i)
    (2^s) (16*s) s t (Nat.two_pow_pos _) (by omega) (Nat.two_pow_pos _) (cut_next s) room tot
  refine mem_biUnion.mpr ⟨i,mem_range.mpr hi,?_⟩
  have hq : cut s (i+1) ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.add_le_add_left hi 11))).trans fit
  refine encode_cut hc ?_ hq hw hm he
  rw [cut_next]
  exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

theorem upper_window {n D s t : ℕ} (hs : 0 < s) (hn : n < 2^(2^s))
    (hD : D ≤ (2^s)^2) (fit : 2^((11+t)*s) ≤ n) (gap : 16*s^3*t < 2^s)
    (work : 2*(s+4)*D + s^2*t < s^2*t^2) :
    #(spectrum n) ≤ 2^(n-D+1) := by
  have small : #(collection n D s t) ≤ 2^(n-D) := by
    have ht : t ≤ 2^s :=
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide : 0 < 16) (Nat.pow_pos hs))).trans gap.le
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos s)
    refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
    rw [sum_mul]
    calc
      _ ≤ ∑ _i ∈ range t, 2^(n-D) := by
        refine sum_le_sum fun i hi => one_scale hs hn hD (cut_eq s i) ?_
        exact (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _
          (Nat.add_le_add_left (mem_range.mp hi) 11))).trans fit
      _ ≤ _ := by
        rw [sum_const,card_range,smul_eq_mul,mul_comm]
        exact Nat.mul_le_mul_left _ ht
  have sub : spectrum n ⊆ Icc 1 (2^(n-D)) ∪ collection n D s t := by
    intro y hy
    obtain ⟨G,rfl⟩ := mem_spectrum.mp hy
    exact mem_union.mpr ((le_or_gt _ _).imp (fun h => mem_Icc.mpr ⟨pos_cliques G,h⟩)
      (in_collection hs hD fit gap work G))
  refine ((card_le_card sub).trans (card_union_le ..)).trans ?_
  rw [Nat.card_Icc,pow_succ, Nat.add_sub_cancel]
  omega

end CliqueCounts
