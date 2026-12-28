module

public import Review.CliqueTopologyProof.WalkSound
public import Review.CliqueTopologyProof.Small
public import Review.CliqueTopologyProof.SmallOrders

@[expose] public section

/-! # The sizes for a small number of points

The set for `n` points is given by the first missing number `f` and the list of the larger sizes. Orders
for them come from orders on one point less, or they are given. -/

noncomputable section
namespace CliqueTopology

open Finset CliqueMore CliqueTopology.Walk
open scoped Classical

/-! ## Orders -/

/-- The number of antichains of an order whose first `m` points are pairwise incomparable. -/
def orderCore (n m : ℕ) (L : List ℕ) : ℕ := count (fun x => 2^x-1-row L x) (2^m) n (2^n-1)

theorem orderCore_eq {n m : ℕ} {L : List ℕ} (hm : m ≤ 2048) (h : (L.take m).all (Nat.beq 0) = true) :
    orderCore n m L = orderCount n L := by
  have hs : 2^n-1 < 2^n := Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos
  have zero : ∀ i < m, row L i = 0 := by
    intro i hi
    rw [row, List.getD_eq_getElem?_getD]
    rcases Nat.lt_or_ge i L.length with hl | hl
    · rw [List.getElem?_eq_getElem hl, Option.getD_some]
      have h1 := List.all_eq_true.mp h L[i] (List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩)
      exact (Nat.eq_of_beq_eq_true h1).symm
    · rw [List.getElem?_eq_none hl, Option.getD_none]
  rw [orderCore, orderCount, count_eq hm ?_ n _ hs, ← count_eq (m := 0) (by decide) (fun i hi => absurd hi (Nat.not_lt_zero i)) n _ hs]
  · rfl
  · intro i hi j hj
    rw [zero i hi, Nat.sub_zero, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hj

/-- An order is given by the number of its first points that are pairwise incomparable, and by its rows. -/
def orders (n : ℕ) (W : List (ℕ × List ℕ)) : Bool :=
  W.all fun w => Nat.ble w.1 2048 && (w.2.take w.1).all (Nat.beq 0) && isOrder n w.2

theorem orders_has {n : ℕ} {W : List (ℕ × List ℕ)} (h : orders n W = true) :
    ∀ k ∈ W.map (fun w => orderCore n w.1 w.2), Has n k := by
  intro k hk
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hk
  have h1 := List.all_eq_true.mp h w hw
  rw [Bool.and_eq_true, Bool.and_eq_true] at h1
  have h2 := order_mem h1.2
  rw [T₀_eq] at h2
  obtain ⟨P, hP⟩ := h2
  exact ⟨P, by rw [hP, orderCore_eq (Nat.ble_eq.mp h1.1.1) h1.1.2]⟩

/-- Each number of the list `S` is one more than a number of `S'`, or twice such a number, or the number
of antichains of one of the given orders. -/
def reached (S' S V : List ℕ) : Bool :=
  force (digits S') fun M => force (digits V) fun N => S.all fun k =>
    Nat.ble 1 k && ((M.testBit (k-1) || (Nat.beq (k%2) 0 && M.testBit (k/2))) || N.testBit k)

theorem reached_has {n : ℕ} {S' S V : List ℕ} (h' : ∀ k ∈ S', Has n k) (hV : ∀ k ∈ V, Has (n+1) k)
    (h : reached S' S V = true) : ∀ k ∈ S, Has (n+1) k := by
  intro k hk
  rw [reached, force_eq, force_eq] at h
  have h1 := List.all_eq_true.mp h k hk
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true] at h1
  obtain ⟨h0, (h1 | ⟨h1, h2⟩) | h1⟩ := h1
  · have h0 : 1 ≤ k := Nat.ble_eq.mp h0
    have h2 := has_top (h' _ (digits_test h1))
    rwa [Nat.sub_add_cancel h0] at h2
  · have h1 : k % 2 = 0 := Nat.eq_of_beq_eq_true h1
    have h3 := has_double (h' _ (digits_test h2))
    rwa [show 2*(k/2) = k by omega] at h3
  · exact hV _ (digits_test h1)

/-! ## The sets -/

/-- The integers from `n+1` to `f-1` and a list of larger ones. -/
def sizes (n f : ℕ) (L : List ℕ) : List ℕ := List.range' (n+1) (f-(n+1)) ++ L

lemma mem_sizes {n f k : ℕ} {L : List ℕ} : k ∈ sizes n f L ↔ (n < k ∧ k < f) ∨ k ∈ L := by
  rw [sizes, List.mem_append, List.mem_range'_1]
  refine or_congr_left ?_
  omega

lemma spectrum_ge {n k : ℕ} (h : k ∈ CliqueCounts.spectrum n) : n < k := by
  obtain ⟨G, rfl⟩ := CliqueCounts.mem_spectrum.mp h
  have h1 : insert ∅ (univ.image fun i : Fin n => ({i} : Finset (Fin n))) ⊆ CliqueCounts.cliques G := by
    intro S hS
    rw [CliqueCounts.mem_cliques]
    rcases mem_insert.mp hS with rfl | hS
    · simp
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hS
      simp
  have h2 := card_le_card h1
  rw [card_insert_of_notMem (by simp), card_image_of_injective _ singleton_injective, card_univ, Fintype.card_fin] at h2
  exact h2

/-- All that is said about one number of points. -/
structure Exact (n f c : ℕ) : Prop where
  same : T₀ n = CliqueCounts.spectrum n
  more : T n = T₀ n ∪ Set.Icc 2 n
  card : (T₀ n).ncard = c ∧ #(CliqueCounts.spectrum n) = c
  first : sInf {k | 2 ≤ k ∧ k ∉ T n} = f

/-- The list is increasing and begins after `f`. -/
def increasing (f : ℕ) (L : List ℕ) : Bool :=
  List.rec (fun _ => true) (fun k _ ih f => Nat.blt f k && ih k) L f

lemma increasing_spec : ∀ {L : List ℕ} {f : ℕ}, increasing f L = true → (∀ k ∈ L, f < k) ∧ L.Nodup
  | [], _, _ => ⟨by simp, List.nodup_nil⟩
  | k :: L, f, h => by
    have h : (Nat.blt f k && increasing k L) = true := h
    rw [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := increasing_spec h.2
    have h0 : f < k := Nat.blt_eq.mp h.1
    refine ⟨fun j hj => ?_, List.nodup_cons.mpr ⟨fun h => lt_irrefl _ (h1 k h), h2⟩⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact h0
    · exact h0.trans (h1 j hj)

theorem exact_upper {n f c : ℕ} {L : List ℕ} (hn : 1 ≤ n) (hf : n < f) (hL : increasing f L = true)
    (hc : f-(n+1)+L.length = c) (has : ∀ k ∈ sizes n f L, Has n k)
    (h : ∀ k ∈ CliqueCounts.spectrum n, f ≤ k → k ∈ L) : Exact n f c := by
  obtain ⟨inc, nod⟩ := increasing_spec hL
  have h1 : ∀ k ∈ CliqueCounts.spectrum n, k ∈ sizes n f L := by
    intro k hk
    rw [mem_sizes]
    rcases Nat.lt_or_ge k f with hl | hl
    · exact .inl ⟨spectrum_ge hk, hl⟩
    · exact .inr (h k hk hl)
  have h2 : ∀ k ∈ sizes n f L, k ∈ T₀ n := by
    intro k hk
    rw [T₀_eq]; exact has k hk
  have e1 : T₀ n = {k | k ∈ sizes n f L} :=
    Set.Subset.antisymm (fun k hk => h1 k (mem_coe.mp (T₀_sub n hk))) h2
  have e2 : (CliqueCounts.spectrum n : Set ℕ) = {k | k ∈ sizes n f L} :=
    Set.Subset.antisymm h1 fun k hk => T₀_sub n (h2 k hk)
  have e3 : T n = T₀ n ∪ Set.Icc 2 n := by
    apply Set.Subset.antisymm
    · rw [e1, ← e2]; exact T_sub hn
    · exact fun y hy => T_sup hn (hy.imp id fun h => ⟨h.1, h.2.trans (Nat.le_succ n)⟩)
  have nd : (sizes n f L).Nodup := by
    rw [sizes, List.nodup_append]
    refine ⟨List.nodup_range', nod, fun a ha b hb e => ?_⟩
    have := inc b hb
    rw [List.mem_range'_1] at ha
    omega
  have e4 : CliqueCounts.spectrum n = (sizes n f L).toFinset := by
    apply coe_injective; rw [e2]; ext y; simp
  have c1 : #(CliqueCounts.spectrum n) = c := by
    rw [e4, List.toFinset_card_of_nodup nd, sizes, List.length_append, List.length_range', hc]
  refine ⟨e1.trans e2.symm, e3, ⟨?_, c1⟩, ?_⟩
  · rw [e1, ← e2, Set.ncard_coe_finset, c1]
  · refine IsLeast.csInf_eq ⟨⟨by omega, ?_⟩, ?_⟩
    · rw [e3, e1]
      rintro (h3 | h3)
      · rcases mem_sizes.mp h3 with h3 | h3
        · omega
        · exact lt_irrefl _ (inc f h3)
      · exact absurd h3.2 (by omega)
    · rintro k ⟨h3, h4⟩
      by_contra! h5
      apply h4
      rw [e3, e1]
      rcases Nat.lt_or_ge n k with h6 | h6
      · exact .inl (mem_sizes.mpr (.inl ⟨h6, h5⟩))
      · exact .inr ⟨h3, h6⟩

/-- With the walk. -/
theorem exact_of {n f c b fuel : ℕ} {L : List ℕ} (hn : 1 ≤ n) (hf : n < f) (hL : increasing f L = true)
    (hc : f-(n+1)+L.length = c) (has : ∀ k ∈ sizes n f L, Has n k) (hb : n+8 ≤ b) (h8 : fuel ≤ 8)
    (h : walk b n f fuel L = true) : Exact n f c :=
  exact_upper hn hf hL hc has (walk_sound hb h8 h)

/-- For one or two points all sizes are below the first missing number. -/
theorem exact_tiny {n f c : ℕ} {L : List ℕ} (hn : 1 ≤ n) (hf : n < f) (hL : increasing f L = true)
    (hc : f-(n+1)+L.length = c) (has : ∀ k ∈ sizes n f L, Has n k) (h : 2^n < f) : Exact n f c := by
  refine exact_upper hn hf hL hc has fun k hk hfk => ?_
  obtain ⟨G, rfl⟩ := CliqueCounts.mem_spectrum.mp hk
  have h1 := card_le_univ (CliqueCounts.cliques G)
  rw [Fintype.card_finset, Fintype.card_fin] at h1
  omega

end CliqueTopology
