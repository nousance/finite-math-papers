module

public import Review.CliqueTopologyProof.SearchBound

@[expose] public section

/-! # The choice of the core points of a new point

The core points in use are divided into groups of the same kind. For each group the search tries all
numbers of points that are comparable to the new point `x`. One of these choices is the true one. -/

noncomputable section
namespace CliqueTopology.Search

open Finset
open CliqueMore (force_eq)
open scoped Classical

variable {α κ : Type*} {σ : Sys α κ} {U b : ℕ} {l : List α} {x : α} {c c' : κ} {S : Finset α}

/-! ## Kinds of core points -/

/-- The code of the points that are comparable to a core point. -/
def ty (σ : Sys α κ) (l : List α) (c : κ) : ℕ := code l (l.toFinset.filter fun y => c ∈ σ.near y)

/-- Full fields for the sets with a property. -/
def mask (b : ℕ) (l : List α) (p : Finset α → Prop) : ℕ := pk b l (fun S => if p S then 2^b-1 else 0)

/-- The mask of a core point: the sets without a point that is comparable to it. -/
def hole (σ : Sys α κ) (b : ℕ) (l : List α) (c : κ) : ℕ := mask b l (fun S => c ∉ σ.reach S)

/-- The list describes a division of a set of core points into groups of the same kind. -/
def Kinds (σ : Sys α κ) (b : ℕ) (l : List α) : List (ℕ × ℕ × ℕ) → Finset κ → Prop
  | [], Z => Z = ∅
  | e :: T, Z => ∃ Z₀ ⊆ Z, Z₀.Nonempty ∧ #Z₀ = e.2.1 ∧ (∀ c ∈ Z₀, e.1 = ty σ l c ∧ e.2.2 = hole σ b l c) ∧
      Kinds σ b l T (Z \ Z₀)

lemma Kinds.cons {T : List (ℕ × ℕ × ℕ)} {Z Z₀ : Finset κ} {A n m : ℕ} (h : Kinds σ b l T Z) (dis : Disjoint Z₀ Z)
    (ne : Z₀.Nonempty) (hn : #Z₀ = n) (he : ∀ c ∈ Z₀, A = ty σ l c ∧ m = hole σ b l c) :
    Kinds σ b l ((A, n, m) :: T) (Z₀ ∪ Z) :=
  ⟨Z₀, subset_union_left, ne, hn, he, by rwa [union_sdiff_cancel_left dis]⟩

lemma mem_reach : c ∈ σ.reach S ↔ ∃ y ∈ S, c ∈ σ.near y := mem_biUnion

/-- Core points of the same kind are comparable to the same sets. -/
lemma same_reach (h : l.Nodup) (e : ty σ l c = ty σ l c') (hS : S ⊆ l.toFinset) : c ∈ σ.reach S ↔ c' ∈ σ.reach S := by
  have e' := code_inj h (filter_subset _ _) (filter_subset _ _) e
  have key : ∀ y ∈ S, c ∈ σ.near y ↔ c' ∈ σ.near y := by
    intro y hy
    have := Finset.ext_iff.mp e' y
    simpa [mem_filter, List.mem_toFinset.mp (hS hy)] using this
  rw [mem_reach, mem_reach]
  exact exists_congr fun y => and_congr_right (key y)

lemma ty_cons : ty σ (x :: l) c = ty σ l c + if c ∈ σ.near x then 2^l.length else 0 := by
  rw [ty, code, ty]
  congr 1
  · refine code_congr fun p hp => ?_
    simp [hp]
  · simp

lemma mask_cons (p : Finset α → Prop) :
    mask b (x :: l) p = mask b l p + 2^(b*2^l.length) * mask b l (fun S => p (insert x S)) := pk_cons

lemma mask_congr {p p' : Finset α → Prop} (h : ∀ S ⊆ l.toFinset, p S ↔ p' S) : mask b l p = mask b l p' :=
  pk_congr fun S hS => by simp only [h S hS]

lemma mask_none {p : Finset α → Prop} (h : ∀ S ⊆ l.toFinset, ¬p S) : mask b l p = 0 := by
  have h1 : mask b l p = pk b l (fun S => 0 * 0) := pk_congr fun S hS => by simp [h S hS]
  rw [h1, ← pk_mul, zero_mul]

lemma wide_eq (sh m : ℕ) : wide sh m = m + 2^sh * m := by
  change m + m <<< sh = _
  rw [Nat.shiftLeft_eq, mul_comm]

lemma hole_in (h : c ∈ σ.near x) : hole σ b (x :: l) c = hole σ b l c := by
  have h0 : mask b l (fun S => c ∉ σ.reach (insert x S)) = 0 := mask_none fun S _ h' =>
    h' (mem_reach.mpr ⟨x, mem_insert_self _ _, h⟩)
  rw [hole, mask_cons, h0, mul_zero, add_zero]
  rfl

lemma hole_out (h : c ∉ σ.near x) : hole σ b (x :: l) c = wide (b*2^l.length) (hole σ b l c) := by
  rw [hole, mask_cons, wide_eq]
  congr 2
  refine mask_congr fun S _ => ?_
  rw [Sys.reach_insert, mem_union]
  tauto

/-! ## The numbers of the new antichains -/

/-- The fields for the antichains `S ∪ {x}`, if only the core points in `D` are counted for `x`. -/
def xnum (σ : Sys α κ) (U b : ℕ) (l : List α) (Q : Finset α) (D : Finset κ) : ℕ :=
  pk b l (fun S => if σ.AC S ∧ Disjoint Q S then 2^(U - (σ.d S + #(D \ σ.reach S))) else 0)

variable {Q : Finset α} {D D₁ : Finset κ}

lemma two_le (hb : U+8 ≤ b) (n : ℕ) : 2^(U-n) < 2^b := Nat.pow_lt_pow_right (by decide) (by omega)

/-- What a group of core points of the same kind does to the fields. -/
lemma xnum_split (hb : U+8 ≤ b) (h : l.Nodup) (hU : #(σ.reach l.toFinset) ≤ U) (hD : D ⊆ σ.reach l.toFinset)
    (hD₁ : D₁ ⊆ σ.reach l.toFinset) (dis : Disjoint D D₁) {m : ℕ} (hc : ∀ c ∈ D₁, ty σ l c = ty σ l c')
    (hm : m = hole σ b l c') :
    Nat.land (xnum σ U b l Q D) m = pk b l (fun S => if (σ.AC S ∧ Disjoint Q S) ∧ c' ∉ σ.reach S then
      2^(U - (σ.d S + #(D \ σ.reach S))) else 0) ∧
    Nat.add (Nat.sub (xnum σ U b l Q D) (Nat.land (xnum σ U b l Q D) m))
      (Nat.shiftRight (Nat.land (xnum σ U b l Q D) m) #D₁) = xnum σ U b l Q (D ∪ D₁) := by
  have e1 : Nat.land (xnum σ U b l Q D) m = pk b l (fun S => if (σ.AC S ∧ Disjoint Q S) ∧ c' ∉ σ.reach S then
      2^(U - (σ.d S + #(D \ σ.reach S))) else 0) := by
    rw [hm, hole, mask, xnum, pk_land]
    · refine pk_congr fun S _ => ?_
      by_cases h1 : σ.AC S ∧ Disjoint Q S <;> by_cases h2 : c' ∈ σ.reach S <;> simp only [h1, h2, not_true,
        not_false_iff, and_true, and_false, ite_true, ite_false]
      · exact Nat.and_zero _
      · exact land_mask (two_le hb _)
      · exact Nat.and_zero _
      · exact Nat.zero_and _
    · intro S _
      split_ifs
      · exact two_le hb _
      · exact Nat.two_pow_pos b
    · intro S _
      have := Nat.two_pow_pos b
      split_ifs <;> omega
  refine ⟨e1, ?_⟩
  -- the exponents do not go below zero
  have room : ∀ S ⊆ l.toFinset, σ.d S + #((D ∪ D₁) \ σ.reach S) ≤ U := by
    intro S hS
    refine le_trans ?_ hU
    rw [Sys.d, ← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]
    exact card_le_card (union_subset (Sys.reach_mono hS) (union_subset hD hD₁))
  have out : ∀ S ⊆ l.toFinset, c' ∉ σ.reach S → #((D ∪ D₁) \ σ.reach S) = #(D \ σ.reach S) + #D₁ := by
    intro S hS hc'
    have e : D₁ \ σ.reach S = D₁ := by
      refine sdiff_eq_self_of_disjoint (disjoint_left.mpr fun c hc1 hc2 => hc' ?_)
      exact (same_reach h (hc c hc1) hS).mp hc2
    rw [union_sdiff_distrib, e, card_union_of_disjoint (disjoint_of_subset_left sdiff_subset dis)]
  have inn : ∀ S ⊆ l.toFinset, c' ∈ σ.reach S → (D ∪ D₁) \ σ.reach S = D \ σ.reach S := by
    intro S hS hc'
    have e : D₁ \ σ.reach S = ∅ := by
      refine sdiff_eq_empty_iff_subset.mpr fun c hc1 => ?_
      exact (same_reach h (hc c hc1) hS).mpr hc'
    rw [union_sdiff_distrib, e, union_empty]
  rw [e1, pk_shift]
  · refine (congrArg (Nat.add · _) (pk_sub ?_)).trans ?_
    · intro S _
      by_cases h1 : σ.AC S ∧ Disjoint Q S <;> by_cases h2 : c' ∈ σ.reach S <;> simp [h1, h2]
    · refine (pk_add (l := l)).trans (pk_congr fun S hS => ?_)
      by_cases h1 : σ.AC S ∧ Disjoint Q S <;> by_cases h2 : c' ∈ σ.reach S <;> simp only [h1, h2, not_true,
        not_false_iff, and_true, and_false, ite_true, ite_false, Nat.sub_self, zero_add, Nat.sub_zero, Nat.zero_div]
      · rw [inn S hS h2, add_zero]
      · have r := room S hS
        rw [out S hS h2] at r ⊢
        rw [Nat.pow_div (by omega) (by decide)]
        congr 1; omega
  · intro S hS
    split_ifs with h1
    · have r := room S hS
      rw [out S hS h1.2] at r
      exact pow_dvd_pow 2 (by omega)
    · exact dvd_zero _

lemma pk_dvd {k : ℕ} {g : Finset α → ℕ} (h : ∀ S ⊆ l.toFinset, k ∣ g S) : k ∣ pk b l g := by
  unfold pk pack
  exact dvd_sum fun i _ => (h _ (sub_sub l i)).mul_right _

/-- One more core point. -/
lemma xnum_one (hb : U+8 ≤ b) (h : l.Nodup) (hU : #(σ.reach l.toFinset) ≤ U) (hD : D ⊆ σ.reach l.toFinset)
    (hc : c ∈ σ.reach l.toFinset) (hc' : c ∉ D) {m : ℕ} (hm : m = hole σ b l c) :
    Nat.sub (xnum σ U b l Q D) (Nat.shiftRight (Nat.land (xnum σ U b l Q D) m) 1) = xnum σ U b l Q (insert c D) := by
  obtain ⟨h1, h2⟩ := xnum_split (Q := Q) (D₁ := {c}) hb h hU hD (singleton_subset_iff.mpr hc)
    (disjoint_singleton_right.mpr hc') (c' := c) (fun x hx => by rw [mem_singleton.mp hx]) hm
  rw [card_singleton] at h2
  rw [insert_eq, union_comm, ← h2]
  have even : 2 * Nat.shiftRight (Nat.land (xnum σ U b l Q D) m) 1 = Nat.land (xnum σ U b l Q D) m := by
    have h3 : 2 ∣ Nat.land (xnum σ U b l Q D) m := by
      rw [h1]
      refine pk_dvd fun S hs => ?_
      split_ifs with h4
      · refine dvd_pow_self 2 (Nat.sub_ne_zero_of_lt (lt_of_lt_of_le ?_ hU))
        rw [Sys.d, ← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]
        refine card_lt_card ⟨union_subset (Sys.reach_mono hs) hD, fun h' => ?_⟩
        exact (mem_union.mp (h' hc)).elim h4.2 hc'
      · exact dvd_zero _
    change 2 * (Nat.land (xnum σ U b l Q D) m >>> 1) = _
    rw [Nat.shiftRight_eq_div_pow, pow_one, Nat.mul_div_cancel' h3]
  have le : Nat.land (xnum σ U b l Q D) m ≤ xnum σ U b l Q D := Nat.and_le_left
  rw [Nat.sub_eq, Nat.sub_eq, Nat.add_eq]
  omega

end CliqueTopology.Search
