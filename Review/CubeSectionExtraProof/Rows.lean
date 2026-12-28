module

public import Review.CubeSectionExtraProof.Lists
public import Review.CubeSectionExtraProof.AboveHalf
public import Review.CubeSectionExtraProof.GraphCounts
public import Review.CubeSectionExtraProof.Tests

@[expose] public section
/-!
# The comparison of all sections with graphs, range by range
-/
noncomputable section
namespace CubeSections.Compare
open Finset Filter Signs CliqueCounts Deletion Triples
open scoped Classical

variable {k d : ℕ} {α : ℝ}

def missing (k : ℕ) (α : ℝ) := linearTail k α \ graphTail k α

lemma graph_finite (k : ℕ) (α : ℝ) : (graphTail k α).Finite :=
  (linear_finite k α).subset (graph_subset k α)

lemma missing_add (k : ℕ) (α : ℝ) :
    (missing k α).ncard + (graphTail k α).ncard = (linearTail k α).ncard :=
  Set.ncard_sdiff_add_ncard_of_subset (graph_subset k α) (linear_finite k α)

lemma linear_le (k : ℕ) (α : ℝ) : (linearTail k α).ncard ≤ (upperTail k α).ncard :=
  Set.ncard_le_ncard (upper_subset k α) (upper_finite k α)

lemma mem_missing {n : ℕ} : n ∈ missing k α ↔
    n ∈ linearSizes k ∧ α*2^k ≤ (n:ℝ) ∧ n ∉ spectrum k := by
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨a,b,fun h => c ⟨h,b⟩⟩
  · rintro ⟨a,b,c⟩
    exact ⟨⟨a,b⟩,fun h => c h.1⟩

/-! ### Above one half -/

lemma star_spectrum (hk : 1 ≤ k) {i : ℕ} (hi : i < k) : 2^(k-1)+2^i ∈ spectrum k := by
  have := star (f := k-1) (e := i) (by omega)
  rwa [Nat.sub_add_cancel hk] at this

lemma graph_linear_mem {n : ℕ} (h : n ∈ spectrum k) : n ∈ linearSizes k := by
  obtain ⟨G,rfl⟩ := mem_spectrum.mp h
  exact (clique_section G).mem

theorem half_list (hk : 6 ≤ k) : {q ∈ linearSizes k | 2^(k-1) < q} =
    {q | ∃ i < k, q = 2^(k-1)+2^i} ∪ {35*2^(k-6)} := by
  ext q
  constructor
  · rintro ⟨h,big⟩
    rcases above_half (by omega) (linear_subset k h) big with h|⟨_,h⟩
    · exact .inl h
    · exact .inr h
  · rintro (⟨i,hi,rfl⟩|h)
    · exact ⟨graph_linear_mem (star_spectrum (by omega) hi),by have := Nat.two_pow_pos i; omega⟩
    · rw [Set.mem_singleton_iff.mp h]
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_sub_cancel_left]
      refine ⟨thirty_five_section m,?_⟩
      rw [show 6+m-1 = 5+m by omega,pow_add]
      have := Nat.two_pow_pos m
      omega

theorem half_graph (hk : 6 ≤ k) : 35*2^(k-6) ∉ spectrum k := by
  intro h
  obtain ⟨G,hG⟩ := mem_spectrum.mp h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel,← num_univ] at hG
  exact no_thirty_five (by simp) hG

private lemma over_half (hk : 1 ≤ k) (h : 1/2 < α) {q : ℕ} (hq : α*2^k ≤ (q:ℝ)) : 2^(k-1) < q := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  rw [pow_succ] at hq
  have p : (0:ℝ) < 2^m := by positivity
  have : (2:ℝ)^m < q := by nlinarith
  exact_mod_cast this

theorem half_missing (hk : 6 ≤ k) (lo : 1/2 < α) (hi : α ≤ 35/64) :
    missing k α = {35*2^(k-6)} := by
  ext q
  rw [mem_missing,Set.mem_singleton_iff]
  constructor
  · rintro ⟨a,b,c⟩
    have : q ∈ {q ∈ linearSizes k | 2^(k-1) < q} := ⟨a,over_half (by omega) lo b⟩
    rw [half_list hk] at this
    rcases this with ⟨i,hi,rfl⟩|h
    · exact (c (star_spectrum (by omega) hi)).elim
    · exact h
  · rintro rfl
    have : 35*2^(k-6) ∈ {q ∈ linearSizes k | 2^(k-1) < q} := by
      rw [half_list hk]; exact .inr rfl
    refine ⟨this.1,?_,half_graph hk⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel,pow_add]
    push_cast
    have p : (0:ℝ) < 2^m := by positivity
    nlinarith

theorem top_same (hk : 6 ≤ k) (lo : 35/64 < α) : linearTail k α = graphTail k α := by
  apply (graph_subset k α).antisymm'
  rintro q ⟨a,b⟩
  have : q ∈ {q ∈ linearSizes k | 2^(k-1) < q} := ⟨a,over_half (by omega) (by linarith) b⟩
  rw [half_list hk] at this
  rcases this with ⟨i,hi,rfl⟩|h
  · exact ⟨star_spectrum (by omega) hi,b⟩
  rw [Set.mem_singleton_iff.mp h] at b
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel,pow_add] at b
  push_cast at b
  have p : (0:ℝ) < 2^m := by positivity
  nlinarith

/-! ### Above one quarter -/

theorem linear_missing (h : 5/16 < α) : ∃ C, ∀ k ≥ 3, (missing k α).ncard ≤ C := by
  obtain ⟨C,hC⟩ := linear_list h
  refine ⟨C+7,fun k hk => ?_⟩
  obtain ⟨E,hE,sub⟩ := hC k hk
  let A : Finset ℕ := {2^(k-1)+2^k}
  let B (c : ℕ) : Finset ℕ := (range 3).image fun i => 3*2^(k-3)+c*2^(k-i)
  have s : missing k α ⊆ ((E ∪ (A ∪ (B 1 ∪ B 3)) : Finset ℕ) : Set ℕ) := by
    intro q hq
    obtain ⟨a,b,c⟩ := mem_missing.mp hq
    have pairs (t : Bool) {e : ℕ} (he : e ≤ k) (eq : q = 3*2^(k-3)+(1+2*flag t)*2^e) :
        q ∈ B (1+2*flag t) := by
      by_contra n
      apply c
      have small : e ≤ k-3 := by
        by_contra! lt
        exact n (mem_image.mpr ⟨k-e,mem_range.mpr (by omega),by
          rw [eq,show k-(k-e) = e by omega]⟩)
      have := pair_star (f := k-3) t small
      rwa [Nat.sub_add_cancel hk,← eq] at this
    simp only [mem_coe,mem_union]
    rcases sub q ⟨linear_subset k a,b⟩ with h|⟨e,he,rfl⟩|⟨_,e,he,h|h⟩
    · exact .inl h
    · rcases he.lt_or_eq with lt|rfl
      · exact (c (star_spectrum (by omega) lt)).elim
      · exact .inr (.inl (mem_singleton_self _))
    · exact .inr (.inr (.inl (by simpa [flag] using pairs false he (by simpa [flag] using h))))
    · exact .inr (.inr (.inr (by simpa [flag] using pairs true he (by simpa [flag] using h))))
  have le := Set.ncard_le_ncard s
  rw [Set.ncard_coe_finset] at le
  have b (c : ℕ) : #(B c) ≤ 3 := card_image_le.trans (card_range 3).le
  have b1 := b 1
  have b3 := b 3
  have u1 := card_union_le E (A ∪ (B 1 ∪ B 3))
  have u2 := card_union_le A (B 1 ∪ B 3)
  have u3 := card_union_le (B 1) (B 3)
  have a : #A = 1 := card_singleton _
  omega

theorem linear_upper (h : 5/16 < α) : ∃ C, ∀ k ≥ 3,
    (upperTail k α).ncard ≤ (if α ≤ 3/8 then 3 else 1)*k + C := by
  obtain ⟨C,hC⟩ := linear_list h
  refine ⟨C+3,fun k hk => ?_⟩
  obtain ⟨E,hE,sub⟩ := hC k hk
  let A (a c : ℕ) : Finset ℕ := (range (k+1)).image fun e => a+c*2^e
  let D := if α ≤ 3/8 then A (3*2^(k-3)) 1 ∪ A (3*2^(k-3)) 3 else ∅
  have cA (a c : ℕ) : #(A a c) ≤ k+1 := card_image_le.trans (card_range _).le
  have mA {a c e : ℕ} (he : e ≤ k) : a+c*2^e ∈ A a c :=
    mem_image.mpr ⟨e,mem_range.mpr (by omega),rfl⟩
  have s : upperTail k α ⊆ ((E ∪ (A (2^(k-1)) 1 ∪ D) : Finset ℕ) : Set ℕ) := by
    intro q hq
    simp only [mem_coe,mem_union]
    rcases sub q hq with h|⟨e,he,rfl⟩|⟨ha,e,he,h⟩
    · exact .inl h
    · exact .inr (.inl (by simpa using mA (a := 2^(k-1)) (c := 1) he))
    · right; right
      unfold D
      rw [ite_eq_left ha,mem_union]
      rcases h with rfl|rfl
      · exact .inl (by simpa using mA (a := 3*2^(k-3)) (c := 1) he)
      · exact .inr (mA he)
  have le := Set.ncard_le_ncard s
  rw [Set.ncard_coe_finset] at le
  have u1 := card_union_le E (A (2^(k-1)) 1 ∪ D)
  have u2 := card_union_le (A (2^(k-1)) 1) D
  have u3 := cA (2^(k-1)) 1
  have hD : #D ≤ if α ≤ 3/8 then 2*(k+1) else 0 := by
    unfold D
    split
    · have := card_union_le (A (3*2^(k-3)) 1) (A (3*2^(k-3)) 3)
      have := cA (3*2^(k-3)) 1
      have := cA (3*2^(k-3)) 3
      omega
    · simp
  split at hD <;> rename_i ha <;> simp only [ha,↓reduceIte] <;> omega

/-- Every exponent through `k-6` gives a section size outside the graph spectrum. -/
theorem five_mem {e : ℕ} (h : e+6 ≤ k) :
    5*2^(k-4)+15*2^e ∈ linearSizes k ∧ 5*2^(k-4)+15*2^e ∉ spectrum k := by
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le h
  constructor
  · have := five_section f e
    rwa [show 5+(f+1)+e = e+6+f by omega,
      show f+1+e+1 = e+6+f-4 by omega] at this
  · intro h
    obtain ⟨G,hG⟩ := mem_spectrum.mp h
    rw [← num_univ,show e+6+f-4 = f+e+2 by omega] at hG
    exact no_five (f := f) (e := e) (by rw [card_univ,Fintype.card_fin]; omega) hG

/-- Padding by six lets the classification above half apply even in small dimensions. -/
private lemma full_of_above_three_quarters {q : ℕ} (hq : q ∈ linearSizes k)
    (big : 3*2^k < 4*q) : q = 2^k := by
  have h : q*2^6 ∈ {n ∈ linearSizes (k+6) | 2^(k+6-1) < n} :=
    ⟨pad hq 6,by rw [show k+6-1 = k+5 by omega,pow_add]; omega⟩
  rw [half_list (by omega)] at h
  rcases h with ⟨i,hi,h⟩|h
  · rw [show k+6-1 = k+5 by omega,pow_add] at h
    by_cases top : i = k+5
    · rw [top,pow_add 2 k 5] at h
      omega
    have le := Nat.pow_le_pow_right (show 0 < 2 by decide) (show i ≤ k+4 by omega)
    rw [pow_add] at le
    omega
  · have he := Set.mem_singleton_iff.mp h
    rw [Nat.add_sub_cancel] at he
    omega

/-- At the next exponent the density is 25/32. Beyond it the density exceeds one. -/
theorem five_section_iff {e : ℕ} : 5*2^(k-4)+15*2^e ∈ linearSizes k ↔ e+6 ≤ k := by
  refine ⟨fun h => ?_,fun h => (five_mem h).1⟩
  by_contra! lt
  have pe := Nat.two_pow_pos e
  by_cases top : k = e+5
  · rw [top,show e+5-4 = e+1 by omega,pow_succ] at h
    have full := full_of_above_three_quarters h (by rw [pow_add]; omega)
    rw [pow_add] at full
    omega
  have a := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k ≤ e+4 by omega)
  have b := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k ≤ k-4+4 by omega)
  rw [pow_add] at a b
  have full := full_of_above_three_quarters h (by omega)
  omega

/-- For density thresholds at most five sixteenths there are at least `k-5` missed sizes. -/
theorem five_missing (h : α ≤ 5/16) (k : ℕ) : k ≤ (missing k α).ncard + 5 := by
  let A := (range (k-5)).image fun e => 5*2^(k-4)+15*2^e
  have hA : #A = k-5 := by
    rw [card_image_of_injective,card_range]
    intro e e' h
    exact Nat.pow_right_injective le_rfl
      (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 15) (Nat.add_left_cancel h))
  have sub : (A : Set ℕ) ⊆ missing k α := by
    intro n hn
    obtain ⟨e,he,rfl⟩ := mem_image.mp hn
    have he := mem_range.mp he
    obtain ⟨a,b⟩ := five_mem (k := k) (e := e) (by omega)
    refine mem_missing.mpr ⟨a,?_,b⟩
    push_cast
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ k by omega)
    rw [Nat.add_sub_cancel,pow_add]
    have p : (0:ℝ) < 2^m := by positivity
    have : (0:ℝ) ≤ 15*2^e := by positivity
    nlinarith
  have := Set.ncard_le_ncard sub ((linear_finite k α).subset Set.sdiff_subset)
  rw [Set.ncard_coe_finset,hA] at this
  omega

/-! ### Above one eighth -/

lemma choose_lower (m k : ℕ) : k^3 ≤ 6*(k-m).choose 3 + (3*m+3)*(k+1)^2 := by
  have base (n : ℕ) : n^3 ≤ 6*n.choose 3 + 3*n^2 := by
    by_cases h : n < 3
    · interval_cases n <;> simp [Nat.choose]
    · obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp h)
      rw [choose_three]
      nlinarith
  rcases le_total m k with h|h
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [Nat.add_sub_cancel]
    have a := base n
    have b : (n+m)^3 ≤ n^3 + 3*m*(n+m)^2 := by
      have : n^3 + 3*m*(n+m)^2 = (n+m)^3 + (3*n*m^2+2*m^3) := by ring
      omega
    have c : (n+m)^2 ≤ (n+m+1)^2 := Nat.pow_le_pow_left (Nat.le_succ _) 2
    have d : n^2 ≤ (n+m+1)^2 := Nat.pow_le_pow_left (by omega) 2
    have e := Nat.mul_le_mul_left (3*m) c
    rw [add_mul]
    omega
  · have : k^3 ≤ m*(k+1)^2 := by
      rw [pow_succ,mul_comm]
      exact Nat.mul_le_mul h (Nat.pow_le_pow_left (Nat.le_succ _) 2)
    have : m*(k+1)^2 ≤ (3*m+3)*(k+1)^2 := Nat.mul_le_mul_right _ (by omega)
    omega

theorem cubic_free_row (lo : 3/16 < α) (hi : α ≤ 1/4) : ∃ C, ∀ k ≥ 4,
    12*(upperTail k α).ncard ≤ k^3 + C*(k+1)^2 ∧
    k^3 ≤ 12*(graphTail k α).ncard + C*(k+1)^2 ∧ 12*(missing k α).ncard ≤ C*(k+1)^2 := by
  obtain ⟨C,hC⟩ := cubic_upper (by linarith : 5/32 < α)
  refine ⟨C+498,fun k hk => ?_⟩
  have a := hC k hk
  rw [ite_eq_right (by linarith),one_mul] at a
  have b := cubic_free hi (by omega : 2 ≤ k)
  have b' : ({n ∈ graphTail k α | 2^(k-2) ≤ n}).ncard ≤ (graphTail k α).ncard :=
    Set.ncard_le_ncard (Set.sep_subset ..) (graph_finite k α)
  have c := choose_lower 165 k
  have m := missing_add k α
  have l := linear_le k α
  rw [add_mul]
  refine ⟨by omega,by omega,by omega⟩

theorem cubic_row (lo : 5/32 < α) (hi : α ≤ 3/16) : ∃ C, ∀ k ≥ 4,
    12*(upperTail k α).ncard ≤ 9*k^3 + C*(k+1)^2 ∧
    5*k^3 ≤ 12*(graphTail k α).ncard + C*(k+1)^2 ∧
    4*k^3 ≤ 12*(missing k α).ncard + C*(k+1)^2 := by
  obtain ⟨C,hC⟩ := cubic_upper lo
  refine ⟨C+5*504,fun k hk => ?_⟩
  have a := hC k hk
  rw [ite_eq_left hi] at a
  have b := graph_cubic hi hk
  have b' := lower k hi
  have c := choose_lower 165 k
  have c' := choose_lower 167 k
  rw [add_mul]
  change _ ≤ (missing k α).ncard at b'
  refine ⟨by omega,by omega,by omega⟩

end CubeSections.Compare
