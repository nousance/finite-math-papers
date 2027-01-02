module

public import Review.BinaryProductProof.CapacityPairs

@[expose] public section

/-! # The spanning polynomial of a star

A spanning subset is given by the pairs `D` with both members and the pairs `A` with only the
axis. The other pairs have only the mate. -/

noncomputable section
namespace SignProjection.Spanning

open Finset Module Polynomial
open scoped Classical

variable {r : ℕ} {F S : Finset (Space r)} {i j : Fin r} {s : Space r} {K : Finset (Fin r)}

def free (i j : Fin r) (K : Finset (Fin r)) : Finset (Fin r) := univ \ insert j (insert i K)

def build (i j : Fin r) (s : Space r) (K D A : Finset (Fin r)) : Finset (Space r) :=
  (free i j K ∪ (D ∪ A)).image axis ∪ (insert i K \ A).image (mate i j s)

namespace Star
variable (h : Star F i j s K)
include h

omit h in
theorem mem_free {l : Fin r} : l ∈ free i j K ↔ l ∉ insert i K ∧ l ≠ j := by
  rw [free, mem_sdiff, mem_insert]
  simp only [mem_univ, true_and, not_or]
  exact and_comm

/-- An axis is a mate only for the core. -/
theorem mate_axis {k l : Fin r} (hk : k ∈ insert i K) (e : axis l = mate i j s k) : l = j := by
  rcases mem_insert.mp hk with rfl | hk
  · rw [mate, ite_eq_left rfl] at e; exact axis_inj e
  · rw [h.mate_leaf hk] at e; exact (h.not_axis hk l e).elim

theorem mate_inj {k l : Fin r} (hk : k ∈ insert i K) (hl : l ∈ insert i K)
    (e : mate i j s k = mate i j s l) : k = l := by
  rcases mem_insert.mp hk with rfl | hk'
  · rcases mem_insert.mp hl with rfl | hl'
    · rfl
    · rw [mate, ite_eq_left rfl, h.mate_leaf hl'] at e
      exact (h.not_axis hl' j e).elim
  · rcases mem_insert.mp hl with rfl | hl'
    · rw [h.mate_leaf hk', mate, ite_eq_left rfl] at e
      exact (h.not_axis hk' j e.symm).elim
    · rw [h.mate_leaf hk', h.mate_leaf hl'] at e
      exact h.normal_inj hk' hl' e

theorem member (v : Space r) (hv : v ∈ axes r ∪ F) :
    (∃ l ∈ free i j K, v = axis l) ∨ (∃ l ∈ insert i K, v = axis l) ∨ ∃ l ∈ insert i K, v = mate i j s l := by
  rcases h.member_cases (S := axes r ∪ F) subset_rfl hv with ⟨l, rfl⟩ | ⟨k, hk, rfl⟩
  · by_cases a : l ∈ insert i K
    · exact Or.inr (Or.inl ⟨l, a, rfl⟩)
    · by_cases b : l = j
      · exact Or.inr (Or.inr ⟨i, mem_insert_self _ _, by rw [mate, ite_eq_left rfl, b]⟩)
      · exact Or.inl ⟨l, mem_free.mpr ⟨a, b⟩, rfl⟩
  · exact Or.inr (Or.inr ⟨k, mem_insert_of_mem hk, (h.mate_leaf hk).symm⟩)

variable {D A : Finset (Fin r)}

theorem axis_build (hD : D ⊆ insert i K) (hA : A ⊆ insert i K) {l : Fin r} (hl : l ≠ j) :
    axis l ∈ build i j s K D A ↔ l ∈ free i j K ∨ l ∈ D ∨ l ∈ A := by
  rw [build, mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨m, hm, e⟩ | ⟨m, hm, e⟩)
    · rw [← axis_inj e]
      simpa only [mem_union] using hm
    · exact (hl (h.mate_axis (mem_sdiff.mp hm).1 e.symm)).elim
  · exact fun g => Or.inl ⟨l, by simpa only [mem_union] using g, rfl⟩

theorem mate_build (hD : D ⊆ insert i K) (hA : A ⊆ insert i K) {l : Fin r} (hl : l ∈ insert i K) :
    mate i j s l ∈ build i j s K D A ↔ l ∉ A := by
  rw [build, mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨m, hm, e⟩ | ⟨m, hm, e⟩)
    · exfalso
      have mj := h.mate_axis hl e
      rcases mem_union.mp hm with a | a
      · exact (mem_free.mp a).2 mj
      · exact h.outside ((union_subset hD hA) a) mj
    · rw [← h.mate_inj (mem_sdiff.mp hm).1 hl e]; exact (mem_sdiff.mp hm).2
  · exact fun g => Or.inr ⟨l, mem_sdiff.mpr ⟨hl, g⟩, rfl⟩

theorem build_sub (hD : D ⊆ insert i K) (hA : A ⊆ insert i K) : build i j s K D A ⊆ axes r ∪ F := by
  refine union_subset (fun v hv => ?_) fun v hv => ?_
  · obtain ⟨l, -, rfl⟩ := mem_image.mp hv
    exact mem_union_left _ (mem_axes.mpr ⟨l, rfl⟩)
  · obtain ⟨l, hl, rfl⟩ := mem_image.mp hv
    rcases mem_insert.mp (mem_sdiff.mp hl).1 with rfl | hk
    · rw [mate, ite_eq_left rfl]; exact mem_union_left _ (mem_axes.mpr ⟨j, rfl⟩)
    · rw [h.mate_leaf hk]; exact mem_union_right _ (h.mem.mpr ⟨l, hk, rfl⟩)

theorem build_card (hD : D ⊆ insert i K) (hA : A ⊆ insert i K \ D) : #(build i j s K D A) + 1 = r + #D := by
  have hA' : A ⊆ insert i K := hA.trans sdiff_subset
  have d1 : Disjoint ((free i j K ∪ (D ∪ A)).image axis) ((insert i K \ A).image (mate i j s)) := by
    refine disjoint_left.mpr fun v hv hv' => ?_
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hv'
    have hl := mem_sdiff.mp hl
    obtain ⟨m, hm, e⟩ := mem_image.mp hv
    have mj := h.mate_axis hl.1 e
    rcases mem_union.mp hm with a | a
    · exact (mem_free.mp a).2 mj
    · exact h.outside ((union_subset hD hA') a) mj
  have d2 : Disjoint (free i j K) (D ∪ A) := disjoint_left.mpr fun l a b =>
    (mem_free.mp a).1 ((union_subset hD hA') b)
  have d3 : Disjoint D A := disjoint_left.mpr fun l a b => (mem_sdiff.mp (hA b)).2 a
  have c1 : #(insert j (insert i K)) = #K + 2 := by
    rw [card_insert_of_notMem (by simp [h.1.symm, h.2.2.1]), card_insert_of_notMem h.2.1]
  have c2 := card_sdiff_add_card_eq_card (subset_univ (insert j (insert i K)))
  rw [card_univ, Fintype.card_fin, c1] at c2
  have c3 := card_sdiff_add_card_eq_card hA'
  rw [card_insert_of_notMem h.2.1] at c3
  rw [build, card_union_of_disjoint d1, card_image_of_injective _ axis_inj, card_union_of_disjoint d2,
    card_union_of_disjoint d3, card_image_of_injOn fun k hk l hl e =>
      h.mate_inj (mem_sdiff.mp (mem_coe.mp hk)).1 (mem_sdiff.mp (mem_coe.mp hl)).1 e]
  change #(univ \ insert j (insert i K)) + (#D + #A) + #(insert i K \ A) + 1 = _
  omega

theorem build_pairs (hD : D ⊆ insert i K) (hA : A ⊆ insert i K \ D) (ne : D.Nonempty) :
    Pairs (build i j s K D A) i j s K := by
  have hA' : A ⊆ insert i K := hA.trans sdiff_subset
  refine ⟨fun l a b => (h.axis_build hD hA' b).mpr (Or.inl (mem_free.mpr ⟨a, b⟩)), fun l hl => ?_, ?_⟩
  · by_cases g : l ∈ A
    · exact Or.inl ((h.axis_build hD hA' (h.outside hl)).mpr (Or.inr (Or.inr g)))
    · exact Or.inr ((h.mate_build hD hA' hl).mpr g)
  · obtain ⟨l, hl⟩ := ne
    exact ⟨l, hD hl, (h.axis_build hD hA' (h.outside (hD hl))).mpr (Or.inr (Or.inl hl)),
      (h.mate_build hD hA' (hD hl)).mpr fun g => (mem_sdiff.mp (hA g)).2 hl⟩

def doubled (i j : Fin r) (s : Space r) (K : Finset (Fin r)) (S : Finset (Space r)) : Finset (Fin r) :=
  (insert i K).filter fun l => axis l ∈ S ∧ mate i j s l ∈ S

def single (i j : Fin r) (s : Space r) (K : Finset (Fin r)) (S : Finset (Space r)) : Finset (Fin r) :=
  (insert i K).filter fun l => mate i j s l ∉ S

omit h in
theorem single_sub : single i j s K S ⊆ insert i K \ doubled i j s K S := fun l hl => by
  obtain ⟨a, b⟩ := mem_filter.mp hl
  exact mem_sdiff.mpr ⟨a, fun g => b (mem_filter.mp g).2.2⟩

theorem build_self (hS : S ⊆ axes r ∪ F) (p : Pairs S i j s K) :
    build i j s K (doubled i j s K S) (single i j s K S) = S := by
  have hD : doubled i j s K S ⊆ insert i K := filter_subset _ _
  have hA : single i j s K S ⊆ insert i K := filter_subset _ _
  have eq : ∀ v ∈ axes r ∪ F, (v ∈ build i j s K (doubled i j s K S) (single i j s K S) ↔ v ∈ S) := by
    intro v hv
    rcases h.member v hv with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
    · have := mem_free.mp hl
      exact ⟨fun _ => p.1 l this.1 this.2, fun _ => (h.axis_build hD hA this.2).mpr (Or.inl hl)⟩
    · rw [h.axis_build hD hA (h.outside hl), doubled, single, mem_filter, mem_filter]
      have := p.2.1 l hl
      constructor
      · rintro (g | g | g)
        · exact ((mem_free.mp g).1 hl).elim
        · exact g.2.1
        · exact this.resolve_right g.2
      · intro g
        by_cases c : mate i j s l ∈ S
        · exact Or.inr (Or.inl ⟨hl, g, c⟩)
        · exact Or.inr (Or.inr ⟨hl, c⟩)
    · rw [h.mate_build hD hA hl, single, mem_filter, not_and, not_not]
      exact ⟨fun g => g hl, fun g _ => g⟩
  ext v
  constructor
  · exact fun hv => (eq v (h.build_sub hD hA hv)).mp hv
  · exact fun hv => (eq v (hS hv)).mpr hv

theorem number_eq (u : ℕ) :
    number (r+u) (axes r ∪ F : Set (Space r)) = (#F+1).choose (u+1) * 2^(#F-u) := by
  have cM : #(insert i K) = #F + 1 := by rw [card_insert_of_notMem h.2.1, h.card_eq]
  have two := h.two
  rw [← coe_union, number_finset]
  have count : ((insert i K).powersetCard (u+1)).sum (fun D => #(insert i K \ D).powerset) =
      (#F+1).choose (u+1) * 2^(#F-u) := by
    rw [sum_congr rfl fun D hD => by
      obtain ⟨sub, card⟩ := mem_powersetCard.mp hD
      rw [card_powerset, card_sdiff_of_subset sub, cM, card, Nat.add_sub_add_right], sum_const, smul_eq_mul,
      card_powersetCard, cM]
  rw [← count, ← card_sigma]
  symm
  refine card_nbij' (fun p => build i j s K p.1 p.2) (fun S => ⟨doubled i j s K S, single i j s K S⟩)
    ?_ ?_ ?_ ?_
  · rintro ⟨D, A⟩ hp
    obtain ⟨hD, hA⟩ := mem_sigma.mp (mem_coe.mp hp)
    obtain ⟨sub, card⟩ := mem_powersetCard.mp hD
    have hA := mem_powerset.mp hA
    have ne : D.Nonempty := card_pos.mp (by simp only at card; omega)
    have size : #(build i j s K D A) + 1 = r + #D := h.build_card sub hA
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨h.build_sub sub (hA.trans sdiff_subset), by
        have card : #D = u+1 := card
        change #(build i j s K D A) = r+u
        omega⟩,
      h.spans_of_pairs (h.build_pairs sub hA ne)⟩)
  · intro S hS
    obtain ⟨hS, sp⟩ := mem_filter.mp (mem_coe.mp hS)
    obtain ⟨sub, card⟩ := mem_powersetCard.mp hS
    have size := h.build_card (D := doubled i j s K S) (filter_subset _ _) single_sub
    rw [h.build_self sub (h.pairs_of_spans sub sp), card] at size
    exact mem_coe.mpr (mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨filter_subset _ _, by simp only; omega⟩,
      mem_powerset.mpr single_sub⟩)
  · rintro ⟨D, A⟩ hp
    obtain ⟨hD, hA⟩ := mem_sigma.mp (mem_coe.mp hp)
    obtain ⟨sub, -⟩ := mem_powersetCard.mp hD
    have hA := mem_powerset.mp hA
    have hA' : A ⊆ insert i K := hA.trans sdiff_subset
    have e1 : doubled i j s K (build i j s K D A) = D := by
      ext l
      rw [doubled, mem_filter]
      constructor
      · rintro ⟨hl, a, b⟩
        rcases (h.axis_build sub hA' (h.outside hl)).mp a with g | g | g
        · exact ((mem_free.mp g).1 hl).elim
        · exact g
        · exact ((h.mate_build sub hA' hl).mp b g).elim
      · intro hl
        exact ⟨sub hl, (h.axis_build sub hA' (h.outside (sub hl))).mpr (Or.inr (Or.inl hl)),
          (h.mate_build sub hA' (sub hl)).mpr fun g => (mem_sdiff.mp (hA g)).2 hl⟩
    have e2 : single i j s K (build i j s K D A) = A := by
      ext l
      rw [single, mem_filter]
      constructor
      · rintro ⟨hl, a⟩
        by_contra g
        exact a ((h.mate_build sub hA' hl).mpr g)
      · intro hl
        exact ⟨hA' hl, fun g => (h.mate_build sub hA' (hA' hl)).mp g hl⟩
    simp only [e1, e2]
  · intro S hS
    obtain ⟨hS, sp⟩ := mem_filter.mp (mem_coe.mp hS)
    have sub := (mem_powersetCard.mp hS).1
    exact h.build_self sub (h.pairs_of_spans sub sp)

theorem polynomial : X * spanning F = (2+X)^(#F+1) - 2^(#F+1) := by
  have e : ∀ u ∈ range (#F+1), X * monomial u ((number (r+u) (axes r ∪ F : Set (Space r)) : ℕ) : ℚ) =
      X^(u+1) * 2^(#F+1-(u+1)) * (((#F+1).choose (u+1) : ℕ) : ℚ[X]) := by
    intro u _
    rw [h.number_eq, ← C_mul_X_pow_eq_monomial, Nat.add_sub_add_right]
    push_cast
    simp only [map_mul, map_pow, map_natCast, map_ofNat]
    ring
  rw [spanning, mul_sum, sum_congr rfl e, add_comm (2 : ℚ[X]) X, add_pow, sum_range_succ' _ (#F+1)]
  simp

/-- The coefficients of the normalized polynomial. -/
theorem ratio {u : ℕ} (hu : u ≤ #F) :
    (number (r+u) (axes r ∪ F : Set (Space r)) : ℚ) / number r (axes r ∪ F : Set (Space r)) =
      (#F).choose u / ((u+1) * 2^u) := by
  have z := h.number_eq 0
  rw [Nat.add_zero, Nat.zero_add, Nat.choose_one_right, Nat.sub_zero] at z
  have a : ((#F+1).choose (u+1) : ℚ) * (u+1) = (#F+1) * (#F).choose u := by
    exact_mod_cast (Nat.add_one_mul_choose_eq (#F) u).symm
  have p : (2 : ℚ)^(#F) = 2^(#F-u) * 2^u := by rw [← pow_add, Nat.sub_add_cancel hu]
  have t : (#F + 1 : ℚ) ≠ 0 := by positivity
  rw [h.number_eq, z, div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  rw [p]
  linear_combination (2 : ℚ)^(#F-u) * 2^u * a

end Star
end SignProjection.Spanning
