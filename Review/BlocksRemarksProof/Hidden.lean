module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! # Slots that stay hidden together under uniform draws -/

noncomputable section
open Finset
open scoped Classical
namespace ChangingBlocks
namespace Hidden

abbrev Blk (ι : Type*) (b : ℕ) := {B : Finset ι // B.card = b}

variable {m b : ℕ}

def uniform (m b : ℕ) (_ : Blk (Fin m) b) : ℝ := 1 / (m.choose b : ℝ)

theorem blk_card : Fintype.card (Blk (Fin m) b) = m.choose b := by
  rw [Fintype.card_finset_len, Fintype.card_fin]

theorem cover_card (S : Finset (Fin m)) (hS : S.card ≤ b) :
    (univ.filter fun B : Blk (Fin m) b => S ⊆ B.1).card = (m - S.card).choose (b - S.card) := by
  have c : (powersetCard (b - S.card) (univ \ S)).card = (m - S.card).choose (b - S.card) := by
    rw [card_powersetCard, card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
  rw [← c]
  refine Finset.card_bij (fun B _ => B.1 \ S) (fun B hB => ?_) (fun B hB B' hB' e => ?_) fun D hD => ?_
  · have h := (mem_filter.mp hB).2
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) le_rfl, by
      rw [card_sdiff_of_subset h, B.2]⟩
  · have h := (mem_filter.mp hB).2
    have h' := (mem_filter.mp hB').2
    have e' : B.1 \ S = B'.1 \ S := e
    exact Subtype.ext (by rw [← sdiff_union_of_subset h, e', sdiff_union_of_subset h'])
  · obtain ⟨h1, h2⟩ := mem_powersetCard.mp hD
    have dis : Disjoint D S := disjoint_of_subset_left h1 sdiff_disjoint
    refine ⟨⟨D ∪ S, by rw [card_union_of_disjoint dis, h2]; omega⟩,
      mem_filter.mpr ⟨mem_univ _, subset_union_right⟩, ?_⟩
    change (D ∪ S) \ S = D
    rw [union_sdiff_right, sdiff_eq_self_of_disjoint dis]

theorem covered (hb : b ≤ m) (S : Finset (Fin m)) :
    ∑ B with S ⊆ B.1, uniform m b B = (b.choose S.card : ℝ) / m.choose S.card := by
  have p1 : (0:ℝ) < m.choose b := by exact_mod_cast Nat.choose_pos hb
  have sm : S.card ≤ m := by simpa using card_le_univ S
  have p2 : (0:ℝ) < m.choose S.card := by exact_mod_cast Nat.choose_pos sm
  simp only [uniform, sum_const, nsmul_eq_mul]
  rw [mul_one_div, div_eq_div_iff p1.ne' p2.ne']
  by_cases hS : S.card ≤ b
  · rw [cover_card S hS]
    have := Nat.choose_mul (n := m) hS
    have : ((m.choose b * b.choose S.card : ℕ):ℝ) = (m.choose S.card * (m - S.card).choose (b - S.card) : ℕ) := by
      rw [this]
    push_cast at this
    linarith
  · have : (univ.filter fun B : Blk (Fin m) b => S ⊆ B.1) = ∅ := by
      refine filter_eq_empty_iff.mpr fun B _ h => hS ?_
      rw [← B.2]; exact card_le_card h
    rw [this, Nat.choose_eq_zero_of_lt (not_le.mp hS)]
    simp

theorem pair (h2 : 2 ≤ b) (hb : b ≤ m) {i j : Fin m} (ij : i ≠ j) :
    ∑ B with i ∈ B.1 ∧ j ∈ B.1, uniform m b B = (b * (b-1) : ℝ) / (m * (m-1)) := by
  have e := covered hb {i, j}
  rw [card_pair ij] at e
  have c : (univ.filter fun B : Blk (Fin m) b => i ∈ B.1 ∧ j ∈ B.1) =
      univ.filter fun B : Blk (Fin m) b => {i, j} ⊆ B.1 := by
    ext B; simp [insert_subset_iff]
  have two (n : ℕ) : (n.choose 2 : ℝ) = n * (n-1) / 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]; push_cast; rw [ih]; ring
  rw [c, e, two, two]
  exact div_div_div_cancel_right₀ two_ne_zero _ _

/-- The weights with which the hidden sets are counted sum to one. -/
theorem signs {l b : ℕ} (h : l ≤ b) :
    ∑ j ∈ Icc 2 b, (-1:ℝ)^j * ((j:ℝ)-1) * l.choose j = if 2 ≤ l then 1 else 0 := by
  have e1 : ∑ j ∈ Icc 2 b, (-1:ℝ)^j * ((j:ℝ)-1) * l.choose j =
      ∑ j ∈ range (l+1), (-1:ℝ)^j * ((j:ℝ)-1) * l.choose j + 1 := by
    have a : ∑ j ∈ range (l+1), (-1:ℝ)^j * ((j:ℝ)-1) * l.choose j =
        ∑ j ∈ range (b+1), (-1:ℝ)^j * ((j:ℝ)-1) * l.choose j := by
      refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
      rw [Nat.choose_eq_zero_of_lt (by simpa using hj)]; simp
    have c : ∑ j ∈ range (b+1), (-1:ℝ)^j * ((j:ℝ)-1) * l.choose j =
        ∑ j ∈ insert 0 (Icc 2 b), (-1:ℝ)^j * ((j:ℝ)-1) * l.choose j := by
      refine (sum_subset (fun j hj => ?_) fun j hj hj' => ?_).symm
      · simp only [mem_insert, mem_Icc] at hj
        simp only [mem_range]; omega
      · simp only [mem_insert, mem_Icc, mem_range] at hj hj'
        obtain rfl : j = 1 := by omega
        simp
    rw [a, c, sum_insert (by simp)]
    simp
  have e2 (n : ℕ) : ∑ j ∈ range (n+1), (-1:ℝ)^j * n.choose j = if n = 0 then 1 else 0 := by
    have := Int.alternating_sum_range_choose (n := n)
    exact_mod_cast this
  rw [e1]
  have sp : ∑ j ∈ range (l+1), (-1:ℝ)^j * ((j:ℝ)-1) * l.choose j =
      ∑ j ∈ range (l+1), (-1:ℝ)^j * ((j:ℝ) * l.choose j) - ∑ j ∈ range (l+1), (-1:ℝ)^j * l.choose j := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [sp, e2]
  rcases l with _ | n
  · simp
  · rw [sum_range_succ']
    have d : ∑ j ∈ range (n+1), (-1:ℝ)^(j+1) * (((j+1 : ℕ):ℝ) * (n+1).choose (j+1)) =
        -((n+1 : ℕ):ℝ) * ∑ j ∈ range (n+1), (-1:ℝ)^j * n.choose j := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have k : (((n+1) * n.choose j : ℕ):ℝ) = ((n+1).choose (j+1) * (j+1) : ℕ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq n j
      push_cast at k ⊢
      rw [pow_succ]
      linear_combination (-1:ℝ)^j * k
    rw [d, e2]
    rcases n with _ | n
    · simp
    · simp

/-- The probability that some two slots lie in all N uniform blocks. -/
theorem some_pair (hb : b ≤ m) {N : ℕ} (hN : 1 ≤ N) :
    ∑ β : Fin N → Blk (Fin m) b with ∃ i j, i ≠ j ∧ ∀ k, i ∈ (β k).1 ∧ j ∈ (β k).1,
        ∏ k, uniform m b (β k) =
      ∑ j ∈ Icc 2 b, (-1:ℝ)^j * ((j:ℝ)-1) * m.choose j * ((b.choose j : ℝ) / m.choose j)^N := by
  let I (β : Fin N → Blk (Fin m) b) : Finset (Fin m) := univ.filter fun i => ∀ k, i ∈ (β k).1
  have Ib (β) : (I β).card ≤ b := by
    rw [← (β ⟨0, hN⟩).2]
    exact card_le_card fun i hi => (mem_filter.mp hi).2 _
  have two (β) : (∃ i j, i ≠ j ∧ ∀ k, i ∈ (β k).1 ∧ j ∈ (β k).1) ↔ 2 ≤ (I β).card := by
    rw [← Nat.lt_iff_add_one_le, one_lt_card]
    constructor
    · rintro ⟨i, j, ij, h⟩
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, fun k => (h k).1⟩, j, mem_filter.mpr ⟨mem_univ _, fun k => (h k).2⟩, ij⟩
    · rintro ⟨i, hi, j, hj, ij⟩
      exact ⟨i, j, ij, fun k => ⟨(mem_filter.mp hi).2 k, (mem_filter.mp hj).2 k⟩⟩
  have cnt (β) (j : ℕ) : ((I β).card.choose j : ℝ) =
      ∑ S ∈ powersetCard j (univ : Finset (Fin m)), if S ⊆ I β then 1 else 0 := by
    rw [← card_powersetCard, sum_boole]
    congr 2
    ext S
    simp [mem_powersetCard, and_comm]
  have each (S : Finset (Fin m)) : ∑ β : Fin N → Blk (Fin m) b,
      (∏ k, uniform m b (β k)) * (if S ⊆ I β then 1 else 0) =
        ((b.choose S.card : ℝ) / m.choose S.card)^N := by
    rw [← covered hb S, sum_filter]
    have := (prod_univ_sum (fun _ : Fin N => (univ : Finset (Blk (Fin m) b)))
      fun _ B => if S ⊆ B.1 then uniform m b B else 0).symm
    rw [Fintype.piFinset_univ, prod_const, card_univ, Fintype.card_fin] at this
    rw [← this]
    refine sum_congr rfl fun β _ => ?_
    by_cases h : S ⊆ I β
    · rw [ite_eq_left h, mul_one]
      exact prod_congr rfl fun k _ => (ite_eq_left fun i hi => (mem_filter.mp (h hi)).2 k).symm
    · rw [ite_eq_right h, mul_zero]
      obtain ⟨i, iS, hi⟩ := not_subset.mp h
      have : ¬ ∀ k, i ∈ (β k).1 := fun a => hi (mem_filter.mpr ⟨mem_univ _, a⟩)
      push Not at this
      obtain ⟨k, hk⟩ := this
      exact (prod_eq_zero (mem_univ k) (ite_eq_right fun a => hk (a iS))).symm
  rw [sum_filter]
  calc _ = ∑ β : Fin N → Blk (Fin m) b, ∑ j ∈ Icc 2 b, (-1:ℝ)^j * ((j:ℝ)-1) *
        ∑ S ∈ powersetCard j (univ : Finset (Fin m)),
          (∏ k, uniform m b (β k)) * (if S ⊆ I β then 1 else 0) := by
        refine sum_congr rfl fun β _ => ?_
        have s := signs (Ib β)
        have e : (∏ k, uniform m b (β k)) * (if 2 ≤ (I β).card then (1:ℝ) else 0) =
            if ∃ i j, i ≠ j ∧ ∀ k, i ∈ (β k).1 ∧ j ∈ (β k).1 then ∏ k, uniform m b (β k) else 0 := by
          by_cases h : 2 ≤ (I β).card
          · rw [ite_eq_left h, ite_eq_left ((two β).mpr h), mul_one]
          · rw [ite_eq_right h, ite_eq_right (fun a => h ((two β).mp a)), mul_zero]
        rw [← e, ← s, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [cnt, ← mul_sum]; ring
    _ = ∑ j ∈ Icc 2 b, (-1:ℝ)^j * ((j:ℝ)-1) * ∑ S ∈ powersetCard j (univ : Finset (Fin m)),
          ((b.choose S.card : ℝ) / m.choose S.card)^N := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [← mul_sum, sum_comm]
        congr 1
        exact sum_congr rfl fun S _ => each S
    _ = _ := by
        refine sum_congr rfl fun j _ => ?_
        rw [sum_congr rfl fun S hS => by rw [(mem_powersetCard.mp hS).2], sum_const, card_powersetCard,
          card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end Hidden
end ChangingBlocks
