module

public import Review.CorankLowProof.Rank
public import Review.CorankLowProof.Types

@[expose] public section

/-! # Relations between four rows -/

noncomputable section
namespace CorankLow

open Finset Matrix
open scoped Classical

variable {l n : ℕ}

abbrev Rel (l : ℕ) := Finset (Fin l) × Col l

/-- Four places with signs. -/
def rels (l : ℕ) : Finset (Rel l) := univ.filter fun τ => #τ.1 = 4 ∧ ∀ a ∉ τ.1, τ.2 a = false

/-- The relation as a vector. -/
def rv (τ : Rel l) : Fin l → ℝ := fun a => if a ∈ τ.1 then sg (τ.2 a) else 0

/-- The columns that satisfy the relation. -/
def Wr (τ : Rel l) : Finset (Col l) := univ.filter fun v => rv τ ⬝ᵥ vec v = 0

theorem mem_Wr {τ : Rel l} {v : Col l} : v ∈ Wr τ ↔ rv τ ⬝ᵥ vec v = 0 := by simp [Wr]

theorem signs_on (S : Finset (Fin l)) : #(univ.filter fun e : Col l => ∀ a ∉ S, e a = false) = 2^#S := by
  have : (univ.filter fun e : Col l => ∀ a ∉ S, e a = false) =
      Fintype.piFinset fun a => if a ∈ S then (univ : Finset Bool) else {false} := by
    ext e
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun a => ?_
    split_ifs with h <;> simp [h]
  rw [this, Fintype.card_piFinset]
  have (a : Fin l) : #(if a ∈ S then (univ : Finset Bool) else {false}) = if a ∈ S then 2 else 1 := by
    split_ifs <;> simp
  simp only [this]
  rw [prod_ite]
  simp

theorem rels_card (l : ℕ) : #(rels l) = 16 * l.choose 4 := by
  have : rels l = (powersetCard 4 univ).biUnion fun S =>
      (univ.filter fun e : Col l => ∀ a ∉ S, e a = false).image fun e => (S, e) := by
    ext ⟨S, e⟩
    simp only [rels, mem_filter, mem_univ, true_and, mem_biUnion, mem_powersetCard, subset_univ,
      mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨S, h, e, h', rfl, rfl⟩
    · rintro ⟨S, h, e, h', rfl, rfl⟩
      exact ⟨h, h'⟩
  rw [this, card_biUnion]
  · rw [sum_congr rfl (g := fun _ => 16)]
    · simp [card_powersetCard, mul_comm]
    · intro S hS
      rw [card_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).2, signs_on,
        (mem_powersetCard.1 hS).2]
      rfl
  · intro S _ S' _ ne
    rw [Function.onFun, disjoint_left]
    rintro z h h'
    obtain ⟨e, -, rfl⟩ := mem_image.1 h
    obtain ⟨e', -, h⟩ := mem_image.1 h'
    exact ne (Prod.ext_iff.1 h).1.symm

/-- Words with a prescribed property on a set of places. -/
theorem local_card (S : Finset (Fin l)) (K : (S → Bool) → Prop) :
    #(univ.filter fun v : Col l => K fun a => v a.1) = #(univ.filter K) * 2^(l - #S) := by
  let e := Equiv.piEquivPiSubtypeProd (fun a : Fin l => a ∈ S) fun _ => Bool
  have : (univ.filter fun v : Col l => K fun a => v a.1).map e.toEmbedding =
      (univ.filter K) ×ˢ univ := by
    ext z
    simp only [mem_map_equiv, mem_filter, mem_univ, true_and, mem_product, and_true]
    have : (fun a : S => e.symm z a.1) = z.1 := by
      have := congrArg Prod.fst (e.apply_symm_apply z)
      exact this
    rw [this]
  rw [← card_map e.toEmbedding, this, card_product]
  congr 1
  simp [Fintype.card_subtype_compl]

def isg (b : Bool) : ℤ := if b then -1 else 1

theorem isg_cast (b : Bool) : ((isg b : ℤ) : ℝ) = sg b := by cases b <;> norm_num [isg, sg]

theorem count_four : ∀ e : Fin 4 → Bool,
    #(univ.filter fun w : Fin 4 → Bool => ∑ i, isg (xor (e i) (w i)) = 0) = 6 := by decide

theorem dot_rv (τ : Rel l) (v : Col l) :
    rv τ ⬝ᵥ vec v = ∑ a : τ.1, sg (xor (τ.2 a) (v a)) := by
  rw [sum_coe_sort τ.1 fun a => sg (xor (τ.2 a) (v a)), dotProduct, ← sum_filter_add_sum_filter_not
    univ (fun a => a ∈ τ.1)]
  rw [sum_congr rfl (g := fun _ => (0 : ℝ)) (s₁ := univ.filter fun a => ¬ a ∈ τ.1)]
  · rw [sum_const_zero, add_zero, filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun a ha => ?_
    simp [rv, ha, vec]
  · intro a ha
    simp [rv, (mem_filter.1 ha).2]

theorem Wr_card {τ : Rel l} (h : τ ∈ rels l) : #(Wr τ) = 6 * 2^(l-4) := by
  have hc : #τ.1 = 4 := (mem_filter.1 h).2.1
  have : Wr τ = univ.filter fun v : Col l =>
      (fun w : τ.1 → Bool => ∑ a : τ.1, sg (xor (τ.2 a) (w a)) = 0) fun a => v a.1 := by
    ext v
    rw [mem_Wr, dot_rv]
    simp
  rw [this, local_card τ.1 fun w : τ.1 → Bool => ∑ a : τ.1, sg (xor (τ.2 a) (w a)) = 0, hc]
  congr 1
  let e : τ.1 ≃ Fin 4 := τ.1.equivFinOfCardEq hc
  rw [← count_four fun i => τ.2 (e.symm i)]
  refine card_equiv (e.arrowCongr (Equiv.refl _)) fun w => ?_
  simp only [mem_filter, mem_univ, true_and]
  rw [← Int.cast_inj (α := ℝ), Int.cast_sum, Int.cast_zero, ← e.sum_comp]
  simp [isg_cast]

/-- Every relation between the columns allowed by `τ` is a multiple of `τ`. -/
theorem Wr_dual {τ : Rel l} (h : τ ∈ rels l) (w : Fin l → ℝ)
    (hw : ∀ v ∈ Wr τ, w ⬝ᵥ vec v = 0) : ∃ c : ℝ, w = c • rv τ := by
  have hc : #τ.1 = 4 := (mem_filter.1 h).2.1
  -- exchanging two places whose signs, corrected by `τ`, are opposite
  have dot_flip (v : Col l) (a : Fin l) : w ⬝ᵥ vec (Function.update v a (!(v a))) =
      w ⬝ᵥ vec v - 2 * (w a * sg (v a)) := by
    rw [dotProduct, dotProduct, ← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ (mem_univ a)]
    rw [sum_congr rfl (g := fun i => w i * vec v i) (s₁ := univ.erase a)]
    · simp [vec]; ring
    · intro i hi
      simp [vec, Function.update_of_ne (ne_of_mem_erase hi)]
  have rv_flip (v : Col l) (a : Fin l) : rv τ ⬝ᵥ vec (Function.update v a (!(v a))) =
      rv τ ⬝ᵥ vec v - 2 * (rv τ a * sg (v a)) := by
    rw [dotProduct, dotProduct, ← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ (mem_univ a)]
    rw [sum_congr rfl (g := fun i => rv τ i * vec v i) (s₁ := univ.erase a)]
    · simp [vec]; ring
    · intro i hi
      simp [vec, Function.update_of_ne (ne_of_mem_erase hi)]
  -- a word with prescribed opposite corrected signs at two places
  have word (a b : Fin l) (ha : a ∈ τ.1) (hb : b ∈ τ.1) (ab : a ≠ b) :
      ∃ v ∈ Wr τ, v a = τ.2 a ∧ v b = !(τ.2 b) := by
    have h2 : 2 ≤ #(τ.1.erase a |>.erase b) := by
      rw [card_erase_of_mem (mem_erase.2 ⟨ab.symm, hb⟩), card_erase_of_mem ha, hc]
    obtain ⟨c, hc', d, hd', cd⟩ := one_lt_card.1 h2
    have hcm := mem_of_mem_erase (mem_of_mem_erase hc')
    have hdm := mem_of_mem_erase (mem_of_mem_erase hd')
    have cb := ne_of_mem_erase hc'
    have ca := ne_of_mem_erase (mem_of_mem_erase hc')
    have db := ne_of_mem_erase hd'
    have da := ne_of_mem_erase (mem_of_mem_erase hd')
    have eq : τ.1 = {a, b, c, d} := by
      symm
      refine eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      · rw [hc, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simpa using cd
        · simp [cb.symm, db.symm]
        · simp [ab, ca.symm, da.symm]
    refine ⟨fun x => xor (τ.2 x) (decide (x = b ∨ x = d)), ?_, ?_, ?_⟩
    · rw [mem_Wr, dot_rv, sum_coe_sort τ.1 fun x => sg (xor (τ.2 x) (xor (τ.2 x) (decide (x = b ∨ x = d)))),
        eq, sum_insert, sum_insert, sum_insert, sum_singleton]
      · simp [ab, da.symm, cb, cd, sg]
      · simpa using cd
      · simp [cb.symm, db.symm]
      · simp [ab, ca.symm, da.symm]
    · simp [ab, da.symm]
    · simp
  have h2 : 1 < #τ.1 := by omega
  obtain ⟨a0, ha0, b0, hb0, ab0⟩ := one_lt_card.1 h2
  -- the corrected coefficients agree on the four places
  have agree (a b : Fin l) (ha : a ∈ τ.1) (hb : b ∈ τ.1) (ab : a ≠ b) :
      w a * sg (τ.2 a) = w b * sg (τ.2 b) := by
    obtain ⟨v, hv, va, vb⟩ := word a b ha hb ab
    have hv' : Function.update (Function.update v a (!(v a))) b
        (!(Function.update v a (!(v a)) b)) ∈ Wr τ := by
      rw [mem_Wr, rv_flip, rv_flip, mem_Wr.1 hv, Function.update_of_ne ab.symm, va, vb]
      simp only [rv, ha, hb, ite_true, sg_not]
      linear_combination 2 * sg_sq (τ.2 b) - 2 * sg_sq (τ.2 a)
    have := hw _ hv'
    rw [dot_flip, dot_flip, hw _ hv, Function.update_of_ne ab.symm, va, vb, sg_not] at this
    linarith
  refine ⟨w a0 * sg (τ.2 a0), funext fun a => ?_⟩
  change w a = _ * rv τ a
  by_cases ha : a ∈ τ.1
  · have : w a0 * sg (τ.2 a0) = w a * sg (τ.2 a) := by
      by_cases e : a0 = a
      · rw [e]
      · exact agree a0 a ha0 ha e
    rw [this, rv, ite_eq_left ha, mul_assoc, sg_sq, mul_one]
  · rw [rv, ite_eq_right ha, mul_zero]
    obtain ⟨v, hv, -, -⟩ := word a0 b0 ha0 hb0 ab0
    have hv' : Function.update v a (!(v a)) ∈ Wr τ := by
      rw [mem_Wr, rv_flip, mem_Wr.1 hv, rv, ite_eq_right ha]
      ring
    have := hw _ hv'
    rw [dot_flip, hw _ hv] at this
    have : w a * sg (v a) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (sg_ne _)

end CorankLow
