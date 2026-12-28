module

public import Review.MarginGainProof.Swap

@[expose] public section

/-! # Many squares from one: exchanging two rows in some columns -/

noncomputable section
namespace MarginGain
open Finset MarginCost MarginLowRank MarginGood Module
open scoped Classical

variable {n : ℕ}

/-- The rows i and i' are exchanged in the columns of C. -/
def exch (X : Table n n) (i i' : Fin n) (C : Finset (Fin n)) : Table n n := fun r j =>
  if j ∈ C then X (Equiv.swap i i' r) j else X r j

lemma exch_exch (X : Table n n) (i i' : Fin n) (C : Finset (Fin n)) : exch (exch X i i' C) i i' C = X := by
  funext r j; unfold exch; split_ifs <;> simp

lemma exch_off (X : Table n n) (i i' : Fin n) (C : Finset (Fin n)) {r : Fin n} (h : r ≠ i) (h' : r ≠ i') : exch X i i' C r = X r := by
  funext j; unfold exch; rw [Equiv.swap_apply_of_ne_of_ne h h', ite_self]

/-- The change of an exchange. -/
def chg (X : Table n n) (i i' : Fin n) (C : Finset (Fin n)) (j : Fin n) : ℝ := if j ∈ C then ent X i j - ent X i' j else 0

lemma ent_exch (X : Table n n) {i i' : Fin n} (ne : i ≠ i') (C : Finset (Fin n)) (r j : Fin n) :
    ent (exch X i i' C) r j = ent X r j - (if r = i then 1 else if r = i' then -1 else 0) * chg X i i' C j := by
  by_cases h : r = i
  · subst h; rw [ite_eq_left rfl]; unfold ent exch chg ent
    split_ifs <;> simp_all
  · by_cases h' : r = i'
    · subst h'; rw [ite_eq_right h, ite_eq_left rfl]; unfold ent exch chg ent
      split_ifs <;> simp_all
    · rw [ite_eq_right h, ite_eq_right h', zero_mul, sub_zero]; unfold ent; rw [exch_off X i i' C h h']

/-- Exchanging matched columns of the two types keeps the line sums. -/
lemma exch_reg {a c t : ℕ} {X : Table n n} (reg : Reg a c X) {i i' : Fin n} (ne : i ≠ i') (f g : Fin t ↪ Fin n)
    (hf : ∀ s, X i (f s) = true ∧ X i' (f s) = false) (hg : ∀ s, X i (g s) = false ∧ X i' (g s) = true) (S : Finset (Fin t)) :
    Reg a c (exch X i i' (S.map f ∪ S.map g)) := by
  have dis : Disjoint (S.map f) (S.map g) := by
    rw [disjoint_left]; intro j h1 h2
    obtain ⟨s, -, rfl⟩ := mem_map.1 h1
    obtain ⟨s', -, e⟩ := mem_map.1 h2
    have := (hg s').1; rw [e, (hf s).1] at this; simp at this
  have tot : ∑ j, chg X i i' (S.map f ∪ S.map g) j = 0 := by
    unfold chg
    rw [sum_ite_mem, univ_inter, sum_union dis, sum_map, sum_map, ← sum_add_distrib]
    apply sum_eq_zero; intro s _
    simp [ent, hf s, hg s]
  constructor
  · intro r
    have : ∑ j, ent (exch X i i' (S.map f ∪ S.map g)) r j = a := by
      simp only [ent_exch X ne]
      rw [sum_sub_distrib, ent_row reg, ← mul_sum, tot]; ring
    have e : ((∑ j, (exch X i i' (S.map f ∪ S.map g) r j).toNat : ℕ) : ℝ) = a := by
      rw [← this]; push_cast; apply sum_congr rfl; intro j _; unfold ent; split_ifs with h
      · rw [h]; simp
      · simp only [Bool.not_eq_true] at h; rw [h]; simp
    exact_mod_cast e
  · intro j
    rw [← reg.2 j]
    unfold exch
    split_ifs
    · exact Equiv.sum_comp (Equiv.swap i i') fun r => (X r j).toNat
    · rfl

/-- Two tables with the same exchange. -/
theorem exch_inj {a t : ℕ} {p τ : ℝ} (hn : 0 < n) (a0 : 0 < a) (ha : (a : ℝ) = p * n) {X Y : Table n n}
    (rX : Reg a a X) (rY : Reg a a Y) (rk : (tab ℝ X).rank = (tab ℝ Y).rank) {i i' : Fin n} (ne : i ≠ i')
    {C C' : Finset (Fin n)} (cC : #C ≤ 2 * t) (cC' : #C' ≤ 2 * t) (ht : 4 * (t : ℝ) ≤ τ * n) (two : 2 ≤ τ * n)
    (e : exch X i i' C = exch Y i i' C') (n1 : ¬ SparseCol τ p Y) (n2 : ¬ SparseCol τ p (flip Y)) : X = Y := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = exch X i i' C := ⟨_, rfl⟩
  have eX : X = exch Z i i' C := by rw [hZ, exch_exch]
  have eY : Y = exch Z i i' C' := by rw [hZ, e, exch_exch]
  by_contra hne
  let w : Fin n → ℝ := fun j => chg Z i i' C' j - chg Z i i' C j
  have hd : ∀ r j, ent X r j = ent Y r j + (if r = i then 1 else if r = i' then -1 else 0) * w j := by
    intro r j; rw [eX, eY, ent_exch Z ne, ent_exch Z ne]; simp only [w]; ring
  have w0 : w ≠ 0 := by
    intro h
    apply hne
    funext r j
    have := hd r j
    rw [h] at this
    simp only [Pi.zero_apply, mul_zero, add_zero] at this
    unfold ent at this
    cases h1 : X r j <;> cases h2 : Y r j <;> simp [h1, h2] at this ⊢
  have wt : ∀ j, w j = -1 ∨ w j = 0 ∨ w j = 1 := by
    intro j; simp only [w, chg, ent]
    split_ifs <;> norm_num
  have wc : (#{j | w j ≠ 0} : ℝ) ≤ τ * n := by
    have h1 : (univ.filter fun j => w j ≠ 0) ⊆ C ∪ C' := by
      intro j hj
      have := (mem_filter.1 hj).2
      by_contra h
      rw [mem_union, not_or] at h
      apply this; simp only [w, chg]; rw [ite_eq_right h.1, ite_eq_right h.2, sub_zero]
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 : (#(univ.filter fun j => w j ≠ 0) : ℝ) ≤ 4 * t := by exact_mod_cast h2.trans (by omega : #C + #C' ≤ 4 * t)
    linarith
  rcases two_originals hn a0 ha rX rY rk ne hd w0 wt wc two with h | h
  · exact n1 h
  · exact n2 h

/-- Two rows with many columns of either type. -/
lemma two_rows {a t : ℕ} {p : ℝ} (hn : 0 < n) (ha : (a : ℝ) = p * n) (X : Table n n) (reg : Reg a a X)
    (ht : (t : ℝ) ≤ p * (1 - p) * n) (t1 : 1 ≤ t) : ∃ (i i' : Fin n) (f g : Fin t ↪ Fin n), i ≠ i' ∧
      (∀ s, X i (f s) = true ∧ X i' (f s) = false) ∧ ∀ s, X i (g s) = false ∧ X i' (g s) = true := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  let N : Fin n → Fin n → ℝ := fun i i' => ∑ j, ent X i j * (1 - ent X i' j)
  have tot : ∑ i, ∑ i', N i i' = n * (a * (n - a)) := by
    calc _ = ∑ j, (∑ i, ent X i j) * ∑ i', (1 - ent X i' j) := by
          simp only [N, sum_mul_sum]
          rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
      _ = _ := by simp only [ent_col reg, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  obtain ⟨i, i', big⟩ : ∃ i i', p * (1 - p) * n ≤ N i i' := by
    by_contra h
    push Not at h
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : ∑ i, ∑ i', N i i' < ∑ _i : Fin n, ∑ _i' : Fin n, p * (1 - p) * n :=
      sum_lt_sum_of_nonempty univ_nonempty fun i _ => sum_lt_sum_of_nonempty univ_nonempty fun i' _ => h i i'
    rw [tot, ha] at this
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have e : (n : ℝ) * (p * n * (n - p * n)) = n * (n * (p * (1 - p) * n)) := by ring
    linarith
  have c1 : N i i' = #{j | X i j = true ∧ X i' j = false} := by
    rw [card_filter]; push_cast; apply sum_congr rfl; intro j _
    unfold ent; cases X i j <;> cases X i' j <;> simp
  have c2 : N i i' = #{j | X i j = false ∧ X i' j = true} := by
    have : N i i' = N i' i := by
      have e1 : N i i' - N i' i = ∑ j, ent X i j - ∑ j, ent X i' j := by
        simp only [N]; rw [← sum_sub_distrib, ← sum_sub_distrib]; apply sum_congr rfl; intro j _; ring
      rw [ent_row reg, ent_row reg] at e1; linarith
    rw [this, card_filter]; push_cast; apply sum_congr rfl; intro j _
    unfold ent; cases X i j <;> cases X i' j <;> simp
  have pick : ∀ T : Finset (Fin n), (t : ℝ) ≤ #T → ∃ f : Fin t ↪ Fin n, ∀ s, f s ∈ T := by
    intro T hT
    obtain ⟨T', h1, h2⟩ := exists_subset_card_eq (s := T) (n := t) (by exact_mod_cast hT)
    let e := (T'.equivFinOfCardEq h2).symm
    exact ⟨⟨fun s => e s, fun s s' h => e.injective (Subtype.ext h)⟩, fun s => h1 (e s).2⟩
  obtain ⟨f, hf⟩ := pick _ (by rw [← c1]; linarith)
  obtain ⟨g, hg⟩ := pick _ (by rw [← c2]; linarith)
  refine ⟨i, i', f, g, ?_, fun s => (mem_filter.1 (hf s)).2, fun s => (mem_filter.1 (hg s)).2⟩
  rintro rfl
  have := (mem_filter.1 (hf ⟨0, by omega⟩)).2
  rw [this.1] at this; simp at this

end MarginGain
