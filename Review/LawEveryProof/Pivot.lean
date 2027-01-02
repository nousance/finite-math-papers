module

public import Review.LawEveryProof.OneRow
public import FiniteMath.Corank.Corner
public import Mathlib.Data.Fintype.Sort

@[expose] public section

/-!
# Counting by an invertible block (Lemma 17.4)

Paper 1's `Corner` provides the pivot, its Schur complement and the sorted positions. Here the product weight is split into the
pivot, the two blocks beside it and the corner. The corner is determined by the other blocks, so it costs one power of the
largest weight for every entry.
-/

noncomputable section
namespace FiniteMath.LawEvery
open Finset Matrix
open scoped Classical

variable {ι : Type} [Fintype ι] {n t : ℕ}

/-- The indices of the pivot and the other indices, in one sum type. -/
def split (s : Corner.Positions n t) : Fin t ⊕ Fin (n - t) ≃ Fin n :=
  finSumEquivOfFinset s.property (by rw [card_compl, Fintype.card_fin, s.property])

theorem split_inl (s : Corner.Positions n t) (i : Fin t) : split s (Sum.inl i) = Corner.pick s i :=
  finSumEquivOfFinset_inl _ _ _

theorem split_inr (s : Corner.Positions n t) (i : Fin (n - t)) : split s (Sum.inr i) = Corner.rest s i :=
  finSumEquivOfFinset_inr _ _ _

/-- The pivot, the rows below it, the columns to its right, and the corner. -/
abbrev Blocks (ι : Type) (n t : ℕ) := (Matrix (Fin t) (Fin t) ι × (Fin (n - t) → Fin t → ι)) ×
  ((Fin (n - t) → Fin t → ι) × Matrix (Fin (n - t)) (Fin (n - t)) ι)

/-- The entries of the matrix made of four blocks. -/
def entry (z : Blocks ι n t) : Fin t ⊕ Fin (n - t) → Fin t ⊕ Fin (n - t) → ι
  | .inl i, .inl j => z.1.1 i j
  | .inl i, .inr j => z.2.1 j i
  | .inr i, .inl j => z.1.2 i j
  | .inr i, .inr j => z.2.2 i j

omit [Fintype ι] in
@[simp] theorem entry_ll (z : Blocks ι n t) (i j : Fin t) : entry z (.inl i) (.inl j) = z.1.1 i j := rfl
omit [Fintype ι] in
@[simp] theorem entry_lr (z : Blocks ι n t) (i : Fin t) (j : Fin (n - t)) : entry z (.inl i) (.inr j) = z.2.1 j i := rfl
omit [Fintype ι] in
@[simp] theorem entry_rl (z : Blocks ι n t) (i : Fin (n - t)) (j : Fin t) : entry z (.inr i) (.inl j) = z.1.2 i j := rfl
omit [Fintype ι] in
@[simp] theorem entry_rr (z : Blocks ι n t) (i j : Fin (n - t)) : entry z (.inr i) (.inr j) = z.2.2 i j := rfl

/-- Put the four blocks together. -/
def glue (r c : Corner.Positions n t) : Blocks ι n t ≃ Matrix (Fin n) (Fin n) ι where
  toFun z := fun i j => entry z ((split r).symm i) ((split c).symm j)
  invFun X := ((fun i j => X (split r (Sum.inl i)) (split c (Sum.inl j)),
      fun i j => X (split r (Sum.inr i)) (split c (Sum.inl j))),
    (fun j i => X (split r (Sum.inl i)) (split c (Sum.inr j)),
      fun i j => X (split r (Sum.inr i)) (split c (Sum.inr j))))
  left_inv z := by
    obtain ⟨⟨U, Y⟩, Z, C⟩ := z
    simp only [Equiv.symm_apply_apply]
    rfl
  right_inv X := by
    funext i j
    obtain ⟨i, rfl⟩ := (split r).surjective i
    obtain ⟨j, rfl⟩ := (split c).surjective j
    simp only [Equiv.symm_apply_apply]
    rcases i with i | i <;> rcases j with j | j <;> rfl

omit [Fintype ι] in
theorem glue_apply (r c : Corner.Positions n t) (z : Blocks ι n t) (i j : Fin t ⊕ Fin (n - t)) :
    glue r c z (split r i) (split c j) = entry z i j := by
  change entry z ((split r).symm (split r i)) ((split c).symm (split c j)) = _
  simp only [Equiv.symm_apply_apply]

omit [Fintype ι] in
/-- The product weight of the matrix is the product of those of the blocks. -/
theorem glue_weight (w : ι → ℝ) (r c : Corner.Positions n t) (z : Blocks ι n t) :
    ∏ i, ∏ j, w (glue r c z i j) = (∏ i, ∏ j, w (z.1.1 i j)) *
      ((∏ i, word w (z.1.2 i)) * (∏ j, word w (z.2.1 j)) * ∏ i, ∏ j, w (z.2.2 i j)) := by
  rw [← (split r).prod_comp]
  simp_rw [← (split c).prod_comp fun j => w (glue r c z _ j), glue_apply]
  simp only [Fintype.prod_sum_type, entry_ll, entry_lr, entry_rl, entry_rr, prod_mul_distrib, word]
  rw [prod_comm (f := fun (x : Fin t) (y : Fin (n - t)) => w (z.2.1 y x))]
  ring

/-- A matrix with prescribed entries has at most the probability `p^(R R)`, and none if some entry is not a letter. -/
theorem corner_le {F : Type*} (b : ι → F) (hb : Function.Injective b) (w : ι → ℝ) (hw : ∀ s, 0 ≤ w s) {R : ℕ}
    (g : Fin R → Fin R → F) :
    ∑ C : Matrix (Fin R) (Fin R) ι, (if ∀ i j, g i j = b (C i j) then ∏ i, ∏ j, w (C i j) else 0) ≤
      if ∀ i j, ∃ s, g i j = b s then largest w ^ (R * R) else 0 := by
  by_cases h : ∀ i j, ∃ s, g i j = b s
  · obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin R) (Fin R) ι, ∀ i j, g i j = b (C i j) :=
      ⟨fun i j => (h i j).choose, fun i j => (h i j).choose_spec⟩
    rw [ite_eq_left fun i j => ⟨C i j, hC i j⟩, Fintype.sum_eq_single C fun C' hC' => ite_eq_right fun h' => hC' ?_,
      ite_eq_left hC]
    · refine (Finset.prod_le_prod₀ (fun i _ => prod_nonneg fun j _ => hw _) fun i _ =>
        Finset.prod_le_prod₀ (fun j _ => hw _) fun j _ => le_largest w (C i j)).trans_eq ?_
      simp [pow_mul]
    · ext i j
      exact hb ((h' i j).symm.trans (hC i j))
  · rw [ite_eq_right h, Fintype.sum_eq_zero _ fun C => ite_eq_right fun h' => h fun i j => ⟨C i j, h' i j⟩]

/-- The probability for one position of the pivot. -/
theorem pivot_le {F : Type*} [Field F] (b : ι → F) (hb : Function.Injective b) (w : ι → ℝ) (hw : ∀ s, 0 < w s)
    (hs : ∑ s, w s = 1) (η K : ℝ) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hI : ∀ V : Matrix (Fin t) (Fin t) F, IsUnit V.det → Incidence w (Compat b V) η K) (r c : Corner.Positions n t) :
    mass w (fun X : Matrix (Fin n) (Fin n) ι =>
      ((X.map b).submatrix (Corner.pick r) (Corner.pick c)).det ≠ 0 ∧ (X.map b).rank ≤ t) ≤
        largest w ^ ((n - t) * (n - t)) * ∏ i ∈ range (n - t), (K + η ^ (i + 1)) := by
  have hw0 (s) : 0 ≤ w s := (hw s).le
  set B := largest w ^ ((n - t) * (n - t)) * ∏ i ∈ range (n - t), (K + η ^ (i + 1)) with hB
  have hl : 0 ≤ largest w := Real.iSup_nonneg hw0
  have hB0 : 0 ≤ B := mul_nonneg (pow_nonneg hl _) (prod_nonneg fun _ _ => by positivity)
  unfold mass
  rw [← (glue r c).sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hU (U : Matrix (Fin t) (Fin t) ι) : ∑ Y : Fin (n - t) → Fin t → ι,
      ∑ y : (Fin (n - t) → Fin t → ι) × Matrix (Fin (n - t)) (Fin (n - t)) ι,
        (if (((glue r c ((U, Y), y)).map b).submatrix (Corner.pick r) (Corner.pick c)).det ≠ 0 ∧
          ((glue r c ((U, Y), y)).map b).rank ≤ t then ∏ i, ∏ j, w (glue r c ((U, Y), y) i j) else 0) ≤
        (∏ i, ∏ j, w (U i j)) * B := by
    have hPU : 0 ≤ ∏ i, ∏ j, w (U i j) := prod_nonneg fun _ _ => prod_nonneg fun _ _ => hw0 _
    have hsub (Y y) : ((glue r c ((U, Y), y)).map b).submatrix (Corner.pick r) (Corner.pick c) = U.map b := by
      ext i j
      simp only [submatrix_apply, map_apply, ← split_inl, glue_apply, entry_ll]
    by_cases hdet : (U.map b).det = 0
    · rw [Fintype.sum_eq_zero _ fun Y => Fintype.sum_eq_zero _ fun y => ite_eq_right fun h => h.1 (by rw [hsub, hdet])]
      exact mul_nonneg hPU hB0
    set V := (U.map b)⁻¹ with hV
    have hVu : IsUnit V.det := (U.map b).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.2 hdet)
    -- the corner is determined
    have hcorner (Y y) (h : ((glue r c ((U, Y), y)).map b).rank ≤ t) (i j : Fin (n - t)) :
        ((fun k => b (Y i k)) ᵥ* V) ⬝ᵥ (fun k => b (y.1 j k)) = b (y.2 i j) := by
      have h1 := Corner.schur ((glue r c ((U, Y), y)).map b) (Corner.pick r) (Corner.pick c)
        (by rw [hsub]; exact hdet) h
      have h2 := congrFun (congrFun h1 (Corner.rest r i)) (Corner.rest c j)
      rw [Corner.completion, hsub, ← hV] at h2
      have h3 : b (y.2 i j) = ((glue r c ((U, Y), y)).map b) (Corner.rest r i) (Corner.rest c j) := by
        rw [map_apply, ← split_inr, ← split_inr, glue_apply, entry_rr]
      rw [h3, h2]
      refine Eq.symm ?_
      change ((fun k => ((glue r c ((U, Y), y)).map b) (Corner.rest r i) (Corner.pick c k)) ᵥ* V) ⬝ᵥ
        (fun k => ((glue r c ((U, Y), y)).map b) (Corner.pick r k) (Corner.rest c j)) = _
      simp only [map_apply, ← split_inr, ← split_inl, glue_apply, entry_rl, entry_lr]
    calc _ ≤ ∑ Y : Fin (n - t) → Fin t → ι, ∑ Z : Fin (n - t) → Fin t → ι, (∏ i, ∏ j, w (U i j)) *
            (largest w ^ ((n - t) * (n - t)) * if ∀ i j, Compat b V (Y i) (Z j) then
              (∏ i, word w (Y i)) * ∏ j, word w (Z j) else 0) := by
          refine sum_le_sum fun Y _ => ?_
          rw [Fintype.sum_prod_type]
          refine sum_le_sum fun Z _ => ?_
          have hYZ : 0 ≤ (∏ i, word w (Y i)) * ∏ j, word w (Z j) :=
            mul_nonneg (prod_nonneg fun _ _ => word_nonneg w hw0 _) (prod_nonneg fun _ _ => word_nonneg w hw0 _)
          have h4 := corner_le b hb w hw0 fun i j => ((fun k => b (Y i k)) ᵥ* V) ⬝ᵥ (fun k => b (Z j k))
          calc _ ≤ ∑ C : Matrix (Fin (n - t)) (Fin (n - t)) ι, (∏ i, ∏ j, w (U i j)) *
                  (((∏ i, word w (Y i)) * ∏ j, word w (Z j)) *
                    if ∀ i j, ((fun k => b (Y i k)) ᵥ* V) ⬝ᵥ (fun k => b (Z j k)) = b (C i j) then
                      ∏ i, ∏ j, w (C i j) else 0) := by
                refine sum_le_sum fun C _ => ?_
                split_ifs with h5 h6 h6
                · rw [glue_weight]
                · exact absurd (hcorner Y (Z, C) h5.2) h6
                · exact mul_nonneg hPU (mul_nonneg hYZ (prod_nonneg fun _ _ => prod_nonneg fun _ _ => hw0 _))
                · simp
            _ ≤ _ := by
                rw [← mul_sum, ← mul_sum]
                refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h4 hYZ).trans_eq ?_) hPU
                by_cases h5 : ∀ i j, Compat b V (Y i) (Z j)
                · have h6 : ∀ i j, ∃ s, ((fun k => b (Y i k)) ᵥ* V) ⬝ᵥ (fun k => b (Z j k)) = b s := h5
                  rw [ite_eq_left h6, ite_eq_left h5, mul_comm]
                · have h6 : ¬∀ i j, ∃ s, ((fun k => b (Y i k)) ᵥ* V) ⬝ᵥ (fun k => b (Z j k)) = b s := h5
                  rw [ite_eq_right h6, ite_eq_right h5, mul_zero, mul_zero]
      _ = (∏ i, ∏ j, w (U i j)) * (largest w ^ ((n - t) * (n - t)) *
            ∑ Y : Fin (n - t) → Fin t → ι, ∑ Z : Fin (n - t) → Fin t → ι, if ∀ i j, Compat b V (Y i) (Z j) then
              (∏ i, word w (Y i)) * ∏ j, word w (Z j) else 0) := by
          simp only [mul_sum]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hl _)) hPU
          exact pairs_le w hw hs (Compat b V) η K hη hK (hI V hVu) (n - t)
  refine (sum_le_sum fun U _ => (le_of_eq (Fintype.sum_congr _ _ fun Y => Fintype.sum_congr _ _ fun y =>
    ite_iff Iff.rfl _)).trans (hU U)).trans_eq ?_
  have h1 : ∑ U : Matrix (Fin t) (Fin t) ι, ∏ i, ∏ j, w (U i j) = 1 := by
    have := mass_true (I := Fin t) (J := Fin t) w hs
    simpa [mass] using this
  rw [← sum_mul, h1, one_mul]

/-- The union bound. -/
theorem mass_exists_le {I J A : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype A] (w : ι → ℝ)
    (hw : ∀ s, 0 ≤ w s) (E : A → Matrix I J ι → Prop) : mass w (fun X => ∃ i, E i X) ≤ ∑ i, mass w (E i) := by
  unfold mass
  rw [sum_comm]
  refine sum_le_sum fun X _ => ?_
  have h0 : 0 ≤ ∏ i, ∏ j, w (X i j) := prod_nonneg fun _ _ => prod_nonneg fun _ _ => hw _
  have h1 (i : A) : 0 ≤ if E i X then ∏ i, ∏ j, w (X i j) else 0 := by split_ifs; exacts [h0, le_rfl]
  by_cases h : ∃ i, E i X
  · rw [ite_eq_left h]
    obtain ⟨i, hi⟩ := h
    refine le_trans (le_of_eq ?_) (single_le_sum (fun i _ => h1 i) (mem_univ i))
    rw [ite_eq_left hi]
  · rw [ite_eq_right h]
    exact sum_nonneg fun i _ => h1 i

/-- Lemma 17.4, before the product is estimated. -/
theorem rank_eq_le {F : Type*} [Field F] (b : ι → F) (hb : Function.Injective b) (w : ι → ℝ) (hw : ∀ s, 0 < w s)
    (hs : ∑ s, w s = 1) (η K : ℝ) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hI : ∀ V : Matrix (Fin t) (Fin t) F, IsUnit V.det → Incidence w (Compat b V) η K) :
    mass w (fun X : Matrix (Fin n) (Fin n) ι => (X.map b).rank = t) ≤
      (n.choose t : ℝ) ^ 2 * (largest w ^ ((n - t) * (n - t)) * ∏ i ∈ range (n - t), (K + η ^ (i + 1))) := by
  have hw0 (s) : 0 ≤ w s := (hw s).le
  refine (mass_mono w hw0 (E' := fun X : Matrix (Fin n) (Fin n) ι => ∃ z : Corner.Positions n t × Corner.Positions n t,
    ((X.map b).submatrix (Corner.pick z.1) (Corner.pick z.2)).det ≠ 0 ∧ (X.map b).rank ≤ t) fun X hX => ?_).trans ?_
  · obtain ⟨r, c, h⟩ := Corner.exists_pivot (X.map b) hX.ge
    exact ⟨(r, c), h, hX.le⟩
  · refine (mass_exists_le w hw0 _).trans
      ((sum_le_sum fun z _ => pivot_le b hb w hw hs η K hη hK hI z.1 z.2).trans_eq ?_)
    rw [sum_const, card_univ, Fintype.card_prod, Corner.card_positions, nsmul_eq_mul]
    push_cast
    ring

end FiniteMath.LawEvery
