module

public import Review.BallsFiniteSearchProof.Adjoin
public import Review.BallsStabilityProof.Stable
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-! # Removing and adding full blocks -/

noncomputable section
namespace BallsFin
open Finset BallsMove
open BallsStab (Full)
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {d : ℕ}

/-- The same table up to the names of its lines. -/
def Same (X : Board ι) (Y : Board κ) (e f : ι ≃ κ) : Prop := ∀ i j, X i j = Y (e i) (f j)

section
variable {X : Board ι} {Y : Board κ} {e f : ι ≃ κ} (h : Same X Y e f)
include h

lemma same_row (i : ι) : (row X i).map f.toEmbedding = row Y (e i) := by
  ext j
  rw [mem_map_equiv, mem_row, mem_row, h, Equiv.apply_symm_apply]

lemma same_col (j : ι) : (col X j).map e.toEmbedding = col Y (f j) := by
  ext i
  rw [mem_map_equiv, mem_col, mem_col, h, Equiv.apply_symm_apply]

lemma same_regular : Regular X d ↔ Regular Y d := by
  unfold Regular
  rw [← e.forall_congr_right (q := fun i => #(row Y i) = d),
    ← f.forall_congr_right (q := fun i => #(col Y i) = d)]
  simp_rw [← same_row h, ← same_col h, card_map]

lemma same_full (i : ι) : Full X d i ↔ Full Y d (e i) := by
  unfold Full
  have : ({i' | row X i' = row X i} : Finset ι).map e.toEmbedding =
      ({i' | row Y i' = row Y (e i)} : Finset κ) := by
    ext i'
    rw [mem_map_equiv, mem_filter, mem_filter]
    simp only [mem_univ, true_and]
    rw [← same_row h, ← map_inj (f := f.toEmbedding), same_row h, Equiv.apply_symm_apply]
  rw [← this, card_map]

lemma same_nonfull : #{i | ¬ Full X d i} = #{i | ¬ Full Y d i} := by
  refine card_equiv e fun i => ?_
  simp only [mem_filter, mem_univ, true_and, same_full h]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
lemma same_all (A B : Finset ι) (b : Bool) : (∀ i : κ, e.symm i ∈ A → ∀ j : κ, f.symm j ∈ B →
    Y i j = b) ↔ ∀ i ∈ A, ∀ j ∈ B, X i j = b := by
  constructor
  · intro g i hi j hj
    rw [h]; exact g _ (by simpa using hi) _ (by simpa using hj)
  · intro g i hi j hj
    have := g _ hi _ hj
    rwa [h, e.apply_symm_apply, f.apply_symm_apply] at this

lemma same_boxes : #(boxes X) = #(boxes Y) := by
  refine card_equiv ((e.finsetCongr.prodCongr e.finsetCongr).prodCongr
    (f.finsetCongr.prodCongr f.finsetCongr)) fun p => ?_
  simp [boxes, Good, same_all h]

lemma same_changes (hX : Regular X d) : #(changes X d) = #(changes Y d) := by
  have hY := (same_regular h).mp hX
  have := same_boxes h
  rw [double_count _ d (update_mem _ d hX) (represents _ d hX),
    double_count _ d (update_mem _ d hY) (represents _ d hY)] at this
  omega

lemma same_F : F X d = F Y d := by
  refine sum_equiv (e.finsetCongr.prodCongr f.finsetCongr) (fun p => ?_) (fun p _ => ?_)
  · simp [rects, same_all h]
  · simp
end

/-- Number the lines with a given set first. -/
lemma order {n : ℕ} (hn : Fintype.card ι = n) (S : Finset ι) (hS : #S = d) :
    ∃ e : ι ≃ Fin d ⊕ Fin (n - d), (∀ i ∈ S, ∃ a, e i = .inl a) ∧ ∀ i ∉ S, ∃ b, e i = .inr b := by
  have h1 : Fintype.card {i // i ∈ S} = d := by rw [Fintype.card_coe, hS]
  have h2 : Fintype.card {i // ¬ i ∈ S} = n - d := by
    rw [Fintype.card_subtype_compl, h1, hn]
  refine ⟨(Equiv.sumCompl (· ∈ S)).symm.trans
    ((Fintype.equivFinOfCardEq h1).sumCongr (Fintype.equivFinOfCardEq h2)), ?_, ?_⟩
  · intro i hi
    refine ⟨Fintype.equivFinOfCardEq h1 ⟨i, hi⟩, ?_⟩
    rw [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hi]; rfl
  · intro i hi
    refine ⟨Fintype.equivFinOfCardEq h2 ⟨i, hi⟩, ?_⟩
    rw [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hi]; rfl

/-- Split off a full block. -/
lemma split {n : ℕ} (hn : Fintype.card ι = n) {X : Board ι} (hX : Regular X d) {i₀ : ι}
    (h : Full X d i₀) : ∃ (Y : Board (Fin (n - d))) (e f : ι ≃ Fin d ⊕ Fin (n - d)),
      Same X (adj d Y) e f := by
  obtain ⟨e, e1, e2⟩ := order hn {i' | row X i' = row X i₀} h
  obtain ⟨f, f1, f2⟩ := order hn (row X i₀) (hX.1 i₀)
  refine ⟨fun i j => X (e.symm (.inr i)) (f.symm (.inr j)), e, f, fun i j => ?_⟩
  by_cases hi : i ∈ ({i' | row X i' = row X i₀} : Finset ι)
  · obtain ⟨a, ha⟩ := e1 i hi
    have hr := (mem_filter.mp hi).2
    by_cases hj : j ∈ row X i₀
    · obtain ⟨b, hb⟩ := f1 j hj
      rw [ha, hb]
      rw [← hr, mem_row] at hj; exact hj
    · obtain ⟨b, hb⟩ := f2 j hj
      rw [ha, hb]
      rw [← hr, mem_row] at hj; simpa [adj] using hj
  · obtain ⟨a, ha⟩ := e2 i hi
    by_cases hj : j ∈ row X i₀
    · obtain ⟨b, hb⟩ := f1 j hj
      rw [ha, hb]
      have sub : ({i' | row X i' = row X i₀} : Finset ι) ⊆ col X j := fun i' hi' => by
        rw [mem_col, ← mem_row, (mem_filter.mp hi').2]; exact hj
      have eq := eq_of_subset_of_card_le sub (by rw [hX.2]; exact h.symm.le)
      rw [eq, mem_col] at hi; simpa [adj] using hi
    · obtain ⟨b, hb⟩ := f2 j hj
      rw [ha, hb]
      change X i j = X (e.symm (.inr a)) (f.symm (.inr b))
      rw [← ha, ← hb, e.symm_apply_apply, f.symm_apply_apply]

lemma adj_nonfull (hd : 0 < d) (Y : Board κ) :
    #{i | ¬ Full (adj d Y) d i} = #{i | ¬ Full Y d i} := by
  have ne (S : Finset κ) : (L (univ : Finset (Fin d)) : Finset (Fin d ⊕ κ)) ≠ R S := by
    intro h
    have : (Sum.inl (⟨0, hd⟩ : Fin d) : Fin d ⊕ κ) ∈ R S := by
      rw [← h]; exact mem_map_of_mem _ (mem_univ _)
    simp [R] at this
  have a1 (i : Fin d) : Full (adj d Y) d (.inl i) := by
    have : ({i' | row (adj d Y) i' = row (adj d Y) (.inl i)} : Finset (Fin d ⊕ κ)) = L univ := by
      ext (x | x)
      · simp [(adj_row Y).1]
      · simp [(adj_row Y).1, (adj_row Y).2, (ne _).symm]
    unfold Full; rw [this, card_map, card_univ, Fintype.card_fin]
  have a2 (i : κ) : Full (adj d Y) d (.inr i) ↔ Full Y d i := by
    have : ({i' | row (adj d Y) i' = row (adj d Y) (.inr i)} : Finset (Fin d ⊕ κ)) =
        R {i' | row Y i' = row Y i} := by
      ext (x | x)
      · simp [(adj_row Y).1, (adj_row Y).2, ne]
      · simp [(adj_row Y).2]
    unfold Full; rw [this, card_map]
  have : ({i | ¬ Full (adj d Y) d i} : Finset (Fin d ⊕ κ)) = R {i | ¬ Full Y d i} := by
    ext (x | x)
    · simp [a1]
    · simp [a2]
  rw [this, card_map]

/-- H = binom(2d, d) - 1. -/
def Hn (d : ℕ) : ℕ := (2 * d).choose d - 1

/-- The count of (11) without the center. -/
def val (d t : ℕ) (Y : Board κ) : ℕ := t.choose 2 * Hn d ^ 2 + t * F Y d + #(changes Y d)

/-- Every regular table is a number of full blocks and a rest without full block. -/
theorem decompose (hd : 0 < d) (n : ℕ) : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
    ∀ X : Board ι, Regular X d → ∃ (t m : ℕ) (Y : Board (Fin m)), Regular Y d ∧
      (∀ i, ¬ Full Y d i) ∧ n = t * d + m ∧ m = #{i | ¬ Full X d i} ∧
      F X d = F Y d + t * Hn d ^ 2 ∧ #(changes X d) = val d t Y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ι _ _ hn X hX
    by_cases hf : ∃ i, Full X d i
    · obtain ⟨i₀, hi₀⟩ := hf
      obtain ⟨Y', e, f, hs⟩ := split hn hX hi₀
      have hdn : d ≤ n := by rw [← hn, ← hX.1 i₀]; exact card_le_univ _
      have hY' : Regular Y' d := adj_regular.mp ((same_regular hs).mp hX)
      obtain ⟨t, m, Y, h1, h2, h3, h4, h5, h6⟩ :=
        ih (n - d) (by omega) (Fin (n - d)) (Fintype.card_fin _) Y' hY'
      refine ⟨t + 1, m, Y, h1, h2, ?_, ?_, ?_, ?_⟩
      · rw [add_mul, one_mul]; omega
      · rw [h4, same_nonfull hs, adj_nonfull hd]
      · rw [same_F hs, F_adj, h5, Hn]; ring
      · rw [same_changes hs hX, changes_adj hY', h6, h5, val, val, Nat.choose_succ_succ' t 1,
          Nat.choose_one_right]
        ring
    · push Not at hf
      let e : ι ≃ Fin n := Fintype.equivFinOfCardEq hn
      have hs : Same X (fun i j => X (e.symm i) (e.symm j)) e e := fun i j => by simp
      refine ⟨0, n, fun i j => X (e.symm i) (e.symm j), (same_regular hs).mp hX, fun i => ?_, by simp,
        ?_, ?_, ?_⟩
      · have := hf (e.symm i)
        rwa [same_full hs, Equiv.apply_symm_apply] at this
      · rw [filter_true_of_mem fun i _ => hf i, card_univ, hn]
      · rw [same_F hs]; simp
      · rw [same_changes hs hX, val]; simp

/-- Adjoin t full blocks. -/
theorem build (m : ℕ) (Y : Board (Fin m)) (hY : Regular Y d) (t : ℕ) :
    ∃ X : Board (Fin (t * d + m)), Regular X d ∧ F X d = F Y d + t * Hn d ^ 2 ∧
      #(changes X d) = val d t Y := by
  suffices H : ∀ n, n = t * d + m → ∃ X : Board (Fin n), Regular X d ∧
      F X d = F Y d + t * Hn d ^ 2 ∧ #(changes X d) = val d t Y from H _ rfl
  induction t with
  | zero =>
    rintro n h
    obtain rfl : n = m := by omega
    exact ⟨Y, hY, by simp, by simp [val]⟩
  | succ t ih =>
    rintro n rfl
    obtain ⟨X, h1, h2, h3⟩ := ih _ rfl
    let e : Fin ((t + 1) * d + m) ≃ Fin d ⊕ Fin (t * d + m) :=
      (finCongr (by ring)).trans finSumFinEquiv.symm
    have hs : Same (fun i j => adj d X (e i) (e j)) (adj d X) e e := fun i j => rfl
    have hr := (same_regular hs).mpr (adj_regular.mpr h1)
    refine ⟨_, hr, ?_, ?_⟩
    · rw [same_F hs, F_adj, h2, Hn]; ring
    · rw [same_changes hs hr, changes_adj h1, h2, h3, val, val, Nat.choose_succ_succ' t 1,
        Nat.choose_one_right]
      ring

/-- A regular table of any order at least d. -/
theorem cyclic (n : ℕ) (hd : 0 < d) (hn : d ≤ n) : ∃ X : Board (Fin n), Regular X d := by
  have : NeZero n := ⟨by omega⟩
  have c : #{j : Fin n | (j : ℕ) < d} = d := by rw [Fin.card_filter_val_lt]; omega
  refine ⟨fun i j => decide ((j - i : Fin n).val < d), fun i => ?_, fun j => ?_⟩
  · refine Eq.trans ?_ c
    refine card_equiv (Equiv.subRight i) fun j => ?_
    simp [mem_row]
  · refine Eq.trans ?_ c
    refine card_equiv (Equiv.subLeft j) fun i => ?_
    simp [mem_col]

end BallsFin
