module

public import Review.ExpansionProof.LinkFiberDefs

@[expose] public section

/-! # Full-rank sign boards from single-coordinate flips

The all-ones column and its flips outside the first coordinate already
span the ambient space. Including the remaining flip provides an extra
column direction when there are at least three rows.
-/

noncomputable section
namespace FiniteMath.Boundary.Links.Fiber

open Finset Expansion
open scoped Classical Matrix

variable {d n k : ℕ}

private theorem rank_of_flips (A : Board d n) (j₀ : Fin n) (h₀ : ∀ i, A i j₀ = 1)
    (hf : ∀ i : Fin d, i.val ≠ 0 → ∃ j, A i j = -1 ∧ ∀ u, u ≠ i → A u j = 1) :
    A.rank = d := by
  have hli : LinearIndependent ℝ A.row := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro g h
    have rel (j : Fin n) : ∑ u, g u * A u j = 0 := by
      exact (Finset.sum_apply (M := fun _ : Fin n => ℝ) j univ
        (fun i => g i • A.row i)).symm.trans (congrFun h j)
    have hs (i : Fin d) (hi : i.val ≠ 0) : g i = 0 := by
      obtain ⟨j, hj, hu⟩ := hf i hi
      have he : ∑ u, (g u * A u j₀ - g u * A u j) = 0 := by
        rw [sum_sub_distrib, rel, rel, sub_zero]
      rw [Fintype.sum_eq_single i] at he
      · rw [h₀, hj] at he
        linarith
      · intro u hui
        rw [h₀, hu u hui, sub_self]
    intro i
    by_cases hi : i.val = 0
    · have hz : ∑ u, g u = 0 := by simpa only [h₀, mul_one] using rel j₀
      rw [Fintype.sum_eq_single i (fun j hj => hs j (by omega))] at hz
      exact hz
    exact hs i hi
  rw [← Matrix.finrank_span_range_row, finrank_span_eq_card hli, Fintype.card_fin]

/-- A full-rank sign array exists whenever the column count is at least the row count. -/
theorem fullCount_pos (hdn : d ≤ n) : 0 < fullCount d n := by
  obtain ⟨e⟩ : Nonempty (Fin d ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa)
  let x : SignArray d n := fun i j => decide (i.val = 0 ∨ e i ≠ j)
  refine card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  by_cases hd : d = 0
  · have h := Matrix.rank_le_card_height (signMatrix x)
    rw [Fintype.card_fin] at h
    omega
  let z : Fin d := ⟨0, by omega⟩
  apply rank_of_flips _ (e z)
  · intro i
    by_cases hi : i = z
    · simp [signMatrix, x, hi, z]
    · simp [signMatrix, x, e.injective.ne hi]
  · intro i hi
    refine ⟨e i, by simp [signMatrix, x, hi], ?_⟩
    intro u hu
    simp [signMatrix, x, e.injective.ne hu]

private theorem common_row (h3 : 3 ≤ d) (a b : Option (Fin d)) :
    ∃ i, some i ≠ a ∧ some i ≠ b := by
  let z : Fin d := ⟨0, by omega⟩
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card
    (s := {a.getD z, b.getD z}) (t := univ)
    (card_le_two.trans_lt (by rw [card_univ, Fintype.card_fin]; omega))
  refine ⟨i, ?_, ?_⟩
  · rintro rfl
    exact hi (by simp)
  · rintro rfl
    exact hi (by simp)

private def flips (e : Option (Fin d) ↪ Fin n) : SignArray d n :=
  fun i j => decide (e (some i) ≠ j)

private theorem flips_rank (e : Option (Fin d) ↪ Fin n) : (signMatrix (flips e)).rank = d := by
  apply rank_of_flips _ (e none)
  · intro i
    simp [signMatrix, flips, e.injective.eq_iff]
  · intro i _
    refine ⟨e (some i), by simp [signMatrix, flips], ?_⟩
    intro u hu
    simp [signMatrix, flips, e.injective.eq_iff, hu]

private theorem blocks_injective {t : ℕ} (h3 : 3 ≤ d) (e : Option (Fin d) ↪ Fin n)
    (C : Core.SignedCopy n t) (hf : fits C.space (signMatrix (flips e))ᵀ) :
    Function.Injective (C.block ∘ e) := by
  let A := signMatrix (flips e)
  have read (i : Fin d) (j : Fin n) :
      Core.sign (C.orient j) * A i j = A i (C.rep (C.block j)) := by
    have he := C.mem_iff.mp (hf i) j
    change A i j = Core.sign (C.orient j) * A i (C.rep (C.block j)) at he
    rw [he, ← mul_assoc, Core.sign_mul_self, one_mul]
  intro a b hab
  change C.block (e a) = C.block (e b) at hab
  have same (i : Fin d) :
      Core.sign (C.orient (e a)) * A i (e a) = Core.sign (C.orient (e b)) * A i (e b) := by
    rw [read, read, hab]
  obtain ⟨u, hua, hub⟩ := common_row h3 a b
  have ho : Core.sign (C.orient (e a)) = Core.sign (C.orient (e b)) := by
    simpa [A, signMatrix, flips, e.injective.eq_iff, hua, hub] using same u
  have hi (i : Fin d) : some i = a ↔ some i = b := by
    have he := same i
    rw [ho] at he
    have hh : flips e i (e a) = flips e i (e b) :=
      Review.ExpansionGeometry.sign_injective (mul_left_cancel₀ (Core.sign_ne_zero _) he)
    simpa [flips, e.injective.eq_iff] using hh
  cases a with
  | some i => exact (hi i).mp rfl
  | none =>
    cases b with
    | some i => exact ((hi i).mpr rfl).symm
    | none => rfl

/-- Include all d single flips alongside the all-ones column. Two of
these d+1 columns always agree in at least one row, so they cannot be
opposites. They would have to lie in d+1 distinct copy blocks. -/
theorem exists_full_avoiding (hd : d+k=n) (hk : 0 < k) (h3 : 3 ≤ d) :
    ∃ x : SignArray d n, (signMatrix x).rank = d ∧
      ¬hits (Partition.family n k) (signMatrix x)ᵀ := by
  obtain ⟨e⟩ : Nonempty (Option (Fin d) ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_option, Fintype.card_fin, Fintype.card_fin]
      omega)
  refine ⟨flips e, flips_rank e, ?_⟩
  rintro ⟨V, hV, hf⟩
  obtain ⟨t, C, ht, rfl⟩ := Partition.mem_family.mp hV
  have hc := Fintype.card_le_of_injective _ (blocks_injective h3 e C hf)
  rw [Fintype.card_option, Fintype.card_fin, Fintype.card_fin] at hc
  omega

end FiniteMath.Boundary.Links.Fiber
end
