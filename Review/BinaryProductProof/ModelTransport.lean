module

public import Review.BinaryProductProof.Model

@[expose] public section

/-! # Signed tables under transposition and realization

Evaluation identifies the tests on a swapped system with the original
points. For a reduced matrix, doubling the orientations retains the
individual row and column labels as well as their cardinalities.
-/

noncomputable section
namespace SignProjection.Model

open Finset
open scoped Classical

private def imageEquiv {α β : Type} [Fintype α] [DecidableEq β] (f : α → β) (hf : Function.Injective f) :
    α ≃ ↥(univ.image f) :=
  Equiv.ofBijective (fun x => ⟨f x, mem_image_of_mem f (mem_univ x)⟩) (by
    constructor
    · exact fun _ _ h => hf (congrArg Subtype.val h)
    · rintro ⟨y, hy⟩
      obtain ⟨x, _, rfl⟩ := mem_image.mp hy
      exact ⟨x, rfl⟩)

private def rowEquiv (S : System) : S.I ≃ S.swap.B :=
  imageEquiv (rowEval S.B) (fun i j h => S.sep i j fun f hf => congrFun h ⟨f, hf⟩)

private lemma swap_value (S : System) (i : S.swap.B) (j : S.B) :
    value S ((rowEquiv S).symm i) j = value S.swap j i :=
  congrArg (fun r : S.swap.B => r.val j) ((rowEquiv S).apply_symm_apply i)

theorem direct_swap (S : System) {s k : ℕ} (h : Direct S.swap s k) : Reverse S s k :=
  transport (Equiv.refl _) (rowEquiv S).symm (fun j i => swap_value S i j) h

theorem reverse_swap (S : System) {s k : ℕ} (h : Reverse S.swap s k) : Direct S s k :=
  transport (rowEquiv S).symm (Equiv.refl _) (swap_value S) h

private lemma bit_mul_turn (b : Bool) (x : ℝ) : bit b * x = turn b x := by
  cases b <;> simp [bit, turn]

/-- Realize the reduced matrix as a system with the full signed table.
The column bijection recovers the original label and its orientation
from each member of the system. -/
theorem realize_table {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (A : Matrix I J ℝ) (hs : ∀ i j, IsSign (A i j)) (hr : Reduced A.row) (hc : Reduced A.col) :
    ∃ S : System, S.a = Fintype.card I ∧ S.b = Fintype.card J ∧ S.rank ≤ A.rank ∧
      ∃ (u : S.I ≃ (Bool × I)) (v : S.B ≃ (Bool × J)),
        ∀ i j, signedTable A (u i) (v j) = value S i j := by
  let test : Bool × J → (Bool × I → ℝ) :=
    fun p => double I (fun i => turn p.1 (A i p.2))
  let F := univ.image test
  have entry_eq (i : Bool × I) (j : Bool × J) : signedTable A i j = test j i := by
    rw [signedTable, bit_mul_turn, bit_mul_turn]
    rfl
  have inj : Function.Injective test :=
    fun p q h => hc.unique p q (fun i => congrFun h (false, i))
  let colEquiv : (Bool × J) ≃ F := imageEquiv test inj
  have signed : Signs F := by
    intro f hf i
    obtain ⟨j, _, rfl⟩ := mem_image.mp hf
    rw [← entry_eq]
    exact (bit_sign _).times ((bit_sign _).times (hs _ _))
  have sep : Separates F := by
    intro p q h
    exact hr.unique p q (fun j => h _ (mem_image_of_mem test (mem_univ (false, j))))
  have closed : Closed F := by
    intro f hf
    obtain ⟨⟨b, j⟩, _, rfl⟩ := mem_image.mp hf
    refine mem_image.mpr ⟨(!b, j), mem_univ _, ?_⟩
    funext i
    rw [Pi.neg_apply, ← entry_eq, ← entry_eq]
    cases b <;> simp [signedTable, bit]
  have reflect : Reflects F := by
    rintro ⟨c, i⟩
    refine ⟨(!c, i), ?_⟩
    intro f hf
    obtain ⟨j, _, rfl⟩ := mem_image.mp hf
    change turn (!c) (turn j.1 (A i j.2)) = -turn c (turn j.1 (A i j.2))
    cases c <;> simp [turn]
  let S : System := {
    I := Bool × I
    B := F
    has := univ_nonempty.image _
    signs := signed
    closed := closed
    sep := sep
    refl := reflect
  }
  refine ⟨S, ?_, ?_, ?_, Equiv.refl _, colEquiv.symm, ?_⟩
  · change Fintype.card (Bool × I) / 2 = _
    rw [Fintype.card_prod, Fintype.card_bool]
    omega
  · change #F / 2 = _
    rw [← Fintype.card_coe, ← Fintype.card_congr colEquiv, Fintype.card_prod, Fintype.card_bool]
    omega
  · let V := Submodule.span ℝ (Set.range A.col)
    have le : space F ≤ V.map (double I) := by
      apply Submodule.span_le.mpr
      intro f hf
      obtain ⟨⟨b, j⟩, _, rfl⟩ := mem_image.mp hf
      refine ⟨fun i => turn b (A i j), ?_, rfl⟩
      have mem : A.col j ∈ V := Submodule.subset_span (Set.mem_range_self j)
      cases b
      · exact mem
      · exact V.neg_mem mem
    exact (Submodule.finrank_mono le).trans
      ((Submodule.finrank_map_le _ _).trans A.finrank_span_range_col.le)
  · intro i j
    exact (entry_eq i (colEquiv.symm j)).trans
      (congrArg (fun f : F => f.val i) (colEquiv.apply_symm_apply j))

end SignProjection.Model
end
