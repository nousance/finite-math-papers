module

public import FiniteMath.FiniteLaw.JSSPivotDefs

@[expose] public section

/-!
# Independence after projecting away identity pivots

A short left relation would contradict the hypothesis on the
transpose. For rows annihilating a graph, its identity pivots make
the projection onto the remaining coordinates injective on their span.
-/

noncomputable section
namespace JSS

open Finset Matrix
open scoped Classical BigOperators

variable {q W : ℕ} [Fact q.Prime]

/-- Any family of at most W distinct rows is independent modulo q. -/
theorem selected_rows_independent {κ I N : Type} [Fintype κ] [Fintype I]
    (e : κ ↪ I) (A : Matrix I N (ZMod q))
    (hL : NoShortRight W Aᵀ) (hW : Fintype.card κ ≤ W) :
    LinearIndependent (ZMod q) (fun k j => A (e k) j) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let x : I → ZMod q := ∑ k, c k • Pi.single (e k) 1
  have hx (k : κ) : x (e k) = c k := by
    simp [x, Pi.smul_apply, Pi.single_apply, e.injective.eq_iff]
  have hs : (univ.filter (fun i => x i ≠ 0)) ⊆ univ.image e := by
    intro i hi
    by_contra hn
    have ne (k : κ) : i ≠ e k :=
      fun h => hn (mem_image.mpr ⟨k, mem_univ k, h.symm⟩)
    exact (mem_filter.mp hi).2 (by simp [x, Pi.smul_apply, ne])
  have hzero : Aᵀ.mulVec x = 0 := by
    simp only [x, mulVec_sum, mulVec_smul, mulVec_single_one]
    exact hc
  have hx0 : x = 0 := by
    by_contra hn
    have hcard := (card_le_card hs).trans card_image_le
    rw [card_univ] at hcard
    exact (not_lt_of_ge (hcard.trans hW)) (hL x hn hzero)
  intro k
  rw [← hx, hx0, Pi.zero_apply]

/-- A graph with identity pivots identifies the missing coordinates
of every row in its annihilator. -/
theorem project_independent {κ N R F K : Type*} [Fintype κ] [Fintype N]
    [Fintype R] [DecidableEq R] [Fintype F] [Field K]
    (E : N ≃ R ⊕ F) (P : N → R → K) (A : κ → N → K)
    (hpiv : ∀ k, P (E.symm (.inl k)) = Pi.single k 1)
    (hhit : ∀ i, ∑ j, A i j • P j = 0)
    (hind : LinearIndependent K A) :
    LinearIndependent K (fun i j => A i (E.symm (.inr j))) := by
  rw [Fintype.linearIndependent_iff] at hind ⊢
  intro c hc
  let x := ∑ i, c i • A i
  have hfree (k : F) : x (E.symm (.inr k)) = 0 := by
    simpa only [x, Fintype.sum_apply, Pi.smul_apply, Pi.zero_apply] using congrFun hc k
  have hgraph : ∑ j, x j • P j = 0 := by
    simp only [x, Fintype.sum_apply, Pi.smul_apply, smul_eq_mul, sum_smul, mul_smul]
    rw [sum_comm]
    simp_rw [← smul_sum, hhit, smul_zero, sum_const_zero]
  rw [← E.symm.sum_comp (fun j => x j • P j), Fintype.sum_sum_type] at hgraph
  simp only [hpiv, hfree, zero_smul, sum_const_zero, add_zero] at hgraph
  apply hind
  change x = 0
  funext j
  obtain ⟨k, rfl⟩ := E.symm.surjective j
  cases k with
  | inr k => exact hfree k
  | inl k =>
    simpa [Pi.smul_apply, Pi.single_apply] using congrFun hgraph k

end JSS
