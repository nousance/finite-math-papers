module

public import Review.ExpansionProof.ReducedBasic

@[expose] public section

/-!
# Support sizes after exchanging a pivot and an input

For two aligned rows, pivoting on a shared input cancels precisely the
other shared coefficients. The exchanged row keeps its old size. The
second row uses the symmetric difference and the new input.
-/

noncomputable section
namespace FiniteMath.Boundary.Core.Chart

open Finset
open scoped Classical

variable {m k : ℕ} {V : Space m} (P : Chart V k)
  {p q : Fin m} {j : Fin k}

private theorem overlap_cancel {a b c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    {e : Bool} (he : d = sign e * c) (halign : a ≠ 0 → b ≠ 0 → b = sign e * a) :
    b - a / c * d ≠ 0 ↔ (a ≠ 0 ∨ b ≠ 0) ∧ ¬ (a ≠ 0 ∧ b ≠ 0) := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb, ha, hd, hc]
  rw [he, mul_left_comm (a / c) (sign e), div_mul_cancel₀ _ hc, ← halign ha hb]
  simp [ha, hb]

/-- The new coefficient at the exchanged input cannot vanish. -/
private theorem exchanged_nonzero (Q : Chart V k)
    (hi : ∀ l, l ≠ j → Q.idx l = P.idx l)
    (hjq : coeff (P.form q) j ≠ 0) : coeff (Q.form q) j ≠ 0 := by
  let v := P.read.symm (Pi.single j 1)
  have hv : Q.read v = Q.read v j • Pi.single j (1 : ℝ) := by
    ext l
    by_cases hlj : l = j
    · simp [hlj]
    rw [Q.read_apply, hi l hlj, ← P.read_apply,
      show P.read v = _ from P.read.apply_symm_apply _]
    simp [hlj]
  have he : Q.form q (Q.read v) = coeff (P.form q) j := by
    rw [Q.form_apply, LinearEquiv.symm_apply_apply]
    rfl
  intro hz
  apply hjq
  rw [← he, hv, map_smul]
  exact smul_eq_zero_of_right _ hz

theorem support_exchange (hr : Reduced V) (hs : signSpan V = V)
    (hc : 2 * (accepted V).card = 2 ^ k) (hk : 5 ≤ k)
    (hp : p ∈ P.pivots) (hq : q ∈ P.pivots) (hpq : p ≠ q)
    (hjp : j ∈ support (P.form p)) (hjq : j ∈ support (P.form q)) :
    ∃ (Q : Chart V k) (i : Fin m), i ∈ Q.pivots ∧ q ∈ Q.pivots ∧ i ≠ q ∧
      (support (Q.form i)).card = (support (P.form p)).card ∧
      (support (Q.form q)).card + 2 * (support (P.form p) ∩ support (P.form q)).card =
        (support (P.form p)).card + (support (P.form q)).card + 1 := by
  have hn := mem_support.mp hjp
  have hn' := mem_support.mp hjq
  obtain ⟨Q, hj, hi, hc', hQ⟩ := P.exchange hp hn
  refine ⟨Q, P.idx j, ?_, ?_, P.mem_pivots.mp hq j, ?_, ?_⟩
  · apply Q.mem_pivots.mpr
    intro l
    by_cases hlj : l = j
    · rw [hlj, hj]
      exact (P.mem_pivots.mp hp j).symm
    rw [hi l hlj]
    exact P.idx.injective.ne hlj
  · apply Q.mem_pivots.mpr
    intro l
    by_cases hlj : l = j
    · rwa [hlj, hj]
    rw [hi l hlj]
    exact P.mem_pivots.mp hq l
  · suffices support (Q.form (P.idx j)) = support (P.form p) by rw [this]
    ext l
    by_cases hlj : l = j
    · simp [hlj, hc', hn]
    rw [mem_support, mem_support, hQ _ l hlj]
    simp [P.coeff_idx, Ne.symm hlj, hn]
  obtain ⟨e, he⟩ := P.aligned hp q (fun R => R.ternary_of_reduced hc.ge hs hr hk)
  let A := support (P.form p)
  let B := support (P.form q)
  have hsupp : (support (Q.form q)).erase j = (A ∪ B) \ (A ∩ B) := by
    ext l
    by_cases hlj : l = j
    · subst l
      simp [A, B, hjp, hjq]
    rw [mem_erase, and_iff_right hlj, mem_support, hQ q l hlj]
    simp only [A, B, mem_sdiff, mem_union, mem_inter, mem_support]
    exact overlap_cancel hn hn' (he j hn hn') (he l)
  have hcard := card_erase_add_one (mem_support.mpr (P.exchanged_nonzero Q hi hn'))
  rw [hsupp, card_sdiff_of_subset (inter_subset_left.trans (subset_union_left ..))] at hcard
  have hsum := card_union_add_card_inter A B
  have hle : (A ∩ B).card ≤ (A ∪ B).card :=
    card_le_card (inter_subset_left.trans (subset_union_left ..))
  change (support (Q.form q)).card + 2 * (A ∩ B).card = A.card + B.card + 1
  omega

end FiniteMath.Boundary.Core.Chart
end
