module

public import FiniteMath.FiniteLaw.JSSProjectedBase
public import FiniteMath.FiniteLaw.JSSRowBasic
public import FiniteMath.FiniteLaw.JSSUniform

@[expose] public section

/-!
# Exceptional rows in the graph count

Only the selected rows have to annihilate the original graph.
After proving independence their prescribed target on a second,
uniform graph costs the reciprocal group size for each selected row.
-/

noncomputable section
namespace JSS

open Finset Matrix
open scoped Classical BigOperators

variable {q J r a b m n ℓ W : ℕ} [Fact q.Prime]

/-- It is enough that the selected rows hit the given full graph. -/
theorem projected_rows_independent_of_selected (hJ : 0 < J) (e : Fin ℓ ↪ Fin m)
    (E : LiftOrder n r a b) (V : Smooth.Blocks (G q J r) a b)
    (Y : Matrix (Fin m) (Fin n) ℤ_[q])
    (hL : NoShortRight W (Y.map PadicInt.toZMod)ᵀ) (hℓ : ℓ ≤ W)
    (hhit : ∀ i, rowHits E V (Y (e i))) :
    LinearIndependent (ZMod q) (fun i : Fin ℓ => fun j : Fin a ⊕ Fin b ⊕ Fin b =>
      PadicInt.toZMod (Y (e i) (E.symm (.inr j)))) := by
  let P := fun (j : Fin n) (k : Fin r) => modQ hJ (liftAssemble E V j k)
  let A := fun i j => PadicInt.toZMod (Y (e i) j)
  have hpiv (k : Fin r) : P (E.symm (.inl k)) = Pi.single k 1 := by
    funext l
    by_cases h : l = k <;> simp [P, h]
  have hreduced (i : Fin ℓ) : ∑ j, A i j • P j = 0 := by
    funext k
    have h := hhit i
    unfold rowHits at h
    have hk := congrArg (fun v : G q J r => modQ hJ (v k)) h
    simp only [Fintype.sum_apply, map_sum, nsmul_val_G, map_mul, modQ_toZModPow,
      Pi.zero_apply, map_zero] at hk
    simpa only [P, A, Fintype.sum_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] using hk
  exact project_independent E P A hpiv hreduced
    (selected_rows_independent e (Y.map PadicInt.toZMod) hL (by simpa using hℓ))

theorem projected_rows_independent (hJ : 0 < J) (e : Fin ℓ ↪ Fin m)
    (E : LiftOrder n r a b) (V : Smooth.Blocks (G q J r) a b)
    (Y : Matrix (Fin m) (Fin n) ℤ_[q])
    (hL : NoShortRight W (Y.map PadicInt.toZMod)ᵀ) (hℓ : ℓ ≤ W)
    (hhit : ∀ i, rowHits E V (Y i)) :
    LinearIndependent (ZMod q) (fun i : Fin ℓ => fun j : Fin a ⊕ Fin b ⊕ Fin b =>
      PadicInt.toZMod (Y (e i) (E.symm (.inr j)))) :=
  projected_rows_independent_of_selected hJ e E V Y hL hℓ (fun i => hhit (e i))

/-- The candidate graph is uniform over all free coordinates. Identity
pivots only specify a target, and impose no condition on the free law. -/
theorem projected_rows_probability (hJ : 0 < J) (E : LiftOrder n r a b)
    (A : Fin ℓ → Fin n → ℤ_[q])
    (ht : LinearIndependent (ZMod q) (fun i : Fin ℓ => fun j : Fin a ⊕ Fin b ⊕ Fin b =>
      PadicInt.toZMod (A i (E.symm (.inr j))))) :
    pr (fun V : Smooth.Blocks (G q J r) a b => ∀ i, rowHits E V (A i)) =
      1 / (Fintype.card (G q J r) : ℝ) ^ ℓ := by
  let C := fun (i : Fin ℓ) (j : Fin a ⊕ Fin b ⊕ Fin b) =>
    PadicInt.toZModPow J (A i (E.symm (.inr j)))
  let z := fun i : Fin ℓ =>
    -∑ k : Fin r, (PadicInt.toZModPow J (A i (E.symm (.inl k)))).val •
      (Pi.single k 1 : G q J r)
  have hc : LinearIndependent (ZMod q) (fun i j => modQ hJ (C i j)) := by
    simpa only [C, modQ_toZModPow] using ht
  have h := residue_tuple_target hJ C hc z
  rw [Fintype.card_fin] at h
  refine Eq.trans ?_ h
  unfold pr
  apply Fintype.expect_equiv (blockVectorEquiv q J r a b)
  intro V
  apply congrArg flag
  apply propext
  constructor
  · intro hrow
    exact funext fun i => (rowHits_iff E V (A i)).mp (hrow i)
  · intro he i
    exact (rowHits_iff E V (A i)).mpr (congrFun he i)

end JSS
