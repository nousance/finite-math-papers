module

public import FiniteMath.FiniteLaw.JSSMassGraph
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Sparse subspace mass over a prime field

The law is on an arbitrary finite alphabet with injective residue map.
A subspace of codimension at least d enforces d homogeneous pivot equations.
It suffices to use the kth collision moment and the mass of the zero letter,
even when d is strictly less than k.
-/

namespace JSS
open Finset
open scoped Classical
noncomputable section

variable {J : Type} [Fintype J] [DecidableEq J] {q d : ℕ} [Fact q.Prime]

private theorem sparse_split_forms
    (S : Submodule (ZMod q) (J → ZMod q)) (p : J → Prop) [DecidablePred p]
    (T : {j // p j} → (J → ZMod q) →ₗ[ZMod q] ZMod q)
    (hT : ∀ i j : {j // p j}, T i (Pi.single j.val 1) = if j = i then 1 else 0)
    (hS : ∀ x ∈ S, ∀ i, T i x = 0) :
    ∃ L : ({j // ¬p j} → ZMod q) →ₗ[ZMod q] ({j // p j} → ZMod q),
      ∀ x ∈ S, ∀ i : {j // p j}, x i = L (fun j => x j) i := by
  let L : ({j // ¬p j} → ZMod q) →ₗ[ZMod q] ({j // p j} → ZMod q) :=
    { toFun := fun y i => -(∑ j : {j // ¬p j}, y j * T i (Pi.single j.val 1))
      map_add' := by
        intro y z
        funext i
        simp [add_mul, sum_add_distrib, add_comm]
      map_smul' := by
        intro r y
        funext i
        simp [mul_sum, mul_assoc] }
  refine ⟨L, ?_⟩
  intro x hx i
  have hsum : (∑ j, x j * T i (Pi.single j 1)) = 0 := by
    calc
      _ = ∑ j, T i (Pi.single j (x j)) := by
        apply sum_congr rfl
        intro j _
        have h : Pi.single j (x j) = (x j) • (Pi.single j 1 : J → ZMod q) := by
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
        rw [h, map_smul, smul_eq_mul]
      _ = 0 := by rw [← map_sum, univ_sum_single, hS x hx]
  rw [← Fintype.sum_subtype_add_sum_subtype p] at hsum
  have hp : (∑ j : {j // p j}, x j * T i (Pi.single j.val 1)) = x i := by
    simp [hT]
  rw [hp] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- Pick d coordinate images from a basis of the quotient. This also
handles larger codimension by ignoring the unused quotient coordinates. -/
theorem sparse_pivots (S : Submodule (ZMod q) (J → ZMod q))
    (hd : d ≤ Module.finrank (ZMod q) ((J → ZMod q) ⧸ S)) :
    ∃ p : J → Prop, Fintype.card {j // p j} = d ∧
      ∃ L : ({j // ¬p j} → ZMod q) →ₗ[ZMod q] ({j // p j} → ZMod q),
      ∀ x ∈ S, ∀ i : {j // p j}, x i = L (fun j => x j) i := by
  let v : J → (J → ZMod q) ⧸ S := fun j => S.mkQ (Pi.single j 1)
  have hspan : ⊤ ≤ Submodule.span (ZMod q) (Set.range v) := by
    intro z _
    obtain ⟨x, rfl⟩ := S.mkQ_surjective z
    rw [← univ_sum_single x, map_sum]
    apply Submodule.sum_mem
    intro j _
    have h : Pi.single j (x j) = (x j) • (Pi.single j 1 : J → ZMod q) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨I, u, hu, hsp, hli⟩ := exists_linearIndependent' (ZMod q) v
  let _ : Fintype I := Fintype.ofInjective u hu
  let basis := Module.Basis.mk hli (hspan.trans hsp.ge)
  have hI : Fintype.card (Fin d) ≤ Fintype.card I := by
    rw [Fintype.card_fin, ← Module.finrank_eq_card_basis basis]
    exact hd
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hI
  let p : J → Prop := fun j => j ∈ Set.range (u ∘ e)
  let r : Fin d ≃ {j // p j} := Equiv.ofInjective (u ∘ e) (hu.comp e.injective)
  have hc : Fintype.card {j // p j} = d := by
    rw [← Fintype.card_congr r, Fintype.card_fin]
  let T : {j // p j} → (J → ZMod q) →ₗ[ZMod q] ZMod q :=
    fun i => (basis.coord (e (r.symm i))).comp S.mkQ
  refine ⟨p, ?_, sparse_split_forms S p T ?_ ?_⟩
  · simpa only [← Nat.card_eq_fintype_card] using hc
  · intro i j
    have hj : S.mkQ (Pi.single j.val 1) = basis (e (r.symm j)) := by
      have h : u (e (r.symm j)) = j.val := congrArg Subtype.val (r.apply_symm_apply j)
      change v j.val = basis (e (r.symm j))
      rw [show basis (e (r.symm j)) = v (u (e (r.symm j))) from
        Module.Basis.mk_apply _ _ _, h]
    change basis.coord (e (r.symm i)) (S.mkQ (Pi.single j.val 1)) = _
    rw [hj, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
    simp
  · intro x hx i
    have hzero : S.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hx
    change basis.coord (e (r.symm i)) (S.mkQ x) = _
    rw [hzero, map_zero]

variable {ι : Type} [Fintype ι] {w : ι → ℝ} {a : ι → ZMod q} {k : ℕ} {β : ℝ}

/-- Mass bound for any subspace of codimension at least d. -/
theorem sparse_subspace_le
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (ha : Function.Injective a) (hk : 0 < k) (hβ : 0 ≤ β)
    (hm : (∑ i, w i ^ (k+1)) ≤ β ^ k)
    (hz : (∑ i, if a i = 0 then w i else 0) ≤ β)
    (S : Submodule (ZMod q) (J → ZMod q))
    (hd : Module.finrank (ZMod q) S + d ≤ Fintype.card J) (hdk : d ≤ k) :
    (∑ x : J → ι, if (fun i => a (x i)) ∈ S then ∏ j, w (x j) else 0) ≤ β ^ d := by
  have hr := S.finrank_quotient_add_finrank
  rw [Module.finrank_pi] at hr
  have hq : d ≤ Module.finrank (ZMod q) ((J → ZMod q) ⧸ S) := by omega
  obtain ⟨p, hc, L, hL⟩ := sparse_pivots S hq
  rw [← hc]
  exact sparse_pivot_mass_le hpos hsum ha hk hβ hm hz p L (hc.le.trans hdk)
    (fun x => (fun i => a (x i)) ∈ S) (fun x hx => hL _ hx)

/-- The equivalent fixed-codimension statement, phrased using the quotient. -/
theorem sparse_subspace_mass_le
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (ha : Function.Injective a) (hk : 0 < k) (hβ : 0 ≤ β)
    (hm : (∑ i, w i ^ (k+1)) ≤ β ^ k)
    (hz : (∑ i, if a i = 0 then w i else 0) ≤ β)
    (S : Submodule (ZMod q) (J → ZMod q))
    (hd : Module.finrank (ZMod q) ((J → ZMod q) ⧸ S) = d) (hdk : d ≤ k) :
    (∑ x : J → ι, if a ∘ x ∈ S then ∏ j, w (x j) else 0) ≤ β ^ d := by
  apply sparse_subspace_le hpos hsum ha hk hβ hm hz S _ hdk
  rw [add_comm, ← hd, Submodule.finrank_quotient_add_finrank, Module.finrank_pi]

/-- Surjective linear tests, stated without submodule membership. -/
theorem sparse_surjective_mass_le {P : Type} [Fintype P] [DecidableEq P]
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (ha : Function.Injective a) (hk : 0 < k) (hβ : 0 ≤ β)
    (hm : (∑ i, w i ^ (k+1)) ≤ β ^ k)
    (hz : (∑ i, if a i = 0 then w i else 0) ≤ β)
    (L : (J → ZMod q) →ₗ[ZMod q] (P → ZMod q)) (hL : Function.Surjective L)
    (hdk : Fintype.card P ≤ k) :
    (∑ x : J → ι, if L (a ∘ x) = 0 then ∏ j, w (x j) else 0) ≤ β ^ Fintype.card P := by
  have hd : Module.finrank (ZMod q) ((J → ZMod q) ⧸ L.ker) = Fintype.card P := by
    rw [(L.quotKerEquivOfSurjective hL).finrank_eq, Module.finrank_pi]
  simpa only [LinearMap.mem_ker] using
    sparse_subspace_mass_le hpos hsum ha hk hβ hm hz L.ker hd hdk

/-- Fixed d linearly independent homogeneous conditions on the mask. -/
theorem sparse_independent_mass_le
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (ha : Function.Injective a) (hk : 0 < k) (hβ : 0 ≤ β)
    (hm : (∑ i, w i ^ (k+1)) ≤ β ^ k)
    (hz : (∑ i, if a i = 0 then w i else 0) ≤ β)
    (u : Fin d → J → ZMod q) (hu : LinearIndependent (ZMod q) u) (hdk : d ≤ k) :
    (∑ x : J → ι, if ∀ i, (∑ j, u i j * a (x j)) = 0 then ∏ j, w (x j) else 0) ≤
      β ^ d := by
  let M : Matrix (Fin d) J (ZMod q) := Matrix.of u
  have hrow : LinearIndependent (ZMod q) M.row := hu
  have hd : Module.finrank (ZMod q) ((J → ZMod q) ⧸ M.mulVecLin.ker) = d := by
    rw [M.mulVecLin.quotKerEquivRange.finrank_eq, Matrix.finrank_range_mulVecLin]
    exact hrow.rank_matrix.trans (Fintype.card_fin d)
  have h := sparse_subspace_mass_le hpos hsum ha hk hβ hm hz _ hd hdk
  have he (x : J → ι) : a ∘ x ∈ M.mulVecLin.ker ↔
      ∀ i, (∑ j, u i j * a (x j)) = 0 := by
    rw [LinearMap.mem_ker, funext_iff]
    rfl
  simpa only [he] using h

end
end JSS
