module

public import Review.SymmNameCoreProof.Cosine
public import Review.SymmNameCoreProof.Packing
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # The atom bound for vectors containing many disjoint bases -/

noncomputable section
namespace FiniteMath.SymmName
open Finset FiniteMath.SymmCount Module

/-- A common denominator for finitely many rationals. -/
theorem common_den {α : Type*} [Fintype α] (f : α → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ g : α → ℤ, ∀ a, (g a : ℚ) = N * f a := by
  classical
  refine ⟨∏ a, (f a).den, prod_pos fun a _ => (f a).den_pos,
    fun a => (∏ b ∈ univ.erase a, ((f b).den : ℤ)) * (f a).num, fun a => ?_⟩
  rw [← mul_prod_erase univ (fun a => (f a).den) (mem_univ a)]
  push_cast
  have := Rat.mul_den_eq_num (f a)
  linear_combination (-(∏ b ∈ univ.erase a, ((f b).den : ℚ))) * this

theorem atom_rat (h e : ℕ) (hh : 0 < h) (M : Fin (2*h) → Matrix (Fin e) (Fin e) ℚ)
    (hM : ∀ a, IsUnit (M a)) (c : Fin e → ℚ) :
    (univ.filter fun x : Fin (2*h) × Fin e → Bool =>
      ∑ p, (if x p then M p.1 p.2 else 0) = c).card ≤ ((2*h).choose h)^e := by
  classical
  obtain ⟨N, hN, g, hg⟩ := common_den fun p : Fin (2*h) × Fin e × Fin e => M p.1 p.2.1 p.2.2
  let A : Fin (2*h) → Matrix (Fin e) (Fin e) ℤ := fun a => Matrix.of fun i j => g (a, i, j)
  have hA : ∀ a, (A a).map (Int.cast : ℤ → ℚ) = (N:ℚ) • M a := by
    intro a; ext i j; simpa [A] using hg (a, i, j)
  have hdet : ∀ a, (A a).det ≠ 0 := by
    intro a h0
    have h1 : ((A a).map (Int.cast : ℤ → ℚ)).det = 0 := by
      have := Int.cast_det (R := ℚ) (A a)
      rw [← this, h0]; simp
    rw [hA, Matrix.det_smul] at h1
    have h2 := (Matrix.isUnit_iff_isUnit_det _).1 (hM a)
    have h3 : (N:ℚ)^Fintype.card (Fin e) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hN.ne')
    exact (mul_ne_zero h3 h2.ne_zero) h1
  obtain ⟨P, hP, hPp⟩ := Nat.exists_infinite_primes (2*h + 1 + ∑ a, (A a).det.natAbs)
  have : Fact P.Prime := ⟨hPp⟩
  let M' : Fin (2*h) → Matrix (Fin e) (Fin e) (ZMod P) := fun a => (A a).map (Int.cast : ℤ → ZMod P)
  have hM' : ∀ a, IsUnit (M' a) := by
    intro a
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have := Int.cast_det (R := ZMod P) (A a)
    rw [show (M' a).det = ((A a).det : ZMod P) from this.symm, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hd
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 (hdet a)) (Int.natCast_dvd.1 hd)
    have h2 : (A a).det.natAbs ≤ ∑ a, (A a).det.natAbs :=
      single_le_sum (f := fun a => (A a).det.natAbs) (fun _ _ => Nat.zero_le _) (mem_univ a)
    omega
  rcases (univ.filter fun x : Fin (2*h) × Fin e → Bool =>
      ∑ p, (if x p then M p.1 p.2 else 0) = c).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · rw [h0]; simp
  refine le_trans (card_le_card fun x hx => ?_) (atom_mod h e hh (by omega) M' hM'
    (∑ p, (if x₀ p then M' p.1 p.2 else 0)))
  simp only [mem_filter, mem_univ, true_and] at hx hx₀ ⊢
  have key : ∀ y : Fin (2*h) × Fin e → Bool, ∀ j, ((∑ p, (if y p then A p.1 p.2 j else 0) : ℤ) : ℚ) =
      N * (∑ p, (if y p then M p.1 p.2 else 0)) j := by
    intro y j
    push_cast
    rw [Finset.sum_apply, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    split_ifs
    · exact hg (p.1, p.2, j)
    · simp
  have hint : ∀ j, ∑ p, (if x p then A p.1 p.2 j else 0) = ∑ p, (if x₀ p then A p.1 p.2 j else 0) := by
    intro j
    have : ((∑ p, (if x p then A p.1 p.2 j else 0) : ℤ) : ℚ) =
      ((∑ p, (if x₀ p then A p.1 p.2 j else 0) : ℤ) : ℚ) := by rw [key, key, hx, hx₀]
    exact_mod_cast this
  funext j
  have h3 := congrArg (Int.cast : ℤ → ZMod P) (hint j)
  push_cast at h3
  rw [Finset.sum_apply, Finset.sum_apply]
  convert h3 using 2 <;> split_ifs <;> simp [M', *]

variable {ι V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℚ V]

/-- The rank of a set of vectors of the list `v`. -/
def vrank (v : ι → V) (S : Finset ι) : ℕ := finrank ℚ (Submodule.span ℚ (v '' S))

theorem fin_span (v : ι → V) (S : Finset ι) :
    FiniteDimensional ℚ (Submodule.span ℚ (v '' (S : Set ι))) :=
  FiniteDimensional.span_of_finite ℚ (S.finite_toSet.image v)

theorem vrank_fn (v : ι → V) : RankFn (vrank v) := by
  refine ⟨by unfold vrank; rw [coe_empty, Set.image_empty, Submodule.span_empty, finrank_bot], fun X Y h => ?_, fun X Y => ?_, fun e => ?_⟩
  · have := fin_span v Y
    exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (by exact_mod_cast h)))
  · have := fin_span v X
    have := fin_span v Y
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℚ (v '' (X : Set ι)))
      (Submodule.span ℚ (v '' (Y : Set ι)))
    rw [← Submodule.span_union, ← Set.image_union] at h1
    have h2 : vrank v (X ∩ Y) ≤ finrank ℚ (Submodule.span ℚ (v '' (X : Set ι)) ⊓
      Submodule.span ℚ (v '' (Y : Set ι)) : Submodule ℚ V) :=
      Submodule.finrank_mono (le_inf (Submodule.span_mono (Set.image_mono (by simp)))
        (Submodule.span_mono (Set.image_mono (by simp))))
    unfold vrank at *
    rw [coe_union, ← h1]
    exact Nat.add_le_add_left h2 _
  · unfold vrank
    rw [coe_singleton, Set.image_singleton]
    have := finrank_span_le_card (R := ℚ) ({v e} : Set V)
    simpa using this

open scoped Classical in
/-- The atom bound: if deleting any set `J` of vectors lowers the rank `e` by at most `|J|/(2h)`,
every value of the sum of independent bits times vectors is taken at most `2^n μ^e` times,
`μ = 2^(-2h) binom(2h,h)`. -/
theorem atom (v : ι → V) (h : ℕ) (hh : 0 < h)
    (hv : ∀ J : Finset ι, 2*h * vrank v univ ≤ 2*h * vrank v Jᶜ + J.card) (c : V) :
    (univ.filter fun x : ι → Bool => ∑ i, (if x i then v i else 0) = c).card * 2^(2*h*vrank v univ) ≤
      2^(Fintype.card ι) * ((2*h).choose h)^(vrank v univ) := by
  classical
  set e := vrank v univ with he
  obtain ⟨B, hd, hB⟩ := disjoint_bases (vrank v) (vrank_fn v) (2*h) hv
  set E := Submodule.span ℚ (v '' ((univ : Finset ι) : Set ι)) with hE
  have : FiniteDimensional ℚ E := fin_span v univ
  have hmem : ∀ i, v i ∈ E := fun i => Submodule.subset_span ⟨i, by simp, rfl⟩
  let φ : E ≃ₗ[ℚ] (Fin e → ℚ) := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_fin_fun, he]; rfl)
  let w : ι → Fin e → ℚ := fun i => φ ⟨v i, hmem i⟩
  have hcard : ∀ a, Fintype.card (Fin e) = (B a).card := fun a => by simp [(hB a).2, ← he]
  let b : ∀ a, Fin e ≃ B a := fun a => Fintype.equivOfCardEq (by simp [(hB a).2, ← he])
  let M : Fin (2*h) → Matrix (Fin e) (Fin e) ℚ := fun a => Matrix.of fun j => w (b a j)
  have hM : ∀ a, IsUnit (M a) := by
    intro a
    have h1 : LinearIndependent ℚ fun i : B a => v i := by
      rw [linearIndependent_iff_card_eq_finrank_span]
      have h2 : Set.range (fun i : B a => v i) = v '' (B a : Set ι) := by ext; simp
      rw [Set.finrank, h2, Fintype.card_coe, (hB a).2, ← (hB a).1]; rfl
    have h2 : LinearIndependent ℚ fun j : Fin e => v (b a j) := h1.comp _ (b a).injective
    have h3 : LinearIndependent ℚ fun j : Fin e => (⟨v (b a j), hmem _⟩ : E) :=
      LinearIndependent.of_comp E.subtype h2
    have h4 : LinearIndependent ℚ fun j : Fin e => w (b a j) := h3.map' φ.toLinearMap φ.ker
    exact Matrix.linearIndependent_row_iff_isUnit.1 h4
  -- the positions of the disjoint bases
  let em : Fin (2*h) × Fin e → ι := fun p => b p.1 p.2
  have hem : Function.Injective em := by
    rintro ⟨a, j⟩ ⟨a', j'⟩ hh'
    simp only [em] at hh'
    by_cases haa : a = a'
    · subst haa; rw [(b a).injective (Subtype.ext hh')]
    · exact absurd (hh' ▸ (b a j).2) (disjoint_right.1 (hd a a' haa) (b a' j').2)
  let R := {i : ι // i ∉ Set.range em}
  let eq : (Fin (2*h) × Fin e) ⊕ R ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective em hem) (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range em))
  have eq1 : ∀ p, eq (Sum.inl p) = em p := fun p => rfl
  set S := univ.filter fun x : ι → Bool => ∑ i, (if x i then v i else 0) = c with hS
  have hfib : S.card ≤ ∑ y : R → Bool, ((2*h).choose h)^e := by
    rw [card_eq_sum_card_fiberwise (f := fun x (r : R) => x (eq (Sum.inr r))) (t := univ) (by simp)]
    refine sum_le_sum fun y _ => ?_
    rcases (S.filter fun x => (fun (r : R) => x (eq (Sum.inr r))) = y).eq_empty_or_nonempty with h0 | hne
    · rw [h0]; simp
    have hcE : c ∈ E := by
      obtain ⟨x, hx⟩ := hne
      have := (mem_filter.1 (mem_filter.1 hx).1).2
      rw [← this]
      exact Submodule.sum_mem _ fun i _ => by split_ifs; exacts [hmem i, zero_mem _]
    refine le_trans ?_ (atom_rat h e hh M hM (φ ⟨c, hcE⟩ - ∑ r : R, (if y r then w (eq (Sum.inr r)) else 0)))
    refine card_le_card_of_injOn (fun x p => x (eq (Sum.inl p))) ?_ ?_
    · intro x hx
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, hS] at hx ⊢
      obtain ⟨hx1, hx2⟩ := hx
      have h5 : ∑ i, (if x i then w i else 0) = φ ⟨c, hcE⟩ := by
        have : (⟨c, hcE⟩ : E) = ∑ i, (if x i then (⟨v i, hmem i⟩ : E) else 0) := by
          apply Subtype.ext
          rw [Submodule.coe_sum]; refine hx1.symm.trans ?_
          refine sum_congr rfl fun i _ => ?_
          split_ifs <;> rfl
        rw [this, map_sum]
        refine sum_congr rfl fun i _ => ?_
        split_ifs <;> simp [w]
      rw [← h5, ← eq.sum_comp, Fintype.sum_sum_type, ← hx2, add_sub_cancel_right]
      rfl
    · intro x hx x' hx' hxx
      simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx hx'
      funext i
      obtain ⟨s, rfl⟩ := eq.surjective i
      rcases s with p | r
      · exact congrFun hxx p
      · exact congrFun (hx.2.trans hx'.2.symm) r
  have hc2 : 2*h*e + Fintype.card R = Fintype.card ι := by
    rw [← Fintype.card_congr eq]; simp
  calc S.card * 2^(2*h*e) ≤ (2^Fintype.card R * ((2*h).choose h)^e) * 2^(2*h*e) := by
        refine Nat.mul_le_mul_right _ (hfib.trans (le_of_eq ?_))
        simp
    _ = 2^(Fintype.card ι) * ((2*h).choose h)^e := by rw [← hc2, pow_add]; ring

end FiniteMath.SymmName
