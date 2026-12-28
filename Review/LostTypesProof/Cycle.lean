module

public import Review.LostTypesProof.Dihedral
public import Review.LostTypesProof.Sizes

@[expose] public section

/-!
# A cycle without starting point and direction
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace LostTypes

namespace Dihedral
variable {k : ℕ} [NeZero k] {J : Type*}

theorem adjoin_eq : ((Algebra.adjoin ℝ
      {Q : MvPolynomial (ZMod k × J) ℝ | isInvariant Q ∧ Q.totalDegree ≤ k} :
        Subalgebra ℝ (MvPolynomial (ZMod k × J) ℝ)) : Set (MvPolynomial (ZMod k × J) ℝ)) =
    {P | isInvariant P} := by
  ext P
  refine ⟨fun h => ?_, generated P⟩
  induction h using Algebra.adjoin_induction with
  | mem P h => exact h.1
  | algebraMap r => exact ⟨fun c => by simp, by simp⟩
  | add P Q _ _ hP hQ => exact ⟨fun c => by rw [map_add, hP.1, hQ.1], by rw [map_add, hP.2, hQ.2]⟩
  | mul P Q _ _ hP hQ => exact ⟨fun c => by rw [map_mul, hP.1, hQ.1], by rw [map_mul, hP.2, hQ.2]⟩

end Dihedral

/-- Invariant polynomials of some degree tell any two types apart. -/
theorem invariant_separates {ι : Type*} [Fintype ι] (G : Subgroup (Equiv.Perm ι)) (p q : ι → ℝ)
    (h : ¬ ∃ σ ∈ G, ∀ i, p (σ i) = q i) : ∃ P : MvPolynomial ι ℝ,
      (∀ σ ∈ G, MvPolynomial.rename σ P = P) ∧ MvPolynomial.eval p P ≠ MvPolynomial.eval q P := by
  refine ⟨∏ σ : G, ∑ i, (MvPolynomial.X (σ.1 i) - MvPolynomial.C (q i))^2, fun τ hτ => ?_, ?_⟩
  · simp only [map_prod, map_sum, map_pow, map_sub, MvPolynomial.rename_X, MvPolynomial.rename_C]
    exact Equiv.prod_comp (Equiv.mulLeft (⟨τ, hτ⟩ : G))
      (fun σ : G => ∑ i, (MvPolynomial.X (σ.1 i) - MvPolynomial.C (q i) : MvPolynomial ι ℝ)^2)
  · have hq : MvPolynomial.eval q
        (∏ σ : G, ∑ i, (MvPolynomial.X (σ.1 i) - MvPolynomial.C (q i))^2) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (1 : G)) (by simp)
    rw [hq, map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun σ _ h0 => h ⟨σ.1, σ.2, fun i => ?_⟩
    simp only [map_sum, map_pow, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at h0
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp h0 i (Finset.mem_univ i)
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)

variable {m : ℕ}

/-- The rotations and reflections of a cycle of m slots. -/
def cycleRenamings (m : ℕ) : Subgroup (Equiv.Perm (ZMod m)) where
  carrier := {σ | ∃ a, (∀ i, σ i = a + i) ∨ ∀ i, σ i = a - i}
  mul_mem' := by
    rintro σ σ' ⟨a, h | h⟩ ⟨a', h' | h'⟩
    · exact ⟨a + a', .inl fun i => by rw [Equiv.Perm.mul_apply, h, h']; ring⟩
    · exact ⟨a + a', .inr fun i => by rw [Equiv.Perm.mul_apply, h, h']; ring⟩
    · exact ⟨a - a', .inr fun i => by rw [Equiv.Perm.mul_apply, h, h']; ring⟩
    · exact ⟨a - a', .inl fun i => by rw [Equiv.Perm.mul_apply, h, h']; ring⟩
  one_mem' := ⟨0, .inl fun i => by simp⟩
  inv_mem' := by
    rintro σ ⟨a, h | h⟩
    · refine ⟨-a, .inl fun i => σ.injective ?_⟩
      rw [h (-a + i)]
      simp
    · refine ⟨a, .inr fun i => σ.injective ?_⟩
      rw [h (a - i)]
      simp

theorem cycle_separate [NeZero m] : LostPrinciple.separates (shown (cycleRenamings m)) m := by
  intro x y ne
  obtain ⟨p, rfl⟩ := typeOf_surjective _ x
  obtain ⟨q, rfl⟩ := typeOf_surjective _ y
  obtain ⟨P, iP, nP⟩ := invariant_separates (cycleRenamings m) p.1 q.1
    fun ⟨σ, hσ, h⟩ => ne (Quotient.sound ⟨σ, hσ, h⟩)
  by_contra! H
  apply nP
  let u : ZMod m → ZMod m × Unit := fun i => (i, ())
  have inv : Dihedral.isInvariant (MvPolynomial.rename u P) := by
    constructor
    · intro c
      have := iP (Equiv.addLeft c) ⟨c, .inl fun i => rfl⟩
      conv_rhs => rw [← this]
      rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]
      congr 2
      funext i
      simp [u, Dihedral.turned, add_comm]
    · have := iP (Equiv.neg _) ⟨0, .inr fun i => by simp⟩
      conv_rhs => rw [← this]
      rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]
      rfl
  have ev (Q : MvPolynomial (ZMod m × Unit) ℝ) (hQ : Q ∈ Algebra.adjoin ℝ
      {Q : MvPolynomial (ZMod m × Unit) ℝ | Dihedral.isInvariant Q ∧ Q.totalDegree ≤ m}) :
      MvPolynomial.eval (fun x => p.1 x.1) Q = MvPolynomial.eval (fun x => q.1 x.1) Q := by
    induction hQ using Algebra.adjoin_induction with
    | mem Q hQ =>
      obtain ⟨f, hf, e⟩ := poly_shown (cycleRenamings m) (MvPolynomial.rename Prod.fst Q) (by
        rintro σ ⟨a, h | h⟩
        · conv_rhs => rw [← hQ.1.1 a]
          rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]
          congr 2
          funext i
          simp [h, Dihedral.turned, add_comm]
        · conv_rhs => rw [← hQ.1.1 a, ← hQ.1.2]
          rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename, MvPolynomial.rename_rename]
          congr 2
          funext i
          simp only [Function.comp_apply, h, Dihedral.turned, Dihedral.mirrored]
          ring)
      have := H f ((shown_report _).mono ((MvPolynomial.totalDegree_rename_le _ _).trans hQ.2) hf)
      rw [e, e, MvPolynomial.eval_rename, MvPolynomial.eval_rename] at this
      exact this
    | algebraMap r => simp
    | add P Q _ _ hP hQ => rw [map_add, map_add, hP, hQ]
    | mul P Q _ _ hP hQ => rw [map_mul, map_mul, hP, hQ]
  have := ev _ (Dihedral.generated _ inv)
  rwa [MvPolynomial.eval_rename, MvPolynomial.eval_rename] at this

theorem cycle_sizes (hm : 2 ≤ m) (h : ℕ) (hh : 0 < h) (n : ℕ) [NeZero m] :
    IsLeast {d | LostPrinciple.separates (shown (cycleRenamings m)) d} m ∧
    (LostPrinciple.tellsBounded (shown (cycleRenamings m)) h n ↔ m * (2*h-1) ≤ n) ∧
    (LostPrinciple.tellsAny (shown (cycleRenamings m)) h n ↔ 2*m*h ≤ n) := by
  refine polygon_sizes (cycleRenamings m) hm (Equiv.refl _) ⟨1, .inl fun i => ?_⟩
    ⟨0, .inr fun i => ?_⟩ cycle_separate h hh n
  · simp [add_comm]
  · simp

end LostTypes
