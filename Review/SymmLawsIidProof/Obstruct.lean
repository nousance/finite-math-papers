module

public import Review.SymmLawsGroupProof.Attach
public import Review.SymmQuadraticLimitsProof.Triple
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

/-! # Without a primitive relation the order of a hollow matrix is linear in the rank

An elementary proof of the obstruction in Theorem 3 of arXiv:1508.00145v5: integer vectors killed by the
letter patterns of a spanning set of rows are killed by the matrix, and each row gives a relation. -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset Matrix
open scoped Classical

theorem obstruct {k n t : ℕ} (l : Fin k → ℂ) (A : Matrix (Fin n) (Fin n) ℂ) (hA0 : ∀ i, A i i = 0)
    (hA : ∀ i j, i ≠ j → ∃ s, A i j = l s) (hr : A.rank ≤ t) (hn : k*t+1 < n) :
    ∃ z : Fin k → ℤ, ∑ s, z s = 1 ∧ ∑ s, (z s : ℂ) * l s = 0 := by
  have : ∀ e : Fin n × Fin n, ∃ s : Option (Fin k), e.1 ≠ e.2 → ∃ s', s = some s' ∧ A e.1 e.2 = l s' := by
    intro e
    by_cases h : e.1 = e.2
    · exact ⟨none, fun h' => absurd h h'⟩
    · obtain ⟨s, hs⟩ := hA _ _ h; exact ⟨some s, fun _ => ⟨s, rfl, hs⟩⟩
  choose g hg using this
  let c : Fin n → Fin k → (Fin n → ℤ) → ℤ := fun i s y => ∑ j, (if i ≠ j ∧ g (i, j) = some s then 1 else 0) * y j
  have c1 : ∀ i y, ∑ s, c i s y = ∑ j, y j - y i := by
    intro i y
    simp only [c]
    rw [sum_comm, eq_sub_iff_add_eq, ← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ y (mem_univ i)]
    have e1 : ∑ s, (if i ≠ i ∧ g (i, i) = some s then (1:ℤ) else 0) * y i = 0 := sum_eq_zero fun s _ => by simp
    rw [e1, add_zero]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (ne_of_mem_erase hj).symm
    obtain ⟨s', h1, -⟩ := hg (i, j) hij
    simp [h1, hij]
  have c2 : ∀ i y, ∑ s, (c i s y : ℂ) * l s = ∑ j, A i j * (y j : ℂ) := by
    intro i y
    simp only [c, Int.cast_sum, Int.cast_mul, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp [hA0]
    · obtain ⟨s', h1, h2⟩ := hg (i, j) hij
      simp only at h2
      rw [h2]
      rw [sum_eq_single s' (fun s _ hs => by simp [h1, Ne.symm hs]) (by simp)]
      simp [h1, hij, mul_comm]
  obtain ⟨r, hr'⟩ := SymmQuadratic.exists_rows A
  have n0 : 0 < n := by omega
  let i₀ : Fin n := ⟨0, n0⟩
  -- the integer system
  let F : Matrix ((Fin A.rank × Fin k) ⊕ Unit) (Fin n) ℤ := Matrix.of fun x j => match x with
    | .inl (q, s) => if r q ≠ j ∧ g (r q, j) = some s then 1 else 0
    | .inr _ => if j = i₀ then 1 else 0
  have notinj : ¬ Function.Injective F.mulVecLin := by
    intro h
    have := card_le_of_injective ℤ F.mulVecLin h
    simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit] at this
    have h2 : A.rank * k ≤ t*k := Nat.mul_le_mul_right _ hr
    rw [mul_comm k t] at hn; omega
  rw [← LinearMap.ker_eq_bot] at notinj
  obtain ⟨y, hy, y0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot notinj
  obtain ⟨w, hw, w1⟩ := Finset.extract_gcd (s := (univ : Finset (Fin n))) y ⟨i₀, mem_univ _⟩
  set d := (univ : Finset (Fin n)).gcd y with hd
  have d0 : d ≠ 0 := by
    intro h; apply y0; funext j; rw [hw j (mem_univ _), h, zero_mul]; rfl
  have hyw : y = d • w := by funext j; rw [hw j (mem_univ _)]; rfl
  have hFw : F.mulVec w = 0 := by
    have : F.mulVec y = 0 := hy
    rw [hyw, mulVec_smul] at this
    funext x
    have := congrFun this x
    simpa [d0] using this
  have w₀ : w i₀ = 0 := by
    have := congrFun hFw (.inr ())
    simpa [F, mulVec, dotProduct] using this
  have rows : ∀ q, ∑ j, A (r q) j * (w j : ℂ) = 0 := by
    intro q
    rw [← c2]
    refine sum_eq_zero fun s _ => ?_
    have : c (r q) s w = 0 := congrFun hFw (.inl (q, s))
    rw [this]; simp
  have all : ∀ i, ∑ j, A i j * (w j : ℂ) = 0 := by
    intro i
    have sp : Submodule.span ℂ (Set.range (A.submatrix r id).row) = Submodule.span ℂ (Set.range A.row) := by
      refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono ?_) ?_
      · rintro _ ⟨q, rfl⟩; exact ⟨r q, rfl⟩
      · rw [finrank_span_range_row, finrank_span_range_row, hr']
    have hi : A.row i ∈ Submodule.span ℂ (Set.range (A.submatrix r id).row) := by
      rw [sp]; exact Submodule.subset_span ⟨i, rfl⟩
    have : ∀ v ∈ Submodule.span ℂ (Set.range (A.submatrix r id).row), ∑ j, v j * (w j : ℂ) = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v h => obtain ⟨q, rfl⟩ := h; exact rows q
      | zero => simp
      | add x y _ _ hx hy => simp only [Pi.add_apply, add_mul, sum_add_distrib, hx, hy, add_zero]
      | smul a x _ hx => simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]; rw [← mul_sum, hx, mul_zero]
    exact this _ hi
  let H : Submodule ℤ ℤ :=
    { carrier := {N | ∃ z : Fin k → ℤ, ∑ s, z s = N ∧ ∑ s, (z s : ℂ) * l s = 0}
      add_mem' := by
        rintro a b ⟨z, h1, h2⟩ ⟨z', h1', h2'⟩
        exact ⟨z + z', by simp [sum_add_distrib, h1, h1'], by simp [add_mul, sum_add_distrib, h2, h2']⟩
      zero_mem' := ⟨0, by simp, by simp⟩
      smul_mem' := by
        rintro a b ⟨z, h1, h2⟩
        refine ⟨a • z, by simp [← mul_sum, h1], ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc]
        rw [← mul_sum, h2, mul_zero] }
  have mem : ∀ i, ∑ j, w j - w i ∈ H := fun i => ⟨fun s => c i s w, c1 i w, by rw [c2]; exact all i⟩
  have mem' : ∀ i, w i ∈ H := by
    intro i
    have := H.sub_mem (mem i₀) (mem i)
    rw [w₀] at this; simpa using this
  have dv : Submodule.IsPrincipal.generator H ∣ (univ : Finset (Fin n)).gcd w :=
    Finset.dvd_gcd fun i _ => (Submodule.IsPrincipal.mem_iff_generator_dvd H).1 (mem' i)
  rw [w1] at dv
  exact (Submodule.IsPrincipal.mem_iff_generator_dvd H).2 dv

end FiniteMath.SymmLaws
