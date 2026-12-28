module

public import Review.BlocksAlgebraProof.Radical
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Dimensions along a chain of ideals -/

noncomputable section
open Finset Module
open scoped Classical
namespace ChangingBlocks
namespace Algebras

variable {A : Type*} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]

/-- Dimension of an ideal. -/
def dm (I : Ideal A) : ℕ := finrank ℝ (I.restrictScalars ℝ)

theorem dm_le (I : Ideal A) : dm I ≤ finrank ℝ A := Submodule.finrank_le _

theorem dm_mono {I J : Ideal A} (h : I ≤ J) : dm I ≤ dm J :=
  Submodule.finrank_mono (s := I.restrictScalars ℝ) (t := J.restrictScalars ℝ) h

theorem dm_lt {I J : Ideal A} (h : I < J) : dm I < dm J := by
  refine Submodule.finrank_lt_finrank_of_lt (s := I.restrictScalars ℝ) (t := J.restrictScalars ℝ) ?_
  exact lt_of_le_of_ne h.le fun e => h.ne (Submodule.restrictScalars_injective ℝ A A e)

theorem step (N N' K : Submodule ℝ A) (φ : A →ₗ[ℝ] A) (le : N' ≤ N) (maps : ∀ a, φ a ∈ N)
    (ker : ∀ a, φ a ∈ N' → a ∈ K) :
    finrank ℝ A + finrank ℝ N' ≤ finrank ℝ N + finrank ℝ K := by
  let Φ : A × N' →ₗ[ℝ] A := φ.coprod N'.subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker Φ
  rw [finrank_prod] at h1
  have h2 : finrank ℝ (LinearMap.range Φ) ≤ finrank ℝ N := by
    refine Submodule.finrank_mono ?_
    rintro _ ⟨⟨a, n⟩, rfl⟩
    exact Submodule.add_mem _ (maps a) (le n.2)
  have mem : ∀ z : LinearMap.ker Φ, z.1.1 ∈ K := by
    rintro ⟨⟨a, n⟩, hz⟩
    refine ker a ?_
    have : φ a + n = 0 := hz
    rw [eq_neg_of_add_eq_zero_left this]
    exact Submodule.neg_mem _ n.2
  have h3 : finrank ℝ (LinearMap.ker Φ) ≤ finrank ℝ K := by
    refine LinearMap.finrank_le_finrank_of_injective
      (f := ((LinearMap.fst ℝ A N').domRestrict (LinearMap.ker Φ)).codRestrict K mem) ?_
    rintro ⟨⟨a, n⟩, hz⟩ ⟨⟨a', n'⟩, hz'⟩ e
    have e : a = a' := congrArg Subtype.val e
    subst e
    have z1 : φ a + n = 0 := hz
    have z2 : φ a + n' = 0 := hz'
    have : n = n' := Subtype.ext (add_left_cancel (z1.trans z2.symm))
    subst this
    rfl
  omega

/-- Spaces that are orthogonal under a form with radical in J. -/
theorem ortho (K N J : Submodule ℝ A) (μ : A →ₗ[ℝ] ℝ) (h : ∀ a ∈ K, ∀ l ∈ N, μ (a * l) = 0)
    (hJ : ∀ l, (∀ a, μ (a * l) = 0) → l ∈ J) :
    finrank ℝ K + finrank ℝ N ≤ finrank ℝ A + finrank ℝ J := by
  let θ : A →ₗ[ℝ] Dual ℝ A := (LinearMap.mul ℝ A).flip.compr₂ μ
  have θa : ∀ l a, θ l a = μ (a * l) := fun l a => rfl
  let ψ := θ.domRestrict N
  have h1 := LinearMap.finrank_range_add_finrank_ker ψ
  have h2 : finrank ℝ (LinearMap.range ψ) ≤ finrank ℝ K.dualAnnihilator := by
    refine Submodule.finrank_mono ?_
    rintro _ ⟨l, rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr fun a ha => h a ha l l.2
  have h3 : finrank ℝ (LinearMap.ker ψ) ≤ finrank ℝ J := by
    refine LinearMap.finrank_le_finrank_of_injective
      (f := (N.subtype.domRestrict (LinearMap.ker ψ)).codRestrict J fun z =>
        hJ _ fun a => by
          have := LinearMap.congr_fun (LinearMap.mem_ker.mp z.2) a
          exact this) ?_
    intro y z e
    have e' : (y.1.1 : A) = z.1.1 := congrArg (fun t : J => (t : A)) e
    exact Subtype.ext (Subtype.ext e')
  have h4 := Subspace.finrank_add_finrank_dualAnnihilator_eq K
  omega

/-- The chain for one root. -/
theorem chain_root (I : Ideal A) (P w : A) (K : ℕ → Ideal A) : ∀ e : ℕ,
    (∀ k < e, ∀ a, P * w^k * a ∈ Ideal.span {P * w^(k+1)} ⊔ I → a ∈ K k) →
    dm (Ideal.span {P * w^e} ⊔ I) + ∑ k ∈ range e, (finrank ℝ A - dm (K k)) ≤
      dm (Ideal.span {P} ⊔ I) := by
  intro e
  induction e with
  | zero => intro _; simp
  | succ e ih =>
    intro h
    have h1 := ih fun k hk => h k (by omega)
    have h2 := step ((Ideal.span {P * w^e} ⊔ I).restrictScalars ℝ)
      ((Ideal.span {P * w^(e+1)} ⊔ I).restrictScalars ℝ) ((K e).restrictScalars ℝ)
      (LinearMap.mulLeft ℝ (P * w^e)) (by
        refine (sup_le_sup_right ?_ I : Ideal.span {P * w^(e+1)} ⊔ I ≤ Ideal.span {P * w^e} ⊔ I)
        rw [Ideal.span_singleton_le_span_singleton]
        exact ⟨w, by ring⟩)
      (fun a => Ideal.mem_sup_left (Ideal.mul_mem_right a _ (Ideal.mem_span_singleton_self _)))
      (fun a ha => h e (Nat.lt_succ_self e) a ha)
    rw [Finset.sum_range_succ]
    have := dm_le (K e)
    unfold dm at *
    omega

/-- The chain for several roots. -/
theorem chain (I : Ideal A) {R : Type*} (w : R → A) (e : R → ℕ) (K : R → ℕ → Ideal A)
    (S : Finset R) (h : ∀ S' ⊆ S, ∀ c ∈ S, c ∉ S' → ∀ k < e c, ∀ a,
      (∏ r ∈ S', w r ^ e r) * w c ^ k * a ∈
        Ideal.span {(∏ r ∈ S', w r ^ e r) * w c ^ (k+1)} ⊔ I → a ∈ K c k) :
    dm (Ideal.span {∏ r ∈ S, w r ^ e r} ⊔ I) +
      ∑ c ∈ S, ∑ k ∈ range (e c), (finrank ℝ A - dm (K c k)) ≤ finrank ℝ A := by
  induction S using Finset.induction_on with
  | empty => simpa using dm_le _
  | insert c S hc ih =>
    have h1 := ih fun S' hS' r hr => h S' (hS'.trans (Finset.subset_insert c S)) r
      (Finset.mem_insert_of_mem hr)
    have h2 := chain_root I (∏ r ∈ S, w r ^ e r) (w c) (K c) (e c)
      (h S (Finset.subset_insert c S) c (Finset.mem_insert_self c S) hc)
    rw [Finset.prod_insert hc, Finset.sum_insert hc, mul_comm (w c ^ e c)]
    omega

end Algebras
end ChangingBlocks
