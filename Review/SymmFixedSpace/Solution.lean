module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

import Mathlib.Basic.Finite.Sigma

/-! # Low rank on a fixed subspace and the size of a covering catalogue -/

@[expose] public section

namespace FiniteMath.Verification.SymmFixedSpace

open Module

variable {F : Type*} [Field F] {t k e : ℕ}

/-- Factor the restriction through an e-dimensional space by embedding its image
and taking a linear left inverse of the embedding. -/
private theorem factor_on (S : Submodule F (Fin t → F))
    (A : (Fin t → F) →ₗ[F] (Fin k → F)) (h : finrank F (S.map A) ≤ e) :
    ∃ p : ((Fin e → F) →ₗ[F] (Fin k → F)) × (S →ₗ[F] (Fin e → F)),
      p.1.comp p.2 = A.comp S.subtype := by
  let r := A.comp S.subtype
  have hr : finrank F r.range ≤ finrank F (Fin e → F) := by
    have heq : r.range = S.map A := by
      unfold r
      rw [LinearMap.range_comp, S.range_subtype]
    rw [heq, finrank_fin_fun]
    exact h
  obtain ⟨j, hj⟩ := finrank_le_iff_exists_linearMap.mp hr
  refine ⟨(r.range.subtype.comp j.leftInverse, j.comp r.rangeRestrict), ?_⟩
  apply LinearMap.ext
  intro x
  exact congrArg r.range.subtype
    (LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hj) (r.rangeRestrict x))

variable [Fintype F]

local instance finiteMaps {V W : Type*} [AddCommGroup V] [Module F V] [Finite V]
    [AddCommGroup W] [Module F W] [Finite W] : Finite (V →ₗ[F] W) :=
  Finite.of_injective _ LinearMap.coe_injective

private theorem card_maps (F : Type*) [Field F] [Fintype F] (V : Type*)
    [AddCommGroup V] [Module F V] [Module.Finite F V] (m : ℕ) :
    Nat.card (V →ₗ[F] (Fin m → F)) = Fintype.card F ^ (m * finrank F V) := by
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card,
    finrank_linearMap, finrank_fin_fun, Nat.mul_comm]

/-- The fraction of maps of rank at most e on S is at most
q^(e(k+h)) / q^(kh), with h the dimension of S and q the field size.
Both denominators have been cleared. -/
theorem card_lowRankOn_mul_le (S : Submodule F (Fin t → F)) (k e : ℕ) :
    Nat.card {A : (Fin t → F) →ₗ[F] (Fin k → F) // finrank F (S.map A) ≤ e} *
        Fintype.card F ^ (k * finrank F S) ≤
      Fintype.card F ^ (e * (k + finrank F S)) *
        Nat.card ((Fin t → F) →ₗ[F] (Fin k → F)) := by
  let L := {A : (Fin t → F) →ₗ[F] (Fin k → F) // finrank F (S.map A) ≤ e}
  let factors := fun a : L => (factor_on S a.val a.property).choose
  have hf (a : L) : (factors a).1.comp (factors a).2 = a.val.comp S.subtype :=
    (factor_on S a.val a.property).choose_spec
  -- Store the factors of the restriction, and add an extension of the
  -- arbitrary local map to the original map. Restricting the sum recovers
  -- the local map by cancellation, after which the original map is known.
  let encode := fun p : L × (S →ₗ[F] (Fin k → F)) =>
    (factors p.1, p.1.val + p.2.exists_extend.choose)
  have hinj : Function.Injective encode := by
    rintro ⟨a, f⟩ ⟨b, g⟩ heq
    have hc : factors a = factors b := congrArg Prod.fst heq
    have hr : a.val.comp S.subtype = b.val.comp S.subtype := by
      rw [← hf, ← hf, hc]
    have hs : a.val + f.exists_extend.choose = b.val + g.exists_extend.choose :=
      congrArg Prod.snd heq
    have hfg := congrArg (fun A : (Fin t → F) →ₗ[F] (Fin k → F) => A.comp S.subtype) hs
    rw [LinearMap.add_comp, LinearMap.add_comp, f.exists_extend.choose_spec,
      g.exists_extend.choose_spec, hr] at hfg
    have : f = g := add_left_cancel hfg
    subst g
    have : a = b := Subtype.ext (add_right_cancel hs)
    subst b
    rfl
  have hcard := Nat.card_le_card_of_injective encode hinj
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, card_maps F S k,
    card_maps F (Fin e → F) k, card_maps F S e, finrank_fin_fun, ← pow_add,
    Nat.mul_comm k e, ← Nat.mul_add] at hcard
  exact hcard

/-- Union bound with a predicate selecting the eligible indices. -/
private theorem exists_large_event {ι X : Type*} [Fintype ι] [Finite X] [Nonempty X]
    (P : ι → Prop) (E : ι → X → Prop)
    (cover : ∀ x, ∃ i, P i ∧ E i x) :
    ∃ i, P i ∧ Nat.card X ≤ Fintype.card ι * Nat.card {x : X // E i x} := by
  classical
  let T := fun i : {i // P i} => {x : X // E i.val x}
  have hsum : Nat.card X ≤ ∑ i, Nat.card (T i) := by
    rw [← Nat.card_sigma]
    apply Nat.card_le_card_of_surjective (fun z : Σ i, T i => z.2.val)
    intro x
    obtain ⟨i, hi, hx⟩ := cover x
    exact ⟨⟨⟨i, hi⟩, ⟨x, hx⟩⟩, rfl⟩
  obtain ⟨i₀, hi₀, _⟩ := cover (Classical.arbitrary X)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => Nat.card (T i))
    ⟨⟨i₀, hi₀⟩, Finset.mem_univ _⟩
  refine ⟨i.val, i.property, hsum.trans ?_⟩
  calc
    ∑ j, Nat.card (T j) ≤ ∑ _j : {j // P j}, Nat.card (T i) := Finset.sum_le_sum hi
    _ = Fintype.card {j // P j} * Nat.card (T i) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ Fintype.card ι * Nat.card (T i) := Nat.mul_le_mul_right _ (Fintype.card_subtype_le P)

/-- A covering catalogue contains an eligible space of dimension h for which
q^(kh) ≤ (catalogue size) q^(e(k+h)). In particular the dimensions may vary,
and P can enforce a lower bound on the dimension of each eligible space. -/
theorem exists_pow_le_card_mul_of_cover {ι : Type*} [Fintype ι]
    (S : ι → Submodule F (Fin t → F)) (k e : ℕ) (P : ι → Prop)
    (cover : ∀ A : (Fin t → F) →ₗ[F] (Fin k → F),
      ∃ i, P i ∧ finrank F ((S i).map A) ≤ e) :
    ∃ i, P i ∧ Fintype.card F ^ (k * finrank F (S i)) ≤
      Fintype.card ι * Fintype.card F ^ (e * (k + finrank F (S i))) := by
  let X := (Fin t → F) →ₗ[F] (Fin k → F)
  obtain ⟨i, hi, hlarge⟩ := exists_large_event P
    (fun i (A : X) => finrank F ((S i).map A) ≤ e) cover
  refine ⟨i, hi, ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := X))
  have h := Nat.mul_le_mul_right (Fintype.card F ^ (k * finrank F (S i))) hlarge
  rw [Nat.mul_assoc] at h
  apply (h.trans (Nat.mul_le_mul_left _ (card_lowRankOn_mul_le (S i) k e))).trans_eq
  rw [← Nat.mul_assoc, Nat.mul_comm]

/-- If every map has a low-rank witness saving at least d in the exponent,
the catalogue must contain at least q^d entries. -/
theorem pow_le_card_of_cover {ι : Type*} [Fintype ι]
    (S : ι → Submodule F (Fin t → F)) (k e d : ℕ)
    (cover : ∀ A : (Fin t → F) →ₗ[F] (Fin k → F), ∃ i,
      d + e * (k + finrank F (S i)) ≤ k * finrank F (S i) ∧
      finrank F ((S i).map A) ≤ e) :
    Fintype.card F ^ d ≤ Fintype.card ι := by
  obtain ⟨i, hdim, h⟩ := exists_pow_le_card_mul_of_cover S k e
    (fun i => d + e * (k + finrank F (S i)) ≤ k * finrank F (S i)) cover
  have hpow := (Nat.pow_le_pow_right (Fintype.card_pos (α := F)) hdim).trans h
  rw [pow_add] at hpow
  exact Nat.le_of_mul_le_mul_right hpow (Nat.pow_pos Fintype.card_pos)

end FiniteMath.Verification.SymmFixedSpace
