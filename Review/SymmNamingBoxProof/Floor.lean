module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # Lattice points in a scaled half-open parallelepiped (discrete form)

Integer points `x = c + ∑ μ_k v_k` with `μ ∈ [0,B)^d`, for really independent integer
vectors `v_k`, number at most `B^d [ℤ^d : Λ]`, where `Λ` is the integer span of the `v_k`:
`x ↦ (⌊μ⌋, x mod Λ)` is injective. This replaces the volume count in both halves of the
proof of Lemma 7.4 (box inequality). -/

noncomputable section
namespace FiniteMath.SymmBox
open Finset
open scoped Classical

theorem floor_count {d : ℕ} {κ : Type} [Fintype κ] (v : κ → (Fin d → ℤ))
    (hv : LinearIndependent ℝ (fun k => fun i => (v k i : ℝ)))
    (hfin : (Submodule.span ℤ (Set.range v)).toAddSubgroup.FiniteIndex)
    (X : Finset (Fin d → ℤ)) (c : Fin d → ℝ) (B : ℕ) (μ : (Fin d → ℤ) → κ → ℝ)
    (hμ : ∀ x ∈ X, (fun i => (x i : ℝ)) = c + ∑ k, μ x k • (fun i => (v k i : ℝ)))
    (hr : ∀ x ∈ X, ∀ k, 0 ≤ μ x k ∧ μ x k < B) :
    X.card ≤ B ^ Fintype.card κ * (Submodule.span ℤ (Set.range v)).toAddSubgroup.index := by
  set Λ := (Submodule.span ℤ (Set.range v)).toAddSubgroup
  have : Finite ((Fin d → ℤ) ⧸ Λ) := AddSubgroup.finite_quotient_of_finiteIndex
  let _ := Fintype.ofFinite ((Fin d → ℤ) ⧸ Λ)
  have hB : ∀ x ∈ X, ∀ k, ⌊μ x k⌋₊ < B := fun x hx k =>
    (Nat.floor_lt (hr x hx k).1).mpr (hr x hx k).2
  let F : (Fin d → ℤ) → (κ → ℕ) × ((Fin d → ℤ) ⧸ Λ) := fun x =>
    (fun k => ⌊μ x k⌋₊, (x : (Fin d → ℤ) ⧸ Λ))
  have hinj : Set.InjOn F X := by
    intro x hx x' hx' e
    simp only [F, Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    rw [QuotientAddGroup.eq] at e2
    obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp e2
    -- real form of `-x + x' = ∑ n_k v_k`
    have hq : ∑ k, ((μ x' k - μ x k - n k) • fun i => (v k i : ℝ)) = 0 := by
      have h1 := hμ x hx
      have h2 := hμ x' hx'
      funext i
      have h3 := congrFun hn i
      have hx1 := congrFun h1 i
      have hx2 := congrFun h2 i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.neg_apply,
        Pi.zero_apply] at h3 hx1 hx2 ⊢
      have h4 : ((-x i + x' i : ℤ) : ℝ) = ∑ k, (n k : ℝ) * v k i := by
        rw [← h3]; push_cast; rfl
      simp only [sub_mul, Finset.sum_sub_distrib]
      push_cast at h4
      linarith
    have hz := (Fintype.linearIndependent_iff.mp hv) _ hq
    have hμeq : ∀ k, μ x k = μ x' k := by
      intro k
      have hk := hz k
      have hf := congrFun e1 k
      have a1 := Nat.floor_le (hr x hx k).1
      have a2 := Nat.lt_floor_add_one (μ x k)
      have a3 := Nat.floor_le (hr x' hx' k).1
      have a4 := Nat.lt_floor_add_one (μ x' k)
      rw [hf] at a1 a2
      have hlt : |(n k : ℝ)| < 1 := by rw [abs_lt]; constructor <;> linarith
      have hn0 : n k = 0 := by
        have : |n k| < 1 := by exact_mod_cast hlt
        rw [abs_lt] at this; omega
      rw [hn0] at hk; push_cast at hk; linarith
    have hc : (fun i => (x i : ℝ)) = fun i => (x' i : ℝ) := by
      rw [hμ x hx, hμ x' hx']; simp only [hμeq]
    funext i
    exact_mod_cast congrFun hc i
  let T := (Fintype.piFinset fun _ : κ => Finset.range B) ×ˢ
    (univ : Finset ((Fin d → ℤ) ⧸ Λ))
  calc X.card ≤ T.card := by
        refine Finset.card_le_card_of_injOn F ?_ hinj
        intro x hx
        rw [Finset.mem_coe, Finset.mem_product]
        exact ⟨Fintype.mem_piFinset.mpr fun k => Finset.mem_range.mpr (hB x hx k),
          Finset.mem_univ _⟩
    _ = _ := by
        rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_range,
          Finset.card_univ, Finset.card_univ, AddSubgroup.index_eq_card,
          Nat.card_eq_fintype_card]

end FiniteMath.SymmBox
