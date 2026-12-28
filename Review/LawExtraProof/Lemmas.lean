module

public import FiniteMath.FiniteLaw.JSSFinitelyGeneratedPadic
public import FiniteMath.FiniteLaw.JSSSparseMass
public import FiniteMath.FiniteLaw.JSSExtremizerAlphabet
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! The specialization of the letters, and the mass of a subspace for a law with arbitrary support. -/

noncomputable section
namespace FiniteMath.LawLemmas
open Finset
open scoped Classical

theorem specialization (A : Finset ℂ) :
    ∃ (q : ℕ) (_ : Fact q.Prime), #A + 2 < q ∧
      ∃ f : Algebra.adjoin ℤ (A : Set ℂ) →+* ℤ_[q],
        (∀ x : Algebra.adjoin ℤ (A : Set ℂ), (x : ℂ) ∈ A → x ≠ 0 → IsUnit (f x)) ∧
        (∀ x y : Algebra.adjoin ℤ (A : Set ℂ), (x : ℂ) ∈ A → (y : ℂ) ∈ A → x - y ≠ 0 → IsUnit (f (x - y))) ∧
        ∀ x y u v : Algebra.adjoin ℤ (A : Set ℂ), (x : ℂ) ∈ A → (y : ℂ) ∈ A → (u : ℂ) ∈ A → (v : ℂ) ∈ A →
          x * y - u * v ≠ 0 → IsUnit (f (x * y - u * v)) := by
  let C : Set ℂ := A ∪ (fun p : ℂ × ℂ => p.1 - p.2) '' (A ×ˢ A) ∪
    (fun p : (ℂ × ℂ) × ℂ × ℂ => p.1.1 * p.1.2 - p.2.1 * p.2.2) '' ((A ×ˢ A) ×ˢ (A ×ˢ A))
  have hC : C.Finite := by
    refine (A.finite_toSet.union ?_).union ?_
    · exact (A.finite_toSet.prod A.finite_toSet).image _
    · exact ((A.finite_toSet.prod A.finite_toSet).prod (A.finite_toSet.prod A.finite_toSet)).image _
  let S : Set ℂ := C ∪ (fun x => x⁻¹) '' C
  have hS : S.Finite := hC.union (hC.image _)
  let R := Algebra.adjoin ℚ S
  have : Algebra.FiniteType ℚ R := R.fg_iff_finiteType.mp (Subalgebra.fg_def.mpr ⟨S, hS, rfl⟩)
  have hT : ((fun x : R => (x : ℂ)) ⁻¹' S).Finite := hS.preimage Subtype.val_injective.injOn
  obtain ⟨q, hq, hbound, f, hf⟩ := JSS.exists_bounded_specialization _ hT (#A + 2)
  have hAR : ∀ x ∈ Algebra.adjoin ℤ (A : Set ℂ), x ∈ R := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl hx)))
    | algebraMap r => simp
    | add x y _ _ hx hy => exact R.add_mem hx hy
    | mul x y _ _ hx hy => exact R.mul_mem hx hy
  let g : Algebra.adjoin ℤ (A : Set ℂ) →+* R :=
    { toFun := fun x => ⟨x, hAR x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hint : ∀ x (hx : x ∈ Algebra.adjoin ℤ (A : Set ℂ)), f (g ⟨x, hx⟩) ∈ PadicInt.subring q := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hf _ (Or.inl (Or.inl (Or.inl hx)))
    | algebraMap r =>
      have : g ⟨algebraMap ℤ ℂ r, Subalgebra.algebraMap_mem _ r⟩ = (r : R) := by
        refine Subtype.ext ?_
        simp [g]
      rw [this, map_intCast]
      exact intCast_mem (PadicInt.subring q) r
    | add x y hx hy h1 h2 =>
      have := (PadicInt.subring q).add_mem h1 h2
      rwa [← map_add, ← map_add] at this
    | mul x y hx hy h1 h2 =>
      have := (PadicInt.subring q).mul_mem h1 h2
      rwa [← map_mul, ← map_mul] at this
  let φ : Algebra.adjoin ℤ (A : Set ℂ) →+* ℤ_[q] := (f.comp g).codRestrict (PadicInt.subring q) fun x => hint x x.2
  have hφ (x : Algebra.adjoin ℤ (A : Set ℂ)) : ((φ x : ℤ_[q]) : ℚ_[q]) = f (g x) := rfl
  have hunit (x : Algebra.adjoin ℤ (A : Set ℂ)) (hx : (x : ℂ) ∈ C) (h0 : x ≠ 0) : IsUnit (φ x) := by
    have hi : (x : ℂ)⁻¹ ∈ S := Or.inr ⟨x, hx, rfl⟩
    let y : R := ⟨(x : ℂ)⁻¹, Algebra.subset_adjoin hi⟩
    have hy : ‖f y‖ ≤ 1 := hf y hi
    have hxy : g x * y = 1 := by
      refine Subtype.ext ?_
      exact mul_inv_cancel₀ fun h => h0 (Subtype.ext h)
    refine IsUnit.of_mul_eq_one (⟨f y, hy⟩ : ℤ_[q]) ?_
    refine PadicInt.ext ?_
    change f (g x) * f y = 1
    rw [← map_mul, hxy, map_one]
  refine ⟨q, hq, hbound, φ, ?_, ?_, ?_⟩
  · exact fun x hx h0 => hunit x (Or.inl (Or.inl hx)) h0
  · exact fun x y hx hy h0 => hunit _ (Or.inl (Or.inr ⟨(x, y), ⟨hx, hy⟩, rfl⟩)) h0
  · exact fun x y u v hx hy hu hv h0 =>
      hunit _ (Or.inr ⟨((x, y), (u, v)), ⟨⟨hx, hy⟩, ⟨hu, hv⟩⟩, rfl⟩) h0

theorem subspace_mass (q : ℕ) [Fact q.Prime] (μ : ZMod q → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hs : ∑ x, μ x = 1)
    (d : ℕ) (hd : 0 < d) (m : ℕ) (V : Submodule (ZMod q) (Fin m → ZMod q))
    (hV : Module.finrank (ZMod q) V + d = m) :
    (∑ x : Fin m → ZMod q, if x ∈ V then ∏ i, μ (x i) else 0) ≤ max (μ 0 ^ d) (∑ x, μ x ^ (d + 1)) := by
  let ι := {x : ZMod q // 0 < μ x}
  let w : ι → ℝ := fun x => μ x
  let a : ι → ZMod q := fun x => x
  have ha : Function.Injective a := Subtype.val_injective
  have hsym : JSS.symbolMass w a = μ := by
    funext z
    by_cases hz : 0 < μ z
    · exact JSS.symbolMass_letter (w := w) ha ⟨z, hz⟩
    · have h0 : μ z = 0 := le_antisymm (not_lt.1 hz) (hμ z)
      rw [h0]
      refine sum_eq_zero fun x _ => ite_eq_right fun h => hz ?_
      rw [← h]
      exact x.2
  have hpow (j : ℕ) : ∑ x, w x ^ (j + 1) = ∑ x, μ x ^ (j + 1) := by
    have h := JSS.Extremizer.symbolMass_collision (w := w) ha j
    rw [hsym] at h
    exact h.symm
  have hsum : ∑ x, w x = 1 := by simpa [hs] using hpow 0
  have hzero : (∑ x, if a x = 0 then w x else 0) = μ 0 := congrFun hsym 0
  have hmass := JSS.Extremizer.symbolMass_subspace_mass w a V
  rw [hsym] at hmass
  set M := max (μ 0 ^ d) (∑ x, μ x ^ (d + 1)) with hM
  have hM0 : 0 ≤ M := le_max_of_le_left (pow_nonneg (hμ 0) d)
  have hroot : (M ^ ((d : ℝ)⁻¹)) ^ d = M := Real.rpow_inv_natCast_pow hM0 hd.ne'
  have hz : μ 0 ≤ M ^ ((d : ℝ)⁻¹) := by
    refine le_of_pow_le_pow_left₀ hd.ne' (Real.rpow_nonneg hM0 _) ?_
    rw [hroot]
    exact le_max_left _ _
  have h := JSS.sparse_subspace_le (w := w) (a := a) (k := d) (d := d) (β := M ^ ((d : ℝ)⁻¹)) (fun x => x.2) hsum ha hd
    (Real.rpow_nonneg hM0 _) (by rw [hroot, hpow]; exact le_max_right _ _) (by rw [hzero]; exact hz) V
    (by rw [hV, Fintype.card_fin]) le_rfl
  rw [hroot] at h
  exact hmass.symm.le.trans h

end FiniteMath.LawLemmas
