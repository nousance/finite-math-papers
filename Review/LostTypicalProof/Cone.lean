module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.NNReal.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic

@[expose] public section

/-!
# A mixture that no nonnegative function certifies has a second representation
-/

noncomputable section
open Finset
open scoped NNReal
namespace FiniteMath.LostTypical

variable {X : Type*}

theorem second {V : Submodule ℝ (X → ℝ)} [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    (x : ι → X) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (H : ∀ f ∈ V, (∀ t, 0 ≤ f t) → (∀ i, f (x i) = 0) → f = 0) (z : X) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ v : X →₀ ℝ≥0, ∀ f ∈ V,
      ∑ i, w i * f (x i) = ε * f z + v.sum fun t a => (a:ℝ) * f t := by
  classical
  let b := Module.finBasis ℝ V
  set N := Module.finrank ℝ V
  let φ : X → (Fin N → ℝ) := fun t j => (b j).1 t
  let Q : Set (Fin N → ℝ) := (Submodule.span ℝ≥0 (Set.range φ) : Set (Fin N → ℝ))
  have hφ (t : X) : φ t ∈ Q := Submodule.subset_span ⟨t, rfl⟩
  have smul_mem {c : ℝ} (hc : 0 ≤ c) {u : Fin N → ℝ} (hu : u ∈ Q) : c • u ∈ Q :=
    Submodule.smul_mem _ (⟨c, hc⟩ : ℝ≥0) hu
  have conv : Convex ℝ Q := fun u hu v hv a c ha hc _ =>
    Submodule.add_mem _ (smul_mem ha hu) (smul_mem hc hv)
  have zero_mem : (0 : Fin N → ℝ) ∈ Q := Submodule.zero_mem _
  -- a linear form gives a member of V
  have form (g : (Fin N → ℝ) →ₗ[ℝ] ℝ) : (fun t => g (φ t)) ∈ V ∧
      ((fun t => g (φ t)) = 0 → g = 0) := by
    have e : (fun t => g (φ t)) = ((∑ j, g (Pi.single j 1) • b j : V) : X → ℝ) := by
      funext t
      have : φ t = ∑ j, φ t j • (Pi.single j 1 : Fin N → ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [this, map_sum]
      simp [φ, mul_comm]
    refine ⟨e ▸ Subtype.property _, fun h => ?_⟩
    rw [e] at h
    have h' : (∑ j, g (Pi.single j 1) • b j : V) = 0 := Subtype.ext h
    have := Fintype.linearIndependent_iff.mp b.linearIndependent _ h'
    refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
    simpa using this j
  have ne : (interior Q).Nonempty := by
    rw [conv.interior_nonempty_iff_affineSpan_eq_top,
      AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty _ _ _ ⟨0, zero_mem⟩]
    by_contra k
    obtain ⟨g, g0, hg⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr k)
    refine g0 ((form g).2 (funext fun t => ?_))
    have : φ t -ᵥ (0 : Fin N → ℝ) ∈ vectorSpan ℝ Q := vsub_mem_vectorSpan ℝ (hφ t) zero_mem
    simpa using hg this
  set L : Fin N → ℝ := ∑ i, w i • φ (x i)
  have int : L ∈ interior Q := by
    by_contra k
    obtain ⟨g, hg⟩ := geometric_hahn_banach_open_point conv.interior isOpen_interior k
    have le (a : Fin N → ℝ) (ha : a ∈ Q) : g a ≤ g L := by
      have : a ∈ closure (interior Q) := by
        rw [conv.closure_interior_eq_closure_of_nonempty_interior ne]; exact subset_closure ha
      exact closure_minimal (fun a ha => (hg a ha).le)
        (isClosed_le g.continuous continuous_const) this
    have L0 : 0 ≤ g L := by simpa using le 0 zero_mem
    have neg (a : Fin N → ℝ) (ha : a ∈ Q) : g a ≤ 0 := by
      by_contra! pos
      have := le ((g L / g a + 1) • a) (smul_mem (by positivity) ha)
      rw [map_smul, smul_eq_mul, add_mul, div_mul_cancel₀ _ pos.ne'] at this
      linarith
    have eL : g L = ∑ i, w i * g (φ (x i)) := by simp [L]
    have z0 : ∀ i, g (φ (x i)) = 0 := by
      have s : ∑ i, w i * (-g (φ (x i))) = 0 := by
        have h1 : 0 ≤ ∑ i, w i * (-g (φ (x i))) := Finset.sum_nonneg fun i _ =>
          mul_nonneg (hw i).le (by linarith [neg _ (hφ (x i))])
        have h2 : ∑ i, w i * (-g (φ (x i))) = - g L := by rw [eL]; simp
        linarith
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
          mul_nonneg (hw i).le (by linarith [neg _ (hφ (x i))])).mp s i (Finset.mem_univ i)
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (hw i).ne'
      · linarith
    have f0 := H (fun t => (-g.toLinearMap) (φ t)) (form _).1
      (fun t => by simpa using neg _ (hφ t)) (fun i => by simpa using z0 i)
    have g0 := (form _).2 f0
    obtain ⟨a, ha⟩ := ne
    have h1 := hg a ha
    have h2 (u : Fin N → ℝ) : g u = 0 := by
      have := LinearMap.congr_fun g0 u
      simpa using this
    rw [h2, h2] at h1
    exact lt_irrefl _ h1
  have cont : Filter.Tendsto (fun ε : ℝ => L - ε • φ z) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
    have : Continuous fun ε : ℝ => L - ε • φ z := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hε, ε0⟩ := ((cont.eventually (mem_interior_iff_mem_nhds.mp int)).and
    self_mem_nhdsWithin).exists
  obtain ⟨v, hv⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hε
  refine ⟨ε, ε0, v, fun f hf => ?_⟩
  have rep : ∀ t, f t = ∑ j, b.repr ⟨f, hf⟩ j * φ t j := by
    intro t
    have := congrArg (fun u : V => u.1 t) (b.sum_repr ⟨f, hf⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at this
    exact this.symm
  let g : (Fin N → ℝ) →ₗ[ℝ] ℝ := ∑ j, b.repr ⟨f, hf⟩ j • LinearMap.proj j
  have hg (t : X) : g (φ t) = f t := by rw [rep]; simp [g]
  have key := congrArg g hv
  have : g (v.sum fun i a => a • φ i) = v.sum fun t a => (a:ℝ) * f t := by
    rw [Finsupp.sum, map_sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [NNReal.smul_def, map_smul, hg, smul_eq_mul]
  rw [this] at key
  rw [key, map_sub, map_smul, hg, map_sum]
  simp [hg]

end FiniteMath.LostTypical
