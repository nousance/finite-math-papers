module

public import Review.LostTypicalProof.Symmetric

@[expose] public section

/-!
# At a vector with different positive entries all nearby coordinates occur
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical Topology
namespace FiniteMath.LostTypical
open LostTypes

variable {b : ℕ}

theorem coords_injective_derivative {p v : Fin b → ℝ} (inj : Function.Injective p)
    (h : ∀ i, HasDerivAt (fun s : ℝ => coords (p + s • v) i) 0 0) : v = 0 := by
  funext k
  let T := - p k
  have h1 : HasDerivAt (fun s : ℝ => ∏ i, (T + (p + s • v) i)) 0 0 := by
    simp only [product]
    have := (HasDerivAt.fun_sum fun i (_ : i ∈ univ) =>
      (h i).mul_const (T ^ (b - ((i:ℕ)+1)))).const_add (T^b)
    simpa using this
  have h2 : HasDerivAt (fun s : ℝ => ∏ i, (T + (p + s • v) i))
      (v k * ∏ i ∈ univ.erase k, (T + p i)) 0 := by
    have e (s : ℝ) : ∏ i, (T + (p + s • v) i) = s * v k * ∏ i ∈ univ.erase k, (T + (p + s • v) i) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      congr 1
      simp [T]
    simp only [e]
    have c : ContinuousAt (fun s : ℝ => ∏ i ∈ univ.erase k, (T + (p + s • v) i)) 0 := by
      refine Continuous.continuousAt ?_
      simp only [Pi.add_apply, Pi.smul_apply]
      fun_prop
    rw [hasDerivAt_iff_tendsto_slope]
    have t : Filter.Tendsto (fun s : ℝ => v k * ∏ i ∈ univ.erase k, (T + (p + s • v) i)) (𝓝[≠] 0)
        (𝓝 (v k * ∏ i ∈ univ.erase k, (T + p i))) := by
      have := (c.const_mul (v k)).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using this
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have : s ≠ 0 := hs
    simp only [slope_def_field, zero_mul, sub_zero]
    field_simp
  have h3 := h2.unique h1
  rcases mul_eq_zero.mp h3 with h | h
  · exact h
  · obtain ⟨i, hi, k'⟩ := Finset.prod_eq_zero_iff.mp h
    refine absurd (inj ?_) (Finset.ne_of_mem_erase hi)
    simp only [T] at k'
    linarith

/-- Near the coordinates of a vector with different positive entries and sum one, all values
with e₁ = 1 are the coordinates of vectors of slot probabilities. -/
theorem nearby (p : Simplex (Fin b)) (inj : Function.Injective p.1) (pos : ∀ i, 0 < p.1 i) :
    ∀ᶠ e in 𝓝 (coords p.1), (∀ i : Fin b, (i:ℕ) = 0 → e i = 1) →
      ∃ q : Simplex (Fin b), coords q.1 = e := by
  let F : (Fin b → ℝ) → (Fin b → ℝ) := coords
  have hF : ContDiff ℝ 1 F := contDiff_pi.mpr fun i => LostOrbits.eval_contDiff _
  have st : HasStrictFDerivAt F (fderiv ℝ F p.1) p.1 := hF.contDiffAt.hasStrictFDerivAt
    (hF.differentiable one_ne_zero p.1).hasFDerivAt one_ne_zero
  have injD : Function.Injective (fderiv ℝ F p.1) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => coords_injective_derivative inj fun i => ?_
    have line : HasDerivAt (fun s : ℝ => p.1 + s • v) v 0 := by
      have := ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p.1
      rw [one_smul] at this
      exact this
    have hd : HasFDerivAt F (fderiv ℝ F p.1) (p.1 + (0:ℝ) • v) := by simpa using st.hasFDerivAt
    have := hasDerivAt_pi.mp (hd.comp_hasDerivAt (0:ℝ) line) i
    rw [hv] at this
    exact this
  have surj : (fderiv ℝ F p.1).range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp injD)
  have nhds := st.map_nhds_eq_of_surj surj
  have U : {q : Fin b → ℝ | ∀ i, 0 < q i} ∈ 𝓝 p.1 := by
    refine IsOpen.mem_nhds ?_ pos
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have := Filter.image_mem_map (m := F) U
  rw [nhds] at this
  filter_upwards [this] with e he he1
  obtain ⟨q, hq, rfl⟩ := he
  refine ⟨⟨q, fun i => (hq i).le, ?_⟩, rfl⟩
  rcases Nat.eq_zero_or_pos b with h | h
  · subst h
    have := p.2.2
    simp at this
  · have := he1 ⟨0, h⟩ rfl
    simpa [F, coords, MvPolynomial.esymm_one] using this

theorem coords_zero (p : Simplex (Fin b)) (i : Fin b) (h : (i:ℕ) = 0) : coords p.1 i = 1 := by
  have : (i:ℕ) + 1 = 1 := by omega
  rw [coords, this, MvPolynomial.esymm_one, map_sum]
  simpa using p.2.2

end FiniteMath.LostTypical
