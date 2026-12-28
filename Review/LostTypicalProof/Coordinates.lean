module

public import Review.LostTypicalProof.Decide

@[expose] public section

/-!
# Conditions on the coordinates of random types that hold almost surely
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical Topology
namespace FiniteMath.LostTypical
open LostTypes

variable {r h : ℕ} {P : Measure (Simplex (Fin (r+1)))}

/-- The vector (1, ..., b)/(1+...+b): different positive entries with sum one. -/
def ladder (r : ℕ) : Simplex (Fin (r+1)) :=
  ⟨fun i => ((i:ℝ)+1) / ∑ j : Fin (r+1), ((j:ℝ)+1), fun i => by positivity, by
    rw [← Finset.sum_div, div_self]
    exact (Finset.sum_pos (fun i _ => by positivity) Finset.univ_nonempty).ne'⟩

theorem ladder_sum (r : ℕ) : 0 < ∑ j : Fin (r+1), ((j:ℝ)+1) :=
  Finset.sum_pos (fun i _ => by positivity) Finset.univ_nonempty

theorem ladder_pos (r : ℕ) (i : Fin (r+1)) : 0 < (ladder r).1 i :=
  div_pos (by positivity) (ladder_sum r)

theorem ladder_inj (r : ℕ) : Function.Injective (ladder r).1 := by
  intro i j e
  have := (div_left_inj' (ladder_sum r).ne').mp e
  exact Fin.ext (by exact_mod_cast add_right_cancel this)

/-- A nonzero polynomial in the coordinates of the types is nonzero almost surely. -/
theorem generic_place [IsProbabilityMeasure P] (hP : hasDensity P)
    {R : MvPolynomial (Fin h × Fin r) ℝ} (hR : R ≠ 0) :
    ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P),
      MvPolynomial.eval (fun x => place (p x.1).1 x.2) R ≠ 0 := by
  let Q : MvPolynomial (Fin h × Fin (r+1)) ℝ := MvPolynomial.aeval (fun x : Fin h × Fin r =>
    MvPolynomial.rename (fun i => (x.1, i)) (MvPolynomial.esymm (Fin (r+1)) ℝ (x.2+2))) R
  have ev (q : Fin h → Fin (r+1) → ℝ) : MvPolynomial.eval (fun x => q x.1 x.2) Q =
      MvPolynomial.eval (fun x => place (q x.1) x.2) R := by
    simp only [Q]
    rw [← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
    simp only [RingHom.coe_coe]
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    funext x
    simp only [place]
    exact MvPolynomial.eval_rename _ _ _
  obtain ⟨v, hv⟩ := exists_direction hR
  let y : Fin h × Fin r → ℝ := fun x => place (ladder r).1 x.2
  obtain ⟨q, q0, hq⟩ := hv y
  have near : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j : Fin h, ∃ z : Simplex (Fin (r+1)),
      place z.1 = fun i => (y + t • v) (j, i) := by
    refine Filter.eventually_all.mpr fun j => ?_
    have c : Continuous fun t : ℝ => (fun i => (y + t • v) (j, i) : Fin r → ℝ) := by
      refine continuous_pi fun i => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    have := c.tendsto 0
    have e : (fun i => (y + (0:ℝ) • v) (j, i)) = place (ladder r).1 := by
      funext i; simp [y]
    rw [e] at this
    exact this.eventually (place_nearby _ (ladder_inj r) (ladder_pos r))
  have nz : ∀ᶠ t in 𝓝[≠] (0:ℝ), q.eval t ≠ 0 := by
    have fin : {t : ℝ | q.eval t = 0}.Finite :=
      (q.roots.toFinset.finite_toSet).subset fun t ht => by simpa [q0] using ht
    have := (fin.subset (t := {t : ℝ | q.eval t = 0} \ {0}) Set.sdiff_subset).isClosed.isOpen_compl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (this.mem_nhds (by simp)), self_mem_nhdsWithin]
      with t h1 h2 h3
    exact h1 ⟨h3, h2⟩
  obtain ⟨t, ht, ht'⟩ := ((near.filter_mono nhdsWithin_le_nhds).and nz).exists
  choose z hz using ht
  have := generic hP Q (fun j => (z j).1) (fun j => (z j).2.2) (by
    rw [ev fun j => (z j).1, show (fun x : Fin h × Fin r => place (z x.1).1 x.2) = y + t • v from
      funext fun x => congrFun (hz x.1) x.2, hq]
    exact ht')
  exact this.mono fun p hp => by rwa [ev fun j => (p j).1] at hp

/-- Almost surely all types are interior: their entries are positive and different. -/
theorem generic_interior [IsProbabilityMeasure P] (hP : hasDensity P) :
    ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P),
      ∀ j, Function.Injective (p j).1 ∧ ∀ i, 0 < (p j).1 i := by
  refine ae_all_iff.mpr fun j => ?_
  have h1 : ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P), ∀ i, (p j).1 i ≠ 0 := by
    refine ae_all_iff.mpr fun i => ?_
    have := generic (h := h) hP (MvPolynomial.X (j, i)) (fun _ => (ladder r).1)
      (fun _ => (ladder r).2.2) (by simpa using (ladder_pos r i).ne')
    simpa using this
  have h2 : ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P), ∀ i i', i ≠ i' → (p j).1 i ≠ (p j).1 i' := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun i' => ?_
    by_cases k : i = i'
    · exact Filter.Eventually.of_forall fun p hn => absurd k hn
    · have := generic (h := h) hP (MvPolynomial.X (j, i) - MvPolynomial.X (j, i'))
        (fun _ => (ladder r).1) (fun _ => (ladder r).2.2)
        (by simpa [sub_eq_zero] using fun e => k (ladder_inj r e))
      refine this.mono fun p hp _ => ?_
      simpa [sub_eq_zero] using hp
  filter_upwards [h1, h2] with p h1 h2
  exact ⟨fun i i' e => by by_contra k; exact h2 i i' k e,
    fun i => lt_of_le_of_ne ((p j).2.1 i) (h1 i).symm⟩

/-- Almost surely the values of e₂ are different. -/
theorem generic_first [IsProbabilityMeasure P] (hP : hasDensity P) (o : Fin r) :
    ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P), Function.Injective fun j => place (p j).1 o := by
  have : ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P), ∀ j j', j ≠ j' →
      place (p j).1 o ≠ place (p j').1 o := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun j' => ?_
    by_cases k : j = j'
    · exact Filter.Eventually.of_forall fun p hn => absurd k hn
    · have := generic_place (h := h) hP (R := MvPolynomial.X (j, o) - MvPolynomial.X (j', o)) (by
        rw [sub_ne_zero]
        exact fun e => k (congrArg Prod.fst (MvPolynomial.X_injective e)))
      refine this.mono fun p hp _ => ?_
      simpa [sub_eq_zero] using hp
  exact this.mono fun p hp j j' e => by by_contra k; exact hp j j' k e

end FiniteMath.LostTypical
