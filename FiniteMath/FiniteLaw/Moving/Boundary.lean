module

public import FiniteMath.FiniteLaw.Moving.Residual
public import FiniteMath.FiniteLaw.JSSMultiplicitySqrtStability
public import FiniteMath.FiniteLaw.JSSLower

/-! Passing from the strictly positive laws to the closed simplex. For
fixed dimensions all relevant probabilities are finite sums of monomials.
The resulting neighbourhood estimates admit one cutoff on any compact set. -/

@[expose] public section
noncomputable section
namespace JSS.Moving

open Filter Finset Shannon
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {w : ι → ℝ} {F : Type*} [Field F]

theorem Law.has_pos (law : Law w) : ∃ i, 0 < w i := by
  by_contra! h
  exact zero_ne_one ((sum_eq_zero (s := univ) (f := w)
    fun i _ => (h i).antisymm (law.1 i)).symm.trans law.2)

theorem Law.approx (law : Law w) : NeBot (near w) := by
  let u (t : ℝ) (i : ι) := (w i + t) / (1 + Fintype.card ι * t : ℝ)
  have lim : Tendsto u (𝓝[>] 0) (𝓝 w) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have c : ContinuousAt (fun t : ℝ => u t i) 0 := by
      unfold u
      fun_prop (disch := norm_num)
    simpa [u] using c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have good : ∀ᶠ t in 𝓝[>] (0:ℝ), u t ∈ positiveLaws ι := by
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    have tpos : 0 < t := ht
    have den : 0 < (1 + Fintype.card ι * t : ℝ) := by positivity
    refine ⟨fun i => div_pos (add_pos_of_nonneg_of_pos (law.1 i) tpos) den, ?_⟩
    simp [u, ← sum_div, sum_add_distrib, law.2, div_self den.ne']
  exact (tendsto_nhdsWithin_iff.mpr ⟨lim,good⟩).neBot

theorem law_box {P : (ι → ℝ) → ℕ → Prop}
    (hc : ∀ n, IsClosed {v | P v n}) (h : ∀ᶠ p in moving w, P p.1 p.2) :
    ∃ N : ℕ, ∀ᶠ v in 𝓝 w, Law v → ∀ n ≥ N, P v n := by
  obtain ⟨N,hN⟩ := box (P := P) h
  refine ⟨N, ?_⟩
  have all : ∀ᶠ v in 𝓝 w, v ∈ positiveLaws ι → ∀ n ≥ N, P v n :=
    eventually_nhdsWithin_iff.mp hN
  filter_upwards [eventually_eventually_nhds.mpr all] with v hv
  intro law n hn
  let := law.approx
  have mem : ∀ᶠ u in near v, u ∈ {u | P u n} := by
    filter_upwards [hv.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with u hu hm
    exact hu hm n hn
  exact (hc n).mem_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds) mem

theorem compact_cutoff {K : Set (ι → ℝ)} (hc : IsCompact K)
    {P : (ι → ℝ) → ℕ → Prop}
    (hs : ∀ w ∈ K, Law w)
    (localP : ∀ w ∈ K, ∃ N : ℕ, ∀ᶠ v in 𝓝 w, Law v → ∀ n ≥ N, P v n) :
    ∀ᶠ n : ℕ in atTop, ∀ v ∈ K, P v n := by
  apply hc.induction_on (p := fun s => ∀ᶠ n : ℕ in atTop, ∀ v ∈ s, P v n)
  · exact Eventually.of_forall (by simp)
  · intro s t h ht
    exact ht.mono (fun _ hn v hv => hn v (h hv))
  · intro s t h g
    filter_upwards [h,g] with n hn gn
    exact fun v hv => hv.elim (hn v) (gn v)
  · intro x hx
    obtain ⟨N,hN⟩ := localP x hx
    refine ⟨K ∩ {v | Law v → ∀ n ≥ N, P v n}, inter_mem_nhdsWithin K hN, ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    exact fun v hv => hv.2 (hs _ hv.1) n hn

theorem continuous_base (a : ι → F) (k : ℕ) : Continuous (fun v => Exact.base a v k) := by
  unfold Exact.base
  apply Continuous.max
  · apply Continuous.pow
    apply continuous_finsetSum
    intro i _
    by_cases h : a i = 0 <;> simp only [h,ite_true,ite_false] <;> fun_prop
  · fun_prop

theorem continuous_tail (a : ι → F) (k n : ℕ) : Continuous (fun v => Exact.tail a v k n) := by
  unfold Exact.tail
  apply continuous_finsetSum
  intro X _
  by_cases h : (X.map a).rank + k ≤ n <;> simp only [h,ite_true,ite_false] <;> fun_prop

theorem continuous_mass (a : ι → F) (k n : ℕ) : Continuous (fun v => Exact.mass a v k n) := by
  unfold Exact.mass
  apply continuous_finsetSum
  intro X _
  by_cases h : (X.map a).rank + k = n <;> simp only [h,ite_true,ite_false] <;> fun_prop

theorem tail_le_one (a : ι → F) (law : Law w) (k n : ℕ) : Exact.tail a w k n ≤ 1 := by
  have h := Multiplicity.weight_sum_pow (I := Fin n) (J := Fin n) w
  rw [law.2, one_pow] at h
  refine le_trans ?_ h.le
  apply sum_le_sum
  intro X _
  split
  · exact le_rfl
  · exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => law.1 _

end JSS.Moving
