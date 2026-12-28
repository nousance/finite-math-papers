module

public import FiniteMath.FiniteLaw.Moving.Assembly

/-! The absolute error divided by the leading exponential scale is at most
exp(-γ n), eventually with a single γ and cutoff on a compact set.
The compact set may meet many faces of the probability simplex. -/

@[expose] public section
noncomputable section
namespace JSS.Moving

open Filter Finset
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {F : Type*} [Field F] {a : ι → F} {k : ℕ}

def Window (a : ι → F) (k : ℕ) (γ : ℝ) (v : ι → ℝ) (n : ℕ) :=
  Accurate a v k n (Exact.base a v k ^ n * Real.exp (-γ * n))

theorem window_closed (a : ι → F) (k : ℕ) (γ : ℝ) (n : ℕ) :
    IsClosed {v | Window a k γ v n} := by
  have hc := continuous_leading a k n
  have err := ((continuous_base a k).pow n).mul
    (continuous_const (y := Real.exp (-γ * n)))
  exact (isClosed_le ((continuous_tail a k n).sub hc).abs err).inter
    (isClosed_le ((continuous_mass a k n).sub hc).abs err)

theorem Window.weaken {v : ι → ℝ} {γ δ : ℝ} {n : ℕ}
    (law : Law v) (h : Window a k γ v n) (le : δ ≤ γ) : Window a k δ v n :=
  Accurate.mono h (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg le) (Nat.cast_nonneg _)))
    (pow_nonneg (law.base_pos a _).le _))

variable [Algebra ℚ F]

theorem local_window (a : ι → F) (ha : Function.Injective a) (hk : 0 < k)
    {w : ι → ℝ} (law : Law w) (neq : Unequal w) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ, ∀ᶠ v in 𝓝 w, Law v → ∀ n ≥ N, Window a k γ v n := by
  obtain ⟨B,hB,hBM,err⟩ := expansion_both a ha law neq hk
  obtain ⟨m,hm,hmM⟩ := exists_between hBM
  let γ := Real.log m - Real.log B
  have hp := hB.trans hm
  have hγ : 0 < γ := sub_pos.mpr (Real.log_lt_log hB hm)
  have strict : B < Exact.base a w k * Real.exp (-γ) := by
    have e : Real.exp (-γ) = B/m := by
      rw [show -γ = Real.log B - Real.log m from neg_sub _ _,
        Real.exp_sub,Real.exp_log hB,Real.exp_log hp]
    rw [e,← mul_div_assoc,lt_div_iff₀ hp,mul_comm B]
    exact mul_lt_mul_of_pos_right hmM hB
  have win : ∀ᶠ v in near w, B < Exact.base a v k * Real.exp (-γ) :=
    (((continuous_base a k).mul continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).eventually_const_lt strict
  refine ⟨γ,hγ,law_box (P := Window a k γ) (window_closed a k γ) ?_⟩
  filter_upwards [err,tendsto_fst.eventually win] with p he hg
  apply he.mono
  rw [mul_comm (-γ),Real.exp_natCast_mul,←mul_pow]
  exact pow_le_pow_left₀ hB.le hg.le p.2

/-- Uniform relative-to-base error for the whole pattern sum. In particular,
the coefficient multiplying the exponential error can be taken to be one. -/
theorem uniform_patterns (a : ι → F) (ha : Function.Injective a) (hk : 0 < k)
    {K : Set (ι → ℝ)} (hc : IsCompact K) (hs : ∀ w ∈ K, Law w ∧ Unequal w) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop, ∀ v ∈ K, Window a k γ v n := by
  have cover : ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop, ∀ v ∈ K, Law v → Window a k γ v n := by
    apply hc.induction_on (p := fun s => ∃ γ : ℝ, 0 < γ ∧
      ∀ᶠ n : ℕ in atTop, ∀ v ∈ s, Law v → Window a k γ v n)
    · exact ⟨1,one_pos,Eventually.of_forall (by simp)⟩
    · rintro s t h ⟨γ,hγ,ht⟩
      exact ⟨γ,hγ,ht.mono fun _ hn v hv => hn v (h hv)⟩
    · rintro s t ⟨γ,hγ,h⟩ ⟨δ,hδ,g⟩
      refine ⟨min γ δ,lt_min hγ hδ,?_⟩
      filter_upwards [h,g] with n hn gn
      intro v hv law
      rcases hv with hv | hv
      · exact (hn v hv law).weaken law (min_le_left _ _)
      · exact (gn v hv law).weaken law (min_le_right _ _)
    · intro w hw
      obtain ⟨γ,hγ,N,hN⟩ := local_window a ha hk (hs w hw).1 (hs w hw).2
      refine ⟨K ∩ {v | Law v → ∀ n ≥ N, Window a k γ v n},inter_mem_nhdsWithin K hN,γ,hγ,?_⟩
      filter_upwards [eventually_ge_atTop N] with n hn
      exact fun v hv law => hv.2 law n hn
  obtain ⟨γ,hγ,h⟩ := cover
  exact ⟨γ,hγ,h.mono fun n hn v hv => hn v hv (hs v hv).1⟩

end JSS.Moving
