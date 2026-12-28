module

public import Review.LawSquareProof.Rate
public import Review.LawProperProof.Sampling

/-! Compactness and passage to both unrestricted square events. We
control the mean absolute error of the label count, retaining the extra
information needed for conditional sampling. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper.SquareProof

open Matrix Finset Filter JSS.Sparse JSS.Moving
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {w : ι → ℝ} {F : Type*} [Field F] {a : ι → F} {k n : ℕ}

def Error (a : ι → F) (k : ℕ) (γ : ℝ) (v : ι → ℝ) (n : ℕ) : Prop :=
  mass v (outside (n := n) a k) ≤ Exact.base a v k ^ n * Real.exp (-γ * n)

theorem Error.weaken {δ γ : ℝ} (law : Law w) (le : δ ≤ γ)
    (h : Error a k γ w n) : Error a k δ w n :=
  le_trans h (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg le) (Nat.cast_nonneg _))) (pow_nonneg (law.base_pos a _).le _))

theorem local_error (h : Gap a k w) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ, ∀ᶠ v in 𝓝 w, Law v → ∀ n ≥ N, Error a k γ v n := by
  obtain ⟨B,hB,hBM,err⟩ := h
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
  refine ⟨γ,hγ,law_box (P := Error a k γ) (fun n => isClosed_le
    (continuous_mass_event _) (((continuous_base a k).pow n).mul continuous_const)) ?_⟩
  filter_upwards [err,tendsto_fst.eventually win] with p he hg
  refine he.trans ?_
  rw [mul_comm (-γ),Real.exp_natCast_mul,← mul_pow]
  exact pow_le_pow_left₀ hB.le hg.le p.2

variable [Algebra ℚ F]

theorem uniform_error (ha : Function.Injective a) (hk : 0 < k) {η : ℝ}
    (hflat : ∀ v ∈ laws ι η, Flat v → Gap a k v) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop, ∀ v ∈ laws ι η, Error a k γ v n := by
  let K := laws ι η
  have cover : ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop, ∀ v ∈ K, Law v → Error a k γ v n := by
    apply (laws_isCompact ι η).induction_on (p := fun s => ∃ γ : ℝ, 0 < γ ∧
      ∀ᶠ n : ℕ in atTop, ∀ v ∈ s, Law v → Error a k γ v n)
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
      have hg : Gap a k w := by
        by_cases f : Flat w
        · exact hflat _ hw f
        · exact gap_unequal ha hk hw.1 f
      obtain ⟨γ,hγ,N,hN⟩ := local_error hg
      refine ⟨K ∩ {v | Law v → ∀ n ≥ N, Error a k γ v n},inter_mem_nhdsWithin K hN,γ,hγ,?_⟩
      filter_upwards [eventually_ge_atTop N] with n hn
      exact fun v hv law => hv.2 law n hn
  obtain ⟨γ,hγ,h⟩ := cover
  exact ⟨γ,hγ,h.mono fun n hn v hv => hn v hv hv.1⟩

theorem spread_full (hw : ∀ i, 0 ≤ w i)
    (E : Matrix (Fin n) (Fin n) ι → Prop) (hE : ∀ X, E X → (X.map a).rank + k ≤ n) :
    spread (weight w) (bothTally a k) E ≤
    spread (weight w) (bothTally a k) (fun X => E X ∧ Minor (n-k) (X.map a)) +
      mass w (outside (n := n) a k) := by
  unfold spread mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro X _
  have hwX := weight_nonneg hw X
  by_cases e : E X
  · by_cases h : Minor (n-k) (X.map a)
    · simp [e,h,outside]
    · simp only [e,h,outside,hE X e,not_false_eq_true,and_self,true_and,ite_true,ite_false,sub_zero]
      have b := mul_le_mul_of_nonneg_left (abs_sub_le (bothTally a k X) 0 1) hwX
      simpa [mul_add] using b
  · simp only [e,false_and,ite_false]
    exact le_add_of_nonneg_right (ite_nonneg hwX le_rfl)

def Both (a : ι → F) (v : ι → ℝ) (k n : ℕ) (e : ℝ) : Prop :=
  spread (weight v) (bothTally a k)
    (fun X : Matrix (Fin n) (Fin n) ι => (X.map a).rank + k ≤ n) ≤ e ∧
  spread (weight v) (bothTally a k)
    (fun X : Matrix (Fin n) (Fin n) ι => (X.map a).rank + k = n) ≤ e

theorem uniform_of_flat (ha : Function.Injective a) (hk : 0 < k) {η : ℝ} (hη : 0 < η)
    (hflat : ∀ v ∈ laws ι η, Flat v → Gap a k v) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop, ∀ v ∈ laws ι η,
      Both a v k n (2 * (Exact.base a v k ^ n * Real.exp (-γ * n))) := by
  obtain ⟨γ,hγ,h⟩ := uniform_good a ha hk hη
  obtain ⟨δ,hδ,g⟩ := uniform_error ha hk hflat
  refine ⟨min γ δ,lt_min hγ hδ,?_⟩
  filter_upwards [h,g] with n hn gn
  intro v hv
  have herr := (gn v hv).weaken hv.1 (min_le_right γ δ)
  have hb := (hn v hv).mono (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left γ δ)) (Nat.cast_nonneg n)))
    (pow_nonneg (hv.1.base_pos a _).le _))
  rw [two_mul]
  exact ⟨(spread_full hv.1.1 _ (fun _ h => h)).trans (add_le_add hb.square_tail herr),
    (spread_full hv.1.1 _ (fun _ h => h.le)).trans (add_le_add hb.square_exact herr)⟩

theorem uniform_many (ha : Function.Injective a) (hk : 2 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop, ∀ v ∈ laws ι η,
      Both a v k n (2 * (Exact.base a v k ^ n * Real.exp (-γ * n))) :=
  uniform_of_flat ha (by omega) hη (fun _ hv => gap_many ha hk hv.1 (laws_two hη hv))

end JSS.Proper.SquareProof
