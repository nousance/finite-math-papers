module

public import Review.LawProperProof.Expansion

/-! One saving and one cutoff for all laws with a largest atom bounded away
from one. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper

open Matrix Finset Filter Shannon JSS.Sparse JSS.Moving
open scoped Classical Topology

variable {m n k : ℕ} {ι : Type} [Fintype ι] {w : ι → ℝ} {F : Type*} [Field F] {a : ι → F}

def laws (ι : Type) [Fintype ι] (η : ℝ) : Set (ι → ℝ) := {w | Law w ∧ ∀ i, w i ≤ 1 - η}

theorem laws_isCompact (ι : Type) [Fintype ι] (η : ℝ) : IsCompact (laws ι η) := by
  have h : laws ι η = {w : ι → ℝ | Law w} ∩ {w | ∀ i, w i ≤ 1 - η} := rfl
  rw [h]
  refine (laws_compact ι).inter_right ?_
  have : {w : ι → ℝ | ∀ i, w i ≤ 1 - η} = ⋂ i, {w : ι → ℝ | w i ≤ 1 - η} := by ext; simp
  rw [this]
  exact isClosed_iInter fun i => isClosed_le (continuous_apply i) continuous_const

theorem laws_two {η : ℝ} (hη : 0 < η) (hw : w ∈ laws ι η) : Two w := by
  obtain ⟨i,hi⟩ := hw.1.has_pos
  by_contra hn
  have e : ∑ j, w j = w i := by
    apply sum_eq_single_of_mem i (mem_univ _)
    intro j _ hj
    exact le_antisymm (le_of_not_gt (fun h => hn ⟨j,i,hj,h,hi⟩)) (hw.1.1 j)
  have := hw.2 i
  rw [← e,hw.1.2] at this
  linarith

theorem continuous_mass_event {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (E : Matrix I J ι → Prop) : Continuous (fun v => mass v E) := by
  unfold mass weight
  apply continuous_finsetSum
  intro X _
  by_cases h : E X <;> simp only [h,ite_true,ite_false] <;> fun_prop

theorem continuous_spread {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (N : Matrix I J ι → ℝ) (E : Matrix I J ι → Prop) :
    Continuous (fun v : ι → ℝ => spread (weight v) N E) := by
  unfold spread weight
  fun_prop

theorem good_closed (a : ι → F) (k n : ℕ) {e : (ι → ℝ) → ℝ} (he : Continuous e) :
    IsClosed {v | Good a v k n (e v)} := by
  have h : {v | Good a v k n (e v)} =
      (⋂ m : Fin n, {v | spread (weight v) (rowTally a k)
        (fun X : Matrix (Fin m) (Fin n) ι => (X.map a).rank + k ≤ m) ≤ e v}) ∩
      (⋂ m : Fin n, {v | spread (weight v) (rowTally a k)
        (fun X : Matrix (Fin m) (Fin n) ι => (X.map a).rank + k = m) ≤ e v}) ∩
      ({v | spread (weight v) (bothTally a k)
        (fun X : Matrix (Fin n) (Fin n) ι => (X.map a).rank + k ≤ n ∧ Minor (n-k) (X.map a)) ≤ e v} ∩
        {v | spread (weight v) (bothTally a k)
        (fun X : Matrix (Fin n) (Fin n) ι => (X.map a).rank + k = n ∧ Minor (n-k) (X.map a)) ≤ e v}) := by
    ext v
    simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨fun m => h.1 m m.isLt,fun m => h.2 m m.isLt⟩,h.3,h.4⟩,
      fun h => ⟨fun m hm => h.1.1 ⟨m,hm⟩,fun m hm => h.1.2 ⟨m,hm⟩,h.2.1,h.2.2⟩⟩
  rw [h]
  refine ((isClosed_iInter fun m => ?_).inter (isClosed_iInter fun m => ?_)).inter
    (IsClosed.inter ?_ ?_)
  all_goals exact isClosed_le (continuous_spread _ _) he

theorem Good.mono {v : ι → ℝ} {e e' : ℝ} (h : Good a v k n e) (le : e ≤ e') : Good a v k n e' :=
  ⟨fun m hm => (h.1 m hm).trans le,fun m hm => (h.2 m hm).trans le,h.3.trans le,h.4.trans le⟩

variable [Algebra ℚ F]

theorem local_good (a : ι → F) (ha : Function.Injective a) (hk : 0 < k) (law : Law w) (two : Two w) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ, ∀ᶠ v in 𝓝 w, Law v → ∀ n ≥ N,
      Good a v k n (Exact.base a v k ^ n * Real.exp (-γ * n)) := by
  obtain ⟨B,hB,hBM,err⟩ := local_expansion (a := a) (k := k) law two ha hk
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
  refine ⟨γ,hγ,law_box (P := fun v n => Good a v k n (Exact.base a v k ^ n * Real.exp (-γ * n)))
    (fun n => good_closed a k n (((continuous_base a k).pow n).mul continuous_const)) ?_⟩
  filter_upwards [err,tendsto_fst.eventually win] with p he hg
  apply he.mono
  rw [mul_comm (-γ),Real.exp_natCast_mul,←mul_pow]
  exact pow_le_pow_left₀ hB.le hg.le p.2

theorem uniform_good (a : ι → F) (ha : Function.Injective a) (hk : 0 < k) {η : ℝ} (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop, ∀ v ∈ laws ι η,
      Good a v k n (Exact.base a v k ^ n * Real.exp (-γ * n)) := by
  let K := laws ι η
  have cover : ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop, ∀ v ∈ K, Law v →
      Good a v k n (Exact.base a v k ^ n * Real.exp (-γ * n)) := by
    apply (laws_isCompact ι η).induction_on (p := fun s => ∃ γ : ℝ, 0 < γ ∧
      ∀ᶠ n : ℕ in atTop, ∀ v ∈ s, Law v → Good a v k n (Exact.base a v k ^ n * Real.exp (-γ * n)))
    · exact ⟨1,one_pos,Eventually.of_forall (by simp)⟩
    · rintro s t h ⟨γ,hγ,ht⟩
      exact ⟨γ,hγ,ht.mono fun _ hn v hv => hn v (h hv)⟩
    · rintro s t ⟨γ,hγ,h⟩ ⟨δ,hδ,g⟩
      refine ⟨min γ δ,lt_min hγ hδ,?_⟩
      have weaken {v : ι → ℝ} {n : ℕ} {γ δ : ℝ} (law : Law v) (le : δ ≤ γ)
          (h : Good a v k n (Exact.base a v k ^ n * Real.exp (-γ * n))) :
          Good a v k n (Exact.base a v k ^ n * Real.exp (-δ * n)) :=
        h.mono (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg le) (Nat.cast_nonneg _)))
          (pow_nonneg (law.base_pos a _).le _))
      filter_upwards [h,g] with n hn gn
      intro v hv law
      rcases hv with hv | hv
      · exact weaken law (min_le_left _ _) (hn v hv law)
      · exact weaken law (min_le_right _ _) (gn v hv law)
    · intro w hw
      obtain ⟨γ,hγ,N,hN⟩ := local_good a ha hk hw.1 (laws_two hη hw)
      refine ⟨K ∩ {v | Law v → ∀ n ≥ N, Good a v k n (Exact.base a v k ^ n * Real.exp (-γ * n))},
        inter_mem_nhdsWithin K hN,γ,hγ,?_⟩
      filter_upwards [eventually_ge_atTop N] with n hn
      exact fun v hv law => hv.2 law n hn
  obtain ⟨γ,hγ,h⟩ := cover
  exact ⟨γ,hγ,h.mono fun n hn v hv => hn v hv hv.1⟩

end JSS.Proper
