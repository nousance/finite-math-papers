module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Review.LawProperProof.Uniform

/-! The estimate for extra rows, uniformly over the laws with a largest atom
bounded away from one. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper

open Matrix Finset Filter Shannon JSS.Sparse JSS.Moving
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {w : ι → ℝ} {q r K V W : ℕ} [Fact q.Prime] {A : ι → ℤ_[q]} {ε η : ℝ}

theorem continuous_entropy : Continuous (fun v : ι → ℝ => entropy v) := by
  unfold entropy
  apply Continuous.neg
  apply continuous_finsetSum
  intro i _
  exact Real.continuous_mul_log.comp (continuous_apply i)

/-- The bound at one width, for all admissible heights and translations. -/
def Bound (A : ι → ℤ_[q]) (V W r K : ℕ) (ε : ℝ) (v : ι → ℝ) (n : ℕ) : Prop :=
  ∀ m : ℕ, n ≤ m → m ≤ n+K → ∀ U : Matrix (Fin m) (Fin n) ℤ_[q],
    mass v (fun X : Matrix (Fin m) (Fin n) ι => Sided V W r (X.map A + U)) ≤
      Real.exp (-(((r+(m-n) : ℕ):ℝ) * n * (entropy v - ε)))

theorem bound_closed (V W : ℕ) (n : ℕ) : IsClosed {v | Bound A V W r K ε v n} := by
  have h : {v | Bound A V W r K ε v n} = ⋂ m : ℕ, ⋂ _ : n ≤ m, ⋂ _ : m ≤ n+K,
      ⋂ U : Matrix (Fin m) (Fin n) ℤ_[q],
      {v | mass v (fun X : Matrix (Fin m) (Fin n) ι => Sided V W r (X.map A + U)) ≤
        Real.exp (-(((r+(m-n) : ℕ):ℝ) * n * (entropy v - ε)))} := by
    ext v
    simp only [Set.mem_iInter,Set.mem_ofPred_eq,Bound]
  rw [h]
  refine isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun U => ?_
  refine isClosed_le (continuous_mass_event _) (Real.continuous_exp.comp (Continuous.neg ?_))
  exact continuous_const.mul (continuous_entropy.sub continuous_const)

theorem bound_mono {V' W' n : ℕ} {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (hV : V ≤ V') (hW : W ≤ W')
    (h : Bound A V W r K ε v n) : Bound A V' W' r K ε v n := by
  intro m h1 h2 U
  refine le_trans ?_ (h m h1 h2 U)
  unfold mass
  apply sum_le_sum
  intro X _
  have h0 : 0 ≤ weight v X := prod_nonneg fun _ _ => prod_nonneg fun _ _ => hv _
  by_cases hX : Sided V' W' r (X.map A + U)
  · have hX' : Sided V W r (X.map A + U) :=
      ⟨hX.1,fun x hx hk => hW.trans_lt (hX.2.1 x hx hk),fun x hx hk => hV.trans_lt (hX.2.2 x hx hk)⟩
    simp [hX,hX']
  · rw [ite_eq_right hX]
    exact ite_nonneg h0 le_rfl

/-- Replace the entropy at the limiting law by the entropy of the moving law. -/
theorem near_bound (law : Law w) (hε : 0 < ε) {V W : ℕ}
    (h : ∀ᶠ p in moving w, ∀ m : ℕ, p.2 ≤ m → m ≤ p.2+K → ∀ U : Matrix (Fin m) (Fin p.2) ℤ_[q],
      (∑ X : Matrix (Fin m) (Fin p.2) ι, if Sided V W r (X.map A + U) then
        ∏ i, ∏ j, p.1 (X i j) else 0) ≤
      Real.exp (-(((r+(m-p.2) : ℕ):ℝ) * p.2 * (entropy w - ε/2)))) :
    ∃ N : ℕ, ∀ᶠ v in 𝓝 w, Law v → ∀ n ≥ N, Bound A V W r K ε v n := by
  apply law_box (P := fun v n => Bound A V W r K ε v n) (bound_closed V W)
  have hent : ∀ᶠ v in near w, entropy v < entropy w + ε/2 :=
    (continuous_entropy.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const
      (by linarith)
  filter_upwards [h,tendsto_fst.eventually hent] with p hp he
  intro m h1 h2 U
  rw [mass_eq]
  refine (hp m h1 h2 U).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem uniform_extra (ha : Function.Injective (fun i => PadicInt.toZMod (A i)))
    (hε : 0 < ε) (hη : 0 < η) (hr : 0 < r) (K : ℕ) :
    ∃ W N : ℕ, ∀ n ≥ N, ∀ v ∈ laws ι η, Bound A W W r K ε v n := by
  have h : ∃ W N : ℕ, ∀ n ≥ N, ∀ v ∈ laws ι η, Law v → Bound A W W r K ε v n := by
    apply (laws_isCompact ι η).induction_on (p := fun s => ∃ W N : ℕ, ∀ n ≥ N, ∀ v ∈ s,
      Law v → Bound A W W r K ε v n)
    · exact ⟨0,0,by simp⟩
    · rintro s t h ⟨W,N,ht⟩
      exact ⟨W,N,fun n hn v hv => ht n hn v (h hv)⟩
    · rintro s t ⟨W,N,h⟩ ⟨W',N',h'⟩
      refine ⟨max W W',max N N',fun n hn v hv law => ?_⟩
      rcases hv with hv | hv
      · exact bound_mono law.1 (le_max_left _ _) (le_max_left _ _)
          (h n ((le_max_left _ _).trans hn) v hv law)
      · exact bound_mono law.1 (le_max_right _ _) (le_max_right _ _)
          (h' n ((le_max_right _ _).trans hn) v hv law)
    · intro w hw
      obtain ⟨W,hW⟩ := extra_rows (A := A) hw.1 (laws_two hη hw) ha (half_pos hε) hr K
      obtain ⟨N,hN⟩ := near_bound (V := W) hw.1 hε (hW W le_rfl)
      exact ⟨laws ι η ∩ {v | Law v → ∀ n ≥ N, Bound A W W r K ε v n},inter_mem_nhdsWithin _ hN,W,N,
        fun n hn v hv law => hv.2 law n hn⟩
  obtain ⟨W,N,h⟩ := h
  exact ⟨W,N,fun n hn v hv => h n hn v hv hv.1⟩

theorem flat_finite (ι : Type) [Fintype ι] : {w : ι → ℝ | Law w ∧ Flat w}.Finite := by
  apply Set.Finite.of_finite_image (f := fun w : ι → ℝ => (univ.filter fun i => 0 < w i))
    (Set.toFinite _)
  intro w hw v hv h
  have hsupp (i : ι) : 0 < w i ↔ 0 < v i := by
    have := Finset.ext_iff.mp h i
    simpa using this
  have val {u : ι → ℝ} (hu : Law u ∧ Flat u) {i : ι} (hi : 0 < u i) :
      (#(univ.filter fun i => 0 < u i) : ℝ) * u i = 1 := by
    rw [← hu.1.2,← nsmul_eq_mul,← sum_const,sum_filter]
    apply sum_congr rfl
    intro j _
    split
    · rename_i hj
      exact hu.2 i j hi hj
    · rename_i hj
      exact le_antisymm (hu.1.1 j) (not_lt.mp hj)
  funext i
  by_cases hi : 0 < w i
  · have h1 := val hw hi
    have h2 := val hv ((hsupp i).mp hi)
    have h : (univ.filter fun i => 0 < w i) = univ.filter fun i => 0 < v i := h
    rw [h] at h1
    have : (#(univ.filter fun i => 0 < v i) : ℝ) ≠ 0 := fun e => by rw [e,zero_mul] at h2; exact zero_ne_one h2
    exact mul_left_cancel₀ this (h1.trans h2.symm)
  · have hi' := mt (hsupp i).mpr hi
    exact (le_antisymm (not_lt.mp hi) (hw.1.1 i)).trans (le_antisymm (not_lt.mp hi') (hv.1.1 i)).symm

theorem flat_extra (ha : Function.Injective (fun i => PadicInt.toZMod (A i)))
    (hε : 0 < ε) (hη : 0 < η) (hr : 0 < r) (K : ℕ) :
    ∃ O : Set (ι → ℝ), IsOpen O ∧ (∀ v ∈ laws ι η, Flat v → v ∈ O) ∧
      ∃ W N : ℕ, ∀ n ≥ N, ∀ v ∈ laws ι η ∩ O, Bound A 0 W r K ε v n := by
  let S := {w : ι → ℝ | w ∈ laws ι η ∧ Flat w}
  have hS : S.Finite := (flat_finite ι).subset fun w hw => ⟨hw.1.1,hw.2⟩
  have loc : ∀ w : S, ∃ W N : ℕ, ∃ O : Set (ι → ℝ), IsOpen O ∧ w.val ∈ O ∧
      ∀ v ∈ O, Law v → ∀ n ≥ N, Bound A 0 W r K ε v n := by
    intro w
    obtain ⟨W,hW⟩ := extra_rows_flat (A := A) w.property.1.1 (laws_two hη w.property.1) w.property.2
      ha (half_pos hε) hr K
    obtain ⟨N,hN⟩ := near_bound (V := 0) w.property.1.1 hε (hW W le_rfl)
    obtain ⟨O,hO,hOo,hw⟩ := mem_nhds_iff.mp hN
    exact ⟨W,N,O,hOo,hw,fun v hv => hO hv⟩
  choose W N O hO hw hb using loc
  let := hS.fintype
  refine ⟨⋃ w : S, O w,isOpen_iUnion hO,fun v hv hf => Set.mem_iUnion.mpr ⟨⟨v,hv,hf⟩,hw _⟩,
    ∑ w : S, W w,∑ w : S, N w,?_⟩
  rintro n hn v ⟨hv,hvO⟩
  obtain ⟨w,hvw⟩ := Set.mem_iUnion.mp hvO
  exact bound_mono hv.1.1 le_rfl (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ w))
    (hb w v hvw hv.1 n ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ w)).trans hn))

end JSS.Proper
