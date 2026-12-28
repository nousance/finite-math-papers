module

public import Review.SymmGridProof.Complex
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

@[expose] public section

/-! # Independent strict upper entries with bounded atoms -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmGrid
open Finset Matrix FiniteMath.SymmCount MeasureTheory ProbabilityTheory
open scoped Classical

theorem pairs_card (n : ℕ) : (((univ : Finset (Fin n × Fin n)).filter fun e => e.1 < e.2).card : ℝ) = n*(n-1)/2 := by
  have h : ((univ : Finset (Fin n × Fin n)).filter fun e => e.1 < e.2).card = n.choose 2 := by
    have h1 : (univ.filter fun z : Sym2 (Fin n) => ¬ z.IsDiag).card = n.choose 2 := by
      have := Sym2.card_subtype_not_diag (α := Fin n)
      rw [Fintype.card_fin] at this
      rw [← this, Fintype.card_subtype]
    rw [← h1]
    refine card_bij (fun e _ => s(e.1, e.2)) ?_ ?_ ?_
    · intro e he
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [Sym2.mk_isDiag_iff]; exact (mem_filter.1 he).2.ne
    · rintro ⟨i, j⟩ h1 ⟨i', j'⟩ h2 h
      have h1 := (mem_filter.1 h1).2
      have h2 := (mem_filter.1 h2).2
      rcases Sym2.eq_iff.1 h with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Prod.ext e1 e2
      · simp only at e1 e2 h1 h2
        rw [e1, e2] at h1; exact absurd h1 h2.not_gt
    · intro z hz
      induction z with
      | _ i j =>
        have hz := (mem_filter.1 hz).2
        rw [Sym2.mk_isDiag_iff] at hz
        rcases lt_or_gt_of_ne hz with h | h
        · exact ⟨(i, j), mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩
        · exact ⟨(j, i), mem_filter.2 ⟨mem_univ _, h⟩, Sym2.eq_swap⟩
  rw [h, Nat.cast_choose_two]

theorem independent_entries (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) (P : Finset ℂ) (q₁ q₂ : ℝ)
    (h₁ : 0 < q₁) (h₂ : q₂ < 1) :
    ∃ K : ℝ, ∀ q : ℝ, q₁ ≤ q → q ≤ q₂ → ∀ ε : ℂ, ε = 1 ∨ ε = -1 → ∀ (n t : ℕ) (D : Fin n → Finset ℂ),
      (∀ i, D i ⊆ insert 0 P) → 2 ≤ t → t ≤ n →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Matrix (Fin n) (Fin n) ℂ),
      (∀ ω, X ω ∈ Admissible ε (fun _ _ => P) D) →
      (∀ i j, i < j → Measurable fun ω => X ω i j) →
      iIndepFun (fun (e : {e : Fin n × Fin n // e.1 < e.2}) ω => X ω e.1.1 e.1.2) μ →
      (∀ i j, i < j → ∀ x, μ.real {ω | X ω i j = x} ≤ q) →
      μ.real {ω | (X ω).rank ≤ t} ≤ q^((n:ℝ)*(n-1)/2 - lead n t - K*((n:ℝ)*t*omega t)) := by
  by_cases h12 : q₁ ≤ q₂
  swap
  · exact ⟨0, fun q h h' => absurd (h.trans h') h12⟩
  have q20 : 0 < q₂ := h₁.trans_le h12
  obtain ⟨K, hK⟩ := weighted_upper p Cf hFR P (1/q₂) (1/q₁) (by rw [lt_div_iff₀ q20]; linarith)
  refine ⟨K, fun q hq hq' ε hε n t D hD ht htn Ω _ μ _ X hX hm hi hat => ?_⟩
  have q0 : 0 < q := h₁.trans_le hq
  let w : Fin n → Fin n → ℂ → ℝ := fun i j x => μ.real {ω | X ω i j = x} / q
  have ms : ∀ i j, i < j → ∀ x, MeasurableSet {ω | X ω i j = x} := fun i j h x =>
    hm i j h (measurableSet_singleton x)
  have hw : ∀ i j, i < j → (∀ x ∈ P, 0 ≤ w i j x ∧ w i j x ≤ 1) ∧ ∑ x ∈ P, w i j x ≤ 1/q := by
    intro i j h
    refine ⟨fun x _ => ⟨div_nonneg measureReal_nonneg q0.le, (div_le_one q0).2 (hat i j h x)⟩, ?_⟩
    rw [← sum_div]
    gcongr
    have dis : Set.PairwiseDisjoint (P : Set ℂ) fun x => {ω | X ω i j = x} := by
      intro x _ y _ hxy
      refine Set.disjoint_left.2 fun ω h1 h2 => hxy ?_
      have h1 : X ω i j = x := h1
      have h2 : X ω i j = y := h2
      exact h1.symm.trans h2
    have e := measureReal_biUnion_finset (μ := μ) dis (fun x _ => ms i j h x) (fun x _ => measure_ne_top _ _)
    rw [← e]
    exact measureReal_le_one
  obtain ⟨fin, main, -⟩ := hK (1/q) (by gcongr) (by gcongr) ε hε n t w D hw hD htn
  have main := main ht
  rw [finsum_mem_eq_finite_toFinset_sum _ fin] at main
  set N := ((univ : Finset (Fin n × Fin n)).filter fun e => e.1 < e.2).card with hN
  let E : Matrix (Fin n) (Fin n) ℂ → Set Ω := fun M =>
    ⋂ e : {e : Fin n × Fin n // e.1 < e.2}, (fun ω => X ω e.1.1 e.1.2) ⁻¹' {M e.1.1 e.1.2}
  have pE : ∀ M, μ.real (E M) = q^N * weight w M := by
    intro M
    have h := hi.meas_iInter (s := fun e => (fun ω => X ω e.1.1 e.1.2) ⁻¹' {M e.1.1 e.1.2})
      fun e => ⟨_, measurableSet_singleton _, rfl⟩
    have h' : μ.real (E M) = ∏ e : {e : Fin n × Fin n // e.1 < e.2}, μ.real ((fun ω => X ω e.1.1 e.1.2) ⁻¹' {M e.1.1 e.1.2}) := by
      unfold Measure.real
      rw [h, ENNReal.toReal_prod]
    rw [h', weight, hN, ← prod_const, ← prod_mul_distrib]
    rw [← prod_subtype ((univ : Finset (Fin n × Fin n)).filter fun e => e.1 < e.2) (fun e => by simp)
      (fun e => μ.real ((fun ω => X ω e.1 e.2) ⁻¹' {M e.1 e.2}))]
    refine prod_congr rfl fun e _ => ?_
    change _ = q * (μ.real {ω | X ω e.1 e.2 = M e.1 e.2} / q)
    rw [mul_div_cancel₀ _ q0.ne']; rfl
  have cov : {ω | (X ω).rank ≤ t} ⊆ ⋃ M ∈ fin.toFinset, E M := by
    intro ω hω
    refine Set.mem_iUnion₂.2 ⟨X ω, (Set.Finite.mem_toFinset _).2 ⟨hX ω, hω⟩, ?_⟩
    exact Set.mem_iInter.2 fun e => rfl
  calc μ.real {ω | (X ω).rank ≤ t} ≤ μ.real (⋃ M ∈ fin.toFinset, E M) := measureReal_mono cov (measure_ne_top _ _)
    _ ≤ ∑ M ∈ fin.toFinset, μ.real (E M) := measureReal_biUnion_finset_le _ _
    _ = q^N * ∑ M ∈ fin.toFinset, weight w M := by rw [mul_sum]; exact sum_congr rfl fun M _ => pE M
    _ ≤ q^N * (1/q)^(lead n t + K*((n:ℝ)*t*omega t)) := by gcongr
    _ = _ := by
      rw [one_div, Real.inv_rpow q0.le, ← Real.rpow_neg q0.le, ← Real.rpow_natCast, ← Real.rpow_add q0, hN, pairs_card]
      congr 1; ring

end FiniteMath.SymmGrid
