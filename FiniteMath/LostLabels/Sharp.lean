module

public import FiniteMath.LostLabels.Upper
public import FiniteMath.LostLabels.Curve
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Smaller groups are not enough

Alternating weights on points of the curve give two mixtures with the same reports.
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace LostLabels

variable {ι κ : Type*} [Fintype ι]
set_option linter.unusedSectionVars false

/-- Terms at even and odd places. -/
theorem split_sum (f : ℕ → ℝ) {l h : ℕ} (hl : l = h ∨ l = h+1) :
    ∑ i ∈ range (l+h), (-1)^i * f i = ∑ i ∈ range l, f (2*i) - ∑ i ∈ range h, f (2*i+1) := by
  have e : ∑ i ∈ range (2*h), (-1)^i * f i =
      ∑ i ∈ range h, f (2*i) - ∑ i ∈ range h, f (2*i+1) := by
    clear hl
    induction h with
    | zero => simp
    | succ h ih =>
      rw [show 2*(h+1) = 2*h+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ, pow_succ, pow_mul]
      norm_num
      ring
  rcases hl with rfl | rfl
  · rw [← e, two_mul]
  · rw [show h+1+h = 2*h+1 by omega, Finset.sum_range_succ, e, Finset.sum_range_succ, pow_mul]
    norm_num
    ring

theorem collision (c : ι → κ) (hι : 2 ≤ Fintype.card ι) (n h l : ℕ) (hh : 0 < h)
    (hl : l = h ∨ l = h+1) (hn : n < largest c * (h+l-1)) :
    ∃ (p : Fin l → ι → ℝ) (q : Fin h → ι → ℝ) (v : Fin l → ℝ) (w : Fin h → ℝ),
      (∀ i, p i ∈ simplex ι) ∧ (∀ i, q i ∈ simplex ι) ∧
      (∀ i j, sameType c (p i) (p j) → i = j) ∧ (∀ i j, sameType c (q i) (q j) → i = j) ∧
      (∀ i j, ¬ sameType c (p i) (q j)) ∧
      (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧ ∑ i, v i = 1 ∧ ∑ i, w i = 1 ∧
      ∀ m ≤ n, ∀ x : Fin m → ι,
        ∑ i, v i * chance c x (p i) = ∑ i, w i * chance c x (q i) := by
  obtain ⟨hb, P, x, hx, hP, hd, poly⟩ := curve_exists c hι
  obtain ⟨m, hm, cancel⟩ := alternating hx (l+h)
  have balance (g : Polynomial ℝ) (hg : g.natDegree < l+h-1) :
      ∑ i ∈ range l, m (2*i) * g.eval (x (2*i)) =
      ∑ i ∈ range h, m (2*i+1) * g.eval (x (2*i+1)) := by
    have := cancel g hg
    simp only [mul_assoc] at this
    rw [split_sum (fun i => m i * g.eval (x i)) hl] at this
    exact sub_eq_zero.mp this
  let S := ∑ i ∈ range h, m (2*i+1)
  have total : ∑ i ∈ range l, m (2*i) = S := by
    simpa using balance 1 (by rw [Polynomial.natDegree_one]; omega)
  have posS : 0 < S := by
    refine Finset.sum_pos (fun i hi => hm _ ?_) (Finset.nonempty_range_iff.mpr hh.ne')
    rw [Finset.mem_range] at hi
    omega
  refine ⟨fun i => P (2*i), fun i => P (2*i+1), fun i => m (2*i)/S, fun i => m (2*i+1)/S,
    fun i => hP _, fun i => hP _, fun i j e => ?_, fun i j e => ?_, fun i j e => ?_,
    fun i => div_pos (hm _ (by omega)) posS, fun i => div_pos (hm _ (by omega)) posS, ?_, ?_, ?_⟩
  · have := hd _ _ e
    exact Fin.ext (by omega)
  · have := hd _ _ e
    exact Fin.ext (by omega)
  · have := hd _ _ e
    omega
  · rw [Fin.sum_univ_eq_sum_range (fun i => m (2*i)/S) l, ← Finset.sum_div, total,
      div_self posS.ne']
  · rw [Fin.sum_univ_eq_sum_range (fun i => m (2*i+1)/S) h, ← Finset.sum_div]
    exact div_self posS.ne'
  · intro k hk y
    obtain ⟨g, hg, eg⟩ := poly k y
    have small : g.natDegree < l+h-1 := by
      refine hg.trans_lt ((Nat.div_lt_iff_lt_mul hb).mpr (hk.trans_lt ?_))
      rw [mul_comm, Nat.add_comm l h]
      exact hn
    have e := balance g small
    simp only [← eg] at e
    rw [Fin.sum_univ_eq_sum_range (fun i => m (2*i)/S * chance c y (P (2*i))) l,
      Fin.sum_univ_eq_sum_range (fun i => m (2*i+1)/S * chance c y (P (2*i+1))) h]
    simp only [chance_eq]
    have t (i : ℕ) : m i/S * ((size c y : ℝ)/Fintype.card (renamings c) * average c y (P i)) =
        (size c y : ℝ)/Fintype.card (renamings c)/S * (m i * average c y (P i)) := by ring
    simp only [t, ← Finset.mul_sum, e]

/-- The finite mixture with weights v at the points p. -/
def mix {l : ℕ} (v : Fin l → ℝ) (p : Fin l → ι → ℝ) : Measure (ι → ℝ) :=
  ∑ i, ENNReal.ofReal (v i) • Measure.dirac (p i)

theorem mix_apply {l : ℕ} (v : Fin l → ℝ) (p : Fin l → ι → ℝ) (A : Set (ι → ℝ)) :
    mix v p A = ∑ i, ENNReal.ofReal (v i) * A.indicator 1 (p i) := by
  simp [mix]

theorem mix_ae {l : ℕ} (v : Fin l → ℝ) (p : Fin l → ι → ℝ) {Q : (ι → ℝ) → Prop}
    (h : ∀ i, Q (p i)) : ∀ᵐ r ∂mix v p, Q r := by
  rw [ae_iff, mix_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [h i]

theorem mix_mixture {l : ℕ} {v : Fin l → ℝ} {p : Fin l → ι → ℝ} (hv : ∀ i, 0 < v i)
    (tv : ∑ i, v i = 1) (hp : ∀ i, p i ∈ simplex ι) : isMixture (mix v p) := by
  refine ⟨⟨?_⟩, mix_ae v p hp⟩
  rw [mix_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hv i).le), tv, ENNReal.ofReal_one]

theorem mix_atMost (c : ι → κ) {l : ℕ} (v : Fin l → ℝ) (p : Fin l → ι → ℝ) :
    atMost c l (mix v p) :=
  ⟨univ.image p, Finset.card_image_le.trans (by simp),
    mix_ae v p fun i => ⟨p i, Finset.mem_image_of_mem p (Finset.mem_univ i), sameType_refl c _⟩⟩

theorem mix_report (c : ι → κ) {l : ℕ} {v : Fin l → ℝ} (p : Fin l → ι → ℝ) (hv : ∀ i, 0 < v i)
    {n : ℕ} (x : Fin n → ι) : report c (mix v p) x = ∑ i, v i * chance c x (p i) := by
  unfold report mix
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hv i).le, smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem mix_differs {c : ι → κ} {l h : ℕ} {v : Fin l → ℝ} {w : Fin h → ℝ} {p : Fin l → ι → ℝ}
    {q : Fin h → ι → ℝ} (hh : 0 < h) (hw : ∀ i, 0 < w i) (d : ∀ i j, ¬ sameType c (p i) (q j)) :
    ¬ sameMixture c (mix w q) (mix v p) := by
  intro same
  have e := same {r | sameType c (q ⟨0, hh⟩) r} (orbit_measurable c _)
    (fun a b hab ha => sameType_trans ha hab)
  have z : mix v p {r | sameType c (q ⟨0, hh⟩) r} = 0 := by
    rw [mix_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : p i ∉ {r | sameType c (q ⟨0, hh⟩) r} := fun k => d i _ (sameType_symm k)
    simp [Set.indicator_of_notMem this]
  rw [z, mix_apply, Finset.sum_eq_zero_iff] at e
  have k := e ⟨0, hh⟩ (Finset.mem_univ _)
  have : q ⟨0, hh⟩ ∈ {r | sameType c (q ⟨0, hh⟩) r} := sameType_refl c _
  rw [Set.indicator_of_mem this, Pi.one_apply, mul_one, ENNReal.ofReal_eq_zero] at k
  exact absurd (hw ⟨0, hh⟩) (not_lt.mpr k)

theorem bounded_iff (c : ι → κ) (hι : 2 ≤ Fintype.card ι) (n h : ℕ) (hh : 0 < h) :
    (∀ μ ν : Measure (ι → ℝ), isMixture μ → isMixture ν → atMost c h μ → atMost c h ν →
      (∀ x : Fin n → ι, report c μ x = report c ν x) → sameMixture c μ ν) ↔
    largest c * (2*h-1) ≤ n := by
  constructor
  · intro H
    by_contra! hn
    obtain ⟨p, q, v, w, hp, hq, _, _, d, hv, hw, tv, tw, e⟩ :=
      collision c hι n h h hh (Or.inl rfl) (by rwa [← two_mul])
    refine mix_differs hh hw d (H _ _ (mix_mixture hw tw hq) (mix_mixture hv tv hp)
      (mix_atMost c w q) (mix_atMost c v p) fun x => ?_)
    rw [mix_report c q hw, mix_report c p hv]
    exact (e n le_rfl x).symm
  · intro hn μ ν hμ hν aμ aν e
    exact bounded_upper hh hn hμ hν aμ aν e

theorem any_iff (c : ι → κ) (hι : 2 ≤ Fintype.card ι) (n h : ℕ) (hh : 0 < h) :
    (∀ μ ν : Measure (ι → ℝ), isMixture μ → isMixture ν → atMost c h μ →
      (∀ x : Fin n → ι, report c μ x = report c ν x) → sameMixture c μ ν) ↔
    largest c * (2*h) ≤ n := by
  constructor
  · intro H
    by_contra! hn
    obtain ⟨p, q, v, w, hp, hq, _, _, d, hv, hw, tv, tw, e⟩ :=
      collision c hι n h (h+1) hh (Or.inr rfl) (by
        rwa [show h+(h+1)-1 = 2*h by omega])
    refine mix_differs hh hw d (H _ _ (mix_mixture hw tw hq) (mix_mixture hv tv hp)
      (mix_atMost c w q) fun x => ?_)
    rw [mix_report c q hw, mix_report c p hv]
    exact (e n le_rfl x).symm
  · intro hn μ ν hμ hν aμ e
    exact any_upper hh hn hμ hν aμ e

end LostLabels
