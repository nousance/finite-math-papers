module

public import Review.BlocksLinearProof.Tied
public import FiniteMath.ChangingBlocks.Pairs
public import Mathlib.Algebra.MvPolynomial.Funext

set_option linter.unusedSectionVars false
@[expose] public section

/-! # From d(m, b) trials on some labelled difference is hidden -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace ChangingBlocks

variable {ι : Type*} [Fintype ι]

/-- The sign of a permutation as a real number. -/
def sg (σ : Equiv.Perm ι) : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ)

theorem sg_swap (σ : Equiv.Perm ι) {k l : ι} (h : k ≠ l) : sg (σ * Equiv.swap k l) = -sg σ := by
  unfold sg
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h]
  push_cast; ring

/-- Colours with the sizes in the definition of the bound, and places within the colours. -/
theorem exists_places (b : ℕ) (hb : 2 ≤ b) :
    ∃ (f : ι → Fin (b-1)) (a : ι → ℕ), (∀ i j, f i = f j → a i = a j → i = j) ∧
      ∑ i, a i = degree (Fintype.card ι) b := by
  let size : Fin (b-1) → ℕ := fun j => (Fintype.card ι + j)/(b-1)
  have h : ∑ j, size j = Fintype.card ι := by
    rw [← Finset.sum_range fun j => (Fintype.card ι + j)/(b-1)]
    exact sum_parts _ (by omega)
  let e : ι ≃ Σ j, Fin (size j) := Fintype.equivOfCardEq (by simp [h])
  refine ⟨fun i => (e i).1, fun i => (e i).2.1, fun i j h1 h2 => ?_, ?_⟩
  · refine e.injective (Sigma.ext h1 ?_)
    exact (Fin.heq_ext_iff (congrArg size h1)).mpr h2
  · rw [e.sum_comp fun z => (z.2 : ℕ), Fintype.sum_sigma]
    unfold degree
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_range fun k => k, Finset.sum_range_id, Nat.choose_two_right]

/-- The permutations that keep the colours. -/
def keeping {c : ℕ} (f : ι → Fin c) : Finset (Equiv.Perm ι) := univ.filter fun σ => ∀ i, f (σ i) = f i

/-- The alternating sum of the renamed monomials is not zero at some type. -/
theorem alternating_ne {c : ℕ} (f : ι → Fin c) (a : ι → ℕ) [Nonempty ι]
    (inj : ∀ i j, f i = f j → a i = a j → i = j) :
    ∃ p ∈ simplex ι, ∑ σ ∈ keeping f, sg σ * mon a (fun i => p (σ i)) ≠ 0 := by
  by_contra no
  push Not at no
  let P : MvPolynomial ι ℝ := ∑ σ ∈ keeping f,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => a (σ.symm i)) (sg σ)
  have ev : ∀ p, MvPolynomial.eval p P = ∑ σ ∈ keeping f, sg σ * mon a (fun i => p (σ i)) := by
    intro p
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    congr 1
    unfold mon
    rw [← Equiv.prod_comp σ]
    exact Finset.prod_congr rfl fun i _ => by simp
  have P0 : P = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.Ioi (0:ℝ)) (fun _ => Set.Ioi_infinite 0) fun p hp => ?_
    rw [map_zero, ev]
    have pos : ∀ i, 0 < p i := fun i => hp i (Set.mem_univ i)
    set s := ∑ i, p i with hs
    have s0 : 0 < s := Finset.sum_pos (fun i _ => pos i) univ_nonempty
    have := no (fun i => p i / s) ⟨fun i => (div_pos (pos i) s0).le, by
      rw [← Finset.sum_div, div_self s0.ne']⟩
    have scale : ∀ σ : Equiv.Perm ι, mon a (fun i => p (σ i)) =
        s ^ (∑ i, a i) * mon a (fun i => p (σ i) / s) := by
      intro σ
      unfold mon
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [← mul_pow, mul_div_cancel₀ _ s0.ne']
    simp only [scale, mul_left_comm (sg _)]
    rw [← Finset.mul_sum, this, mul_zero]
  have coeff : P.coeff (Finsupp.equivFunOnFinite.symm a) = 1 := by
    have id : (1 : Equiv.Perm ι) ∈ keeping f := by simp [keeping]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem _ id]
    · rw [MvPolynomial.coeff_monomial, ite_eq_left (by rfl)]; simp [sg]
    · intro σ hσ ne
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro h
      refine ne (Equiv.ext fun i => ?_)
      have h1 := DFunLike.congr_fun h (σ i)
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Equiv.symm_apply_apply] at h1
      exact inj _ _ ((Finset.mem_filter.mp hσ).2 i) h1
  rw [P0] at coeff
  simp at coeff

/-- Two mixtures with equal incomplete reports of all sizes whose labelled counts differ
from size d(m, b) on. -/
theorem hidden_pair (b : ℕ) (hb : 2 ≤ b) (hm : b ≤ Fintype.card ι) :
    ∃ μ ν : Measure (ι → ℝ), isLaw μ ∧ isLaw ν ∧ (∀ n, worst lost b n μ ν = 0) ∧
      ∀ n, degree (Fintype.card ι) b ≤ n → labelled n μ ν ≠ 0 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨f, a, inj, deg⟩ := exists_places (ι := ι) b hb
  obtain ⟨p, hp, ne⟩ := alternating_ne f a inj
  -- an exchange inside each block
  have turn : ∀ B : Finset ι, B.card = b → ∃ k l, k ≠ l ∧ (∀ i ∉ B, Equiv.swap k l i = i) ∧
      ∀ i, f (Equiv.swap k l i) = f i := by
    intro B hB
    obtain ⟨k, hk, l, hl, kl, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := B) (t := (univ : Finset (Fin (b-1)))) (f := f)
      (by rw [Finset.card_univ, Fintype.card_fin, hB]; omega)
      fun _ _ => mem_univ _
    refine ⟨k, l, kl, fun i hi => Equiv.swap_apply_of_ne_of_ne (fun h => hi (h ▸ hk))
      fun h => hi (h ▸ hl), fun i => ?_⟩
    by_cases ik : i = k
    · rw [ik, Equiv.swap_apply_left, e]
    · by_cases il : i = l
      · rw [il, Equiv.swap_apply_right, e]
      · rw [Equiv.swap_apply_of_ne_of_ne ik il]
  have anti : ∀ F : (ι → ℝ) → ℝ, ∀ k l, k ≠ l → (∀ i, f (Equiv.swap k l i) = f i) →
      (∀ q, F (fun i => q (Equiv.swap k l i)) = F q) →
      ∑ σ ∈ keeping f, sg σ * F (fun i => p (σ i)) = 0 := by
    intro F k l kl keep inv
    have h : ∑ σ ∈ keeping f, sg σ * F (fun i => p (σ i)) =
        ∑ σ ∈ keeping f, sg (σ * Equiv.swap k l) * F (fun i => p ((σ * Equiv.swap k l) i)) := by
      refine (Finset.sum_bij' (fun σ _ => σ * Equiv.swap k l) (fun σ _ => σ * Equiv.swap k l)
        (fun σ hσ => ?_) (fun σ hσ => ?_) (fun _ _ => by simp [mul_assoc])
        (fun _ _ => by simp [mul_assoc]) fun _ _ => rfl).symm
      all_goals
        refine Finset.mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
        rw [Equiv.Perm.mul_apply, (Finset.mem_filter.mp hσ).2, keep]
    have h2 : ∀ σ : Equiv.Perm ι, F (fun i => p ((σ * Equiv.swap k l) i)) = F fun i => p (σ i) :=
      fun σ => inv fun i => p (σ i)
    simp only [h2, sg_swap _ kl, neg_mul, Finset.sum_neg_distrib] at h
    linarith
  -- even and odd permutations
  let E := (keeping f).filter fun σ => Equiv.Perm.sign σ = 1
  let O := (keeping f).filter fun σ => ¬ Equiv.Perm.sign σ = 1
  have split : ∀ F : (ι → ℝ) → ℝ, ∑ σ ∈ keeping f, sg σ * F (fun i => p (σ i)) =
      ∑ σ ∈ E, F (fun i => p (σ i)) - ∑ σ ∈ O, F (fun i => p (σ i)) := by
    intro F
    rw [← Finset.sum_filter_add_sum_filter_not (keeping f) fun σ => Equiv.Perm.sign σ = 1,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun σ hσ => by simp [sg, (Finset.mem_filter.mp hσ).2]
    · refine Finset.sum_congr rfl fun σ hσ => ?_
      have := (Int.units_eq_one_or (Equiv.Perm.sign σ)).resolve_left (Finset.mem_filter.mp hσ).2
      simp [sg, this]
  obtain ⟨B, _, hB⟩ := Finset.exists_subset_card_eq (s := (univ : Finset ι)) (n := b) hm
  have card : (E.card : ℝ) = O.card := by
    obtain ⟨k, l, kl, _, keep⟩ := turn B hB
    have := (split fun _ => 1).symm.trans (anti (fun _ => 1) k l kl keep fun _ => rfl)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    linarith
  have Epos : 0 < E.card := Finset.card_pos.mpr
    ⟨1, Finset.mem_filter.mpr ⟨by simp [keeping], Equiv.Perm.sign_one⟩⟩
  have card' : E.card = O.card := by exact_mod_cast card
  -- the laws
  let law : Finset (Equiv.Perm ι) → Measure (ι → ℝ) := fun S =>
    ∑ σ ∈ S, ENNReal.ofReal (1 / E.card) • Measure.dirac fun i => p (σ i)
  have int : ∀ S (F : (ι → ℝ) → ℝ), ∫ q, F q ∂(law S) =
      (1 / E.card) * ∑ σ ∈ S, F fun i => p (σ i) := by
    intro S F
    simp only [law]
    rw [integral_finsetSum_measure fun σ _ =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have isL : ∀ S : Finset (Equiv.Perm ι), S.card = E.card → isLaw (law S) := by
    intro S hS
    refine ⟨⟨?_⟩, ?_⟩
    · simp only [law, sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [Finset.sum_const, hS, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity), mul_one_div_cancel (by positivity), ENNReal.ofReal_one]
    · simp only [law]
      refine ae_finsetSum_measure_iff.mpr fun σ _ => ?_
      refine Measure.ae_smul_measure ?_ _
      refine (ae_dirac_iff (p := (· ∈ simplex ι))
        LostLabels.simplex_compact.isClosed.measurableSet).mpr ?_
      exact ⟨fun i => hp.1 _, (Equiv.sum_comp σ p).trans hp.2⟩
  have lE := isL E rfl
  have lO := isL O card'.symm
  have gapF : ∀ F : (ι → ℝ) → ℝ, gap (law E) (law O) F =
      (1 / E.card) * ∑ σ ∈ keeping f, sg σ * F fun i => p (σ i) := by
    intro F
    unfold gap
    rw [int, int, split]; ring
  refine ⟨law E, law O, lE, lO, fun n => ?_, fun n hn h0 => ?_⟩
  · refine le_antisymm (Real.iSup_le (fun B => distance_le le_rfl fun S hS => ?_) le_rfl)
      (worst_nonneg _ _ _)
    obtain ⟨k, l, kl, fix, keep⟩ := turn B.1 B.2
    have : eventChance (law E) S - eventChance (law O) S = 0 := by
      change gap (law E) (law O) (fun q => ∑ x ∈ S, ∏ j, q (x j)) = 0
      rw [gapF, anti (fun q => ∑ x ∈ S, ∏ j, q (x j)) k l kl keep fun q => ?_, mul_zero]
      have look : ∀ x : Fin n → ι, lost B.1 n x fun j => Equiv.swap k l (x j) := fun x =>
        lost_perm fix n x x ⟨1, fun _ _ => rfl, fun _ => rfl⟩
      refine Finset.sum_bij' (fun x _ j => Equiv.swap k l (x j)) (fun x _ j => Equiv.swap k l (x j))
        (fun x hx => (hS _ _ (look x)).mp hx) (fun x hx => (hS _ _ (look x)).mp hx)
        (fun _ _ => by simp) (fun _ _ => by simp) fun _ _ => rfl
    rw [this, abs_zero]
  · have t0 : total (law E) (law O) (degree (Fintype.card ι) b) ≤ 0 := by
      refine (total_mono lE lO hn).trans ?_
      rw [← labelled_total lE lO, h0, mul_zero]
    obtain ⟨x, hx⟩ := exists_count _ a deg
    have h1 := moment_le_total (μ := law E) (ν := law O) x lE lO
    rw [hx] at h1
    have h2 : moment (law E) (law O) a = 0 := abs_nonpos_iff.mp (by linarith)
    unfold moment at h2
    rw [gapF] at h2
    rcases mul_eq_zero.mp h2 with h | h
    · have : (0:ℝ) < E.card := by exact_mod_cast Epos
      exact absurd h (by positivity)
    · exact ne h

end ChangingBlocks
