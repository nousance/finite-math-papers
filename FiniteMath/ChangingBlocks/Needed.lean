module

public import FiniteMath.ChangingBlocks.Reports
public import FiniteMath.LostLabels.Sharp

@[expose] public section

/-!
# The group sizes and the bound on the number of types are needed

If two laws have the same reports with all labels kept, they have the same reports for
every kind of report here. So the known pairs of mixtures for all labels kept show that
smaller groups are not enough. A pair of families of k points with the same reports
shows that no size is enough for k or more types.
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace ChangingBlocks

variable {ι : Type*} [Fintype ι]
set_option linter.unusedSectionVars false

theorem sameType_id {p q : ι → ℝ} : LostLabels.sameType id p q ↔ p = q := by
  constructor
  · rintro ⟨σ, hσ, k⟩
    exact funext fun i => by rw [← k i]; exact congrArg p (hσ i).symm
  · rintro rfl
    exact LostLabels.sameType_refl _ _

theorem atMost_id {h : ℕ} {μ : Measure (ι → ℝ)} (a : LostLabels.atMost id h μ) : atMost h μ := by
  obtain ⟨s, hs, c⟩ := a
  exact ⟨s, hs, c.mono fun p ⟨q, hq, k⟩ => sameType_id.mp k ▸ hq⟩

theorem atMost_mono {h k : ℕ} (hk : k ≤ h) {μ : Measure (ι → ℝ)} (a : atMost k μ) :
    atMost h μ := by
  obtain ⟨s, hs, c⟩ := a
  exact ⟨s, hs.trans hk, c⟩

/-- What is told apart from every other law is told apart from every other mixture. -/
theorem tellLaws.mixtures {R : Kind ι} {w : Finset ι → ℝ} {n h : ℕ} (t : tellLaws R w n h) :
    tellMixtures R w n h :=
  fun μ ν hμ hν aμ _ e => t μ ν hμ hν aμ e

/-! ### Reports with all labels kept show the most -/

/-- Two laws with the same reports when all labels are kept have the same reports. -/
theorem same_of_kept {R : Kind ι} {w : Finset ι → ℝ} {n : ℕ} {μ ν : Measure (ι → ℝ)}
    (hμ : isLaw μ) (hν : isLaw ν)
    (h : ∀ x : Fin n → ι, LostLabels.report id μ x = LostLabels.report id ν x) :
    sameReports R w n μ ν := by
  intro B x
  unfold report chance
  have i {ρ : Measure (ι → ℝ)} (hρ : isLaw ρ) (y : Fin n → ι) :
      Integrable (fun p => ∏ j, p (y j)) ρ := LostLabels.integrable hρ.mixture (by fun_prop)
  rw [integral_finsetSum _ fun y _ => i hμ y, integral_finsetSum _ fun y _ => i hν y]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  have deg : (∏ j, MvPolynomial.X (y j) : MvPolynomial ι ℝ).totalDegree ≤ n := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    simp
  have k := LostLabels.polynomials hμ.mixture hν.mixture h _ deg fun p q e => by
    rw [sameType_id.mp e]
  simpa using k

/-- Two mixtures with h and l types, where l is h or h+1, that have the same reports for
n < h+l-1. -/
theorem kept_pair (R : Kind ι) (w : Finset ι → ℝ) (hι : 2 ≤ Fintype.card ι) {n h l : ℕ}
    (hh : 0 < h) (hl : l = h ∨ l = h+1) (hn : n < h+l-1) :
    ∃ μ ν : Measure (ι → ℝ), isLaw μ ∧ isLaw ν ∧ atMost h μ ∧ atMost l ν ∧
      sameReports R w n μ ν ∧ μ ≠ ν := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have one : 1 ≤ LostLabels.largest (id : ι → ι) := by
    refine le_trans ?_ (LostLabels.block_le id (Classical.arbitrary ι))
    exact Finset.card_pos.mpr ⟨Classical.arbitrary ι, by simp [LostLabels.block]⟩
  obtain ⟨p, q, v, u, hp, hq, _, _, d, hv, hu, tv, tu, e⟩ :=
    LostLabels.collision (id : ι → ι) hι n h l hh hl (hn.trans_le (Nat.le_mul_of_pos_left _ one))
  have lμ := LostLabels.mix_mixture hu tu hq
  have lν := LostLabels.mix_mixture hv tv hp
  refine ⟨LostLabels.mix u q, LostLabels.mix v p, lμ, lν,
    atMost_id (LostLabels.mix_atMost id u q), atMost_id (LostLabels.mix_atMost id v p),
    same_of_kept lμ lν fun x => ?_, fun k => LostLabels.mix_differs (v := v) hh hu d ?_⟩
  · rw [LostLabels.mix_report id q hu, LostLabels.mix_report id p hv]
    exact (e n le_rfl x).symm
  · rw [k]
    exact fun _ _ _ => rfl

theorem mixtures_need {R : Kind ι} {w : Finset ι → ℝ} (hι : 2 ≤ Fintype.card ι) {n h : ℕ}
    (hh : 0 < h) (t : tellMixtures R w n h) : 2*h-1 ≤ n := by
  by_contra! hn
  obtain ⟨μ, ν, hμ, hν, aμ, aν, e, ne⟩ := kept_pair R w hι hh (Or.inl rfl) (n := n) (by omega)
  exact ne (t μ ν hμ hν aμ aν e)

theorem laws_need {R : Kind ι} {w : Finset ι → ℝ} (hι : 2 ≤ Fintype.card ι) {n h : ℕ}
    (hh : 0 < h) (t : tellLaws R w n h) : 2*h ≤ n := by
  by_contra! hn
  obtain ⟨μ, ν, hμ, hν, aμ, _, e, ne⟩ := kept_pair R w hι hh (Or.inr rfl) (n := n) (by omega)
  exact ne (t μ ν hμ hν aμ e)

/-! ### Too many types -/

/-- Two families of k points without a common point that have the same reports, for groups
of n trials, for all blocks in O. -/
def invisible (R : Kind ι) (O : Set (Finset ι)) (n k : ℕ) : Prop :=
  ∃ p q : Fin k → ι → ℝ, (∀ i, p i ∈ simplex ι) ∧ (∀ i, q i ∈ simplex ι) ∧
    (∀ i j, p i ≠ q j) ∧ ∀ B ∈ O, ∀ x : Fin n → ι,
      ∑ i, chance R B x (p i) = ∑ i, chance R B x (q i)

theorem mix_chance (R : Kind ι) (B : Finset ι) {k : ℕ} {v : Fin k → ℝ} (p : Fin k → ι → ℝ)
    (hv : ∀ i, 0 < v i) {n : ℕ} (x : Fin n → ι) :
    ∫ r, chance R B x r ∂LostLabels.mix v p = ∑ i, v i * chance R B x (p i) := by
  unfold LostLabels.mix
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hv i).le, smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- With such a pair, groups of n trials tell mixtures of at most h types apart only for h < k. -/
theorem types_need {R : Kind ι} {O : Set (Finset ι)} {w : Finset ι → ℝ} (hw : isDraw O w)
    {n h k : ℕ} (hk : 0 < k) (pair : invisible R O n k) (t : tellMixtures R w n h) : h < k := by
  by_contra! hkh
  obtain ⟨p, q, hp, hq, d, e⟩ := pair
  have pos (_ : Fin k) : (0 : ℝ) < 1/k := by positivity
  have total : ∑ _ : Fin k, (1 : ℝ)/k = 1 := by
    have : (k : ℝ) ≠ 0 := by positivity
    simp [this]
  refine LostLabels.mix_differs (c := id) (v := fun _ => 1/k) (w := fun _ => 1/k) hk pos
    (fun i j s => d i j (sameType_id.mp s)) ?_
  rw [t _ _ (LostLabels.mix_mixture pos total hq) (LostLabels.mix_mixture pos total hp)
    (atMost_mono hkh (atMost_id (LostLabels.mix_atMost id _ q)))
    (atMost_mono hkh (atMost_id (LostLabels.mix_atMost id _ p))) fun B x => ?_]
  · exact fun _ _ _ => rfl
  · unfold report
    by_cases hB : B ∈ O
    · rw [mix_chance R B q pos, mix_chance R B p pos, ← Finset.mul_sum, ← Finset.mul_sum, e B hB x]
    · have : w B = 0 := le_antisymm (not_lt.mp fun k => hB ((hw.2.2 B).mp k)) (hw.1 B)
      rw [this, zero_mul, zero_mul]

end ChangingBlocks
