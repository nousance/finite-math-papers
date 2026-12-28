module

public import Review.BlocksMirrorProof.Orbit
public import FiniteMath.LostPrinciple.Free

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Group sizes when each report loses one of several reflections -/

noncomputable section
open Finset MeasureTheory
open scoped Classical InnerProductSpace
namespace ChangingBlocks
namespace Mirrors

variable {d : ℕ}

def sameReports (S : Set (EuclideanSpace ℝ (Fin d))) {K : Set (EuclideanSpace ℝ (Fin d))}
    (n : ℕ) (μ ν : Measure K) : Prop :=
  ∀ a ∈ S, ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ n →
    (∀ y, val P (mirror a y) = val P y) → ∫ p : K, val P p ∂μ = ∫ p : K, val P p ∂ν

def tellMixtures (S K : Set (EuclideanSpace ℝ (Fin d))) (n h : ℕ) : Prop :=
  ∀ μ ν : Measure K, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    LostPrinciple.atMost h μ → LostPrinciple.atMost h ν → sameReports S n μ ν → μ = ν

def tellLaws (S K : Set (EuclideanSpace ℝ (Fin d))) (n h : ℕ) : Prop :=
  ∀ μ ν : Measure K, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    LostPrinciple.atMost h μ → sameReports S n μ ν → μ = ν

variable {K : Set (EuclideanSpace ℝ (Fin d))}

/-- The coordinates on K. -/
def coords (i : Fin d) : C(K, ℝ) := onK (MvPolynomial.X i)

theorem agree_iff {n : ℕ} (μ ν : Measure K) :
    LostPrinciple.agree (LostPrinciple.monomials (coords (K := K)) (fun _ => 1)) n μ ν ↔
    ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ n →
      ∫ p : K, val P p ∂μ = ∫ p : K, val P p ∂ν := by
  have cv : ∀ (i : Fin d) (p : K), coords i p = (p : EuclideanSpace ℝ (Fin d)) i := fun i p => by
    change val (MvPolynomial.X i) p = _
    simp [val]
  constructor
  · intro h P hP
    refine h (onK P) ?_
    have : (onK P : C(K, ℝ)) = ∑ m ∈ P.support, P.coeff m • ∏ i, coords i ^ m i := by
      ext p
      change val P p = _
      unfold val
      rw [MvPolynomial.eval_eq']
      simp [cv]
    rw [this]
    refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, ?_, rfl⟩)
    have := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    simpa using this.trans hP
  · intro h f hf
    have : ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ n ∧ f = onK P := by
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨m, hm, rfl⟩ := hf
        refine ⟨∏ i, MvPolynomial.X i ^ m i, ?_, ?_⟩
        · refine (MvPolynomial.totalDegree_finsetProd _ _).trans (le_trans ?_ hm)
          refine Finset.sum_le_sum fun i _ => ?_
          refine (MvPolynomial.totalDegree_pow _ _).trans ?_
          rw [MvPolynomial.totalDegree_X]
        · ext p
          change _ = val _ (p : EuclideanSpace ℝ (Fin d))
          simp [val, cv]
      | zero => exact ⟨0, by simp, by ext p; change 0 = val 0 (p : EuclideanSpace ℝ (Fin d)); simp [val]⟩
      | add f g _ _ h1 h2 =>
        obtain ⟨P, dP, rfl⟩ := h1
        obtain ⟨Q, dQ, rfl⟩ := h2
        exact ⟨P + Q, (MvPolynomial.totalDegree_add _ _).trans (max_le dP dQ), by
          ext p; exact (val_add P Q p).symm⟩
      | smul c f _ h1 =>
        obtain ⟨P, dP, rfl⟩ := h1
        exact ⟨c • P, (MvPolynomial.totalDegree_smul_le _ _).trans dP, by
          ext p; change c * val P p = val (c • P) p; simp [val, MvPolynomial.smul_eval]⟩
    obtain ⟨P, dP, rfl⟩ := this
    exact h P dP

theorem kept_sizes (pos : 0 < d) (compact : IsCompact K) (inner : 0 ∈ interior K) (h : ℕ)
    (hh : 0 < h) (n : ℕ) :
    (LostPrinciple.tellsBounded (LostPrinciple.monomials (coords (K := K)) (fun _ => 1)) h n ↔
      2 * h - 1 ≤ n) ∧
    (LostPrinciple.tellsAny (LostPrinciple.monomials (coords (K := K)) (fun _ => 1)) h n ↔
      2 * h ≤ n) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp compact
  have cv : ∀ (i : Fin d) (p : K), coords i p = (p : EuclideanSpace ℝ (Fin d)) i := fun i p => by
    change val (MvPolynomial.X i) p = _
    simp [val]
  have := (LostPrinciple.free_interior (coords (K := K)) (fun _ => 1) 1 (fun _ => le_rfl)
    (fun _ => le_rfl) ⟨⟨0, pos⟩, rfl⟩ (fun x y e => Subtype.ext (by
      ext i; rw [← cv, ← cv, e])) (by
      have r : (Set.range fun (x : K) (i : Fin d) => coords i x) =
          (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph '' K := by
        ext v
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x, x.2, by ext i; exact (cv i x).symm⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨⟨x, hx⟩, by ext i; exact cv i ⟨x, hx⟩⟩
      rw [r, ← Homeomorph.image_interior]
      exact ⟨_, Set.mem_image_of_mem _ inner⟩) h hh n).2
  simpa using this

theorem sizes (S : Set (EuclideanSpace ℝ (Fin d))) (nonempty : S.Nonempty)
    (h0 : ∀ a ∈ S, a ≠ 0) (K : Set (EuclideanSpace ℝ (Fin d))) (compact : IsCompact K)
    (inner : 0 ∈ interior K)
    (W : Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hW : W = Subgroup.closure (mirror '' S)) (h : ℕ) (hh : 0 < h)
    (big : Infinite W ∨ Finite W ∧ 2 * h < Nat.card W) (n : ℕ) :
    (tellMixtures S K n h ↔ 2 * h - 1 ≤ n) ∧ (tellLaws S K n h ↔ 2 * h ≤ n) := by
  obtain ⟨a₀, ha₀⟩ := nonempty
  have pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | k
    · exact absurd (Subsingleton.elim a₀ 0) (h0 a₀ ha₀)
    · exact k
  obtain ⟨k1, k2⟩ := kept_sizes pos compact inner h hh n
  have down : ∀ μ ν : Measure K, LostPrinciple.agree
      (LostPrinciple.monomials (coords (K := K)) (fun _ => 1)) n μ ν → sameReports S n μ ν :=
    fun μ ν e a _ P dP _ => (agree_iff μ ν).mp e P dP
  have need1 : tellMixtures S K n h → 2 * h - 1 ≤ n := fun t =>
    k1.mp fun μ ν hμ hν aμ aν e => t μ ν hμ hν aμ aν (down μ ν e)
  have need2 : tellLaws S K n h → 2 * h ≤ n := fun t =>
    k2.mp fun μ ν hμ hν aμ e => t μ ν hμ hν aμ (down μ ν e)
  have all : ∀ (μ ν : Measure K) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      sameReports S n μ ν → ∀ a, isRoot W a → kills n (gapOf compact μ ν) a := by
    intro μ ν _ _ e a ra
    refine kills_all h0 (fun a ha P dP inv => ?_) ra.1 (hW ▸ ra.2)
    exact sub_eq_zero.mpr (e a ha P dP inv)
  rcases big with inf | ⟨fin, lt⟩
  · have up : ∀ (μ ν : Measure K) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        sameReports S n μ ν → LostPrinciple.agree
          (LostPrinciple.monomials (coords (K := K)) (fun _ => 1)) n μ ν := by
      intro μ ν _ _ e
      refine (agree_iff μ ν).mpr fun P dP => sub_eq_zero.mp ?_
      have infU : (units W).Infinite := fun f =>
        not_finite_iff_infinite.mpr inf (finite_of_units h0 hW f)
      refine kills_infinite (L := gapOf compact μ ν) infU (fun a ha => ha.1)
        (fun a ha => ⟨by rw [norm_neg]; exact ha.1, by rw [mirror_neg]; exact ha.2⟩)
        (fun a ha => all μ ν e a ⟨fun z => ?_, ha.2⟩) P dP
      have := ha.1
      rw [z, norm_zero] at this
      norm_num at this
    exact ⟨⟨need1, fun hn μ ν hμ hν aμ aν e => k1.mpr hn μ ν hμ hν aμ aν (up μ ν e)⟩,
      ⟨need2, fun hn μ ν hμ hν aμ e => k2.mpr hn μ ν hμ hν aμ (up μ ν e)⟩⟩
  · have along : ∀ (μ ν : Measure K) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        sameReports S n μ ν → ∀ a, isRoot W a → agreeAlong n a μ ν := by
      intro μ ν _ _ e a ra P dP inv
      refine sub_eq_zero.mp (all μ ν e a ra P dP fun y => ?_)
      obtain ⟨k, hk⟩ := mirror_along ra.1 y
      rw [hk, inv]
    have card := hull S ⟨a₀, ha₀⟩ h0 W hW fin
    have r0 : isRoot W a₀ := ⟨h0 a₀ ha₀, hW ▸ Subgroup.subset_closure ⟨a₀, ha₀, rfl⟩⟩
    have two : ∃ a b, isRoot W a ∧ isRoot W b ∧ ¬ ∃ k : ℝ, a = k • b := by
      by_contra no
      push Not at no
      -- with one mirror W has two elements
      have := (card {0, a₀} {0} ⟨0, by simp⟩ (by simp) fun a ha ma z hz => by
        obtain ⟨k, hk⟩ := no a₀ a r0 ⟨ha, ma⟩
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ⟨⟨a₀, by simp, r0.1, k, by rw [zero_add, hk]⟩, 0, by simp, 0, by simp⟩
        · rw [Finset.mem_singleton.mp hz]
          have e : (0 : EuclideanSpace ℝ (Fin d)) = a₀ + (-k) • a := by
            rw [neg_smul, ← hk, add_neg_cancel]
          exact ⟨⟨0, by simp, r0.1.symm, -k, e⟩, 0, by simp, -k, e⟩).2
      rw [Finset.card_singleton] at this
      omega
    exact ⟨⟨need1, fun hn μ ν hμ hν aμ aν e => mixtures_enough compact card lt hn aμ aν
        (along μ ν e)⟩,
      ⟨need2, fun hn μ ν hμ hν aμ e => laws_enough compact card two lt hn aμ (along μ ν e)⟩⟩

end Mirrors
end ChangingBlocks
