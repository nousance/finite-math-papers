module

public import Review.BlocksErrorProof.Long

set_option linter.unusedSectionVars false
@[expose] public section

/-! # The comparison of report errors -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace ChangingBlocks

variable {ι : Type*} [Fintype ι]

/-- Total variation distance with all labels kept. -/
def labelled (n : ℕ) (μ ν : Measure (ι → ℝ)) : ℝ := distance kept ∅ n μ ν

variable {μ ν : Measure (ι → ℝ)}

theorem lost_of_kept {B : Finset ι} {n : ℕ} {x y : Fin n → ι} (h : kept B n x y) : lost B n x y :=
  ⟨1, fun _ _ => rfl, h⟩

theorem worst_le_labelled {R : Kind ι} (hR : ∀ (B : Finset ι) (n : ℕ) (x y : Fin n → ι),
    kept B n x y → R B n x y) (b n : ℕ) : worst R b n μ ν ≤ labelled n μ ν :=
  Real.iSup_le (fun B => distance_le (distance_nonneg _ _ _) fun _ hE =>
    le_distance fun x y h => hE x y (hR B.1 n x y h)) (distance_nonneg _ _ _)

/-- The number by which a constant at size 2h-1 is multiplied at size n. -/
def growthTwo (h n : ℕ) : ℝ :=
  ∑ j ∈ range (2*h-1), 2 ^ j * (n.choose j : ℝ) + 2 ^ (2*h-1) * n.choose (2*h-1)

/-- The number by which a constant at size 2h is multiplied at size n. -/
def growthAny (m h n : ℕ) : ℝ :=
  ∑ j ∈ range (2*h), 2 ^ j * (n.choose j : ℝ) + (2 * (m:ℝ)) ^ h * n.choose (2*h)

theorem labelled_total (hμ : isLaw μ) (hν : isLaw ν) (n : ℕ) :
    2 * labelled n μ ν = total μ ν n := distance_kept hμ hν ∅ n

theorem long_mixtures (hμ : isLaw μ) (hν : isLaw ν) {h n : ℕ} (h0 : 1 ≤ h) (hn : 2*h-1 < n)
    (aμ : atMost h μ) (aν : atMost h ν) :
    labelled n μ ν ≤ growthTwo h n * labelled (2*h-1) μ ν := by
  obtain ⟨s, ns, cs, ss, es⟩ := aμ.points hμ
  obtain ⟨t, nt, ct, st, et⟩ := aν.points hν
  obtain ⟨V, mV, hV⟩ := exists_list (t := s ∪ t) (ns.mono Finset.subset_union_left)
    (show _ ≤ 2*h-1+1 by have := Finset.card_union_le s t; omega)
  have := long_finite hμ hν hn (U := V) (fun j => (Finset.mem_union.mp (mV j)).elim (ss _) (st _))
    (es.mono fun p hp => hV p (Finset.mem_union_left _ hp))
    (et.mono fun p hp => hV p (Finset.mem_union_right _ hp))
  rw [← labelled_total hμ hν, ← labelled_total hμ hν] at this
  unfold growthTwo
  linarith

theorem long_laws (hμ : isLaw μ) (hν : isLaw ν) {h n : ℕ} (hn : 2*h < n) (aμ : atMost h μ) :
    labelled n μ ν ≤ growthAny (Fintype.card ι) h n * labelled (2*h) μ ν := by
  obtain ⟨s, ns, cs, ss, es⟩ := aμ.points hμ
  obtain ⟨U, mU, hU⟩ := exists_list ns cs
  have := long_law hμ hν (h := h) (n := n) (by omega) (fun j => ss _ (mU j)) (es.mono hU)
  rw [← labelled_total hμ hν, ← labelled_total hμ hν, ← two_mul] at this
  unfold growthAny
  linarith

theorem growthTwo_nonneg (h n : ℕ) : 0 ≤ growthTwo h n := by unfold growthTwo; positivity

theorem growthAny_nonneg (m h n : ℕ) : 0 ≤ growthAny m h n := by unfold growthAny; positivity

/-- Passing from a constant at size r to one at size n. -/
theorem transfer (hμ : isLaw μ) (hν : isLaw ν) {R : Kind ι} (dR : Drops R)
    (kR : ∀ (B : Finset ι) (n : ℕ) (x y : Fin n → ι), kept B n x y → R B n x y)
    {b r n : ℕ} (hn : r ≤ n) {C G : ℝ} (hG : 0 ≤ G) (h1 : labelled r μ ν ≤ C * worst R b r μ ν)
    (h2 : labelled n μ ν ≤ G * labelled r μ ν) :
    labelled n μ ν ≤ C * G * worst R b n μ ν := by
  have w := worst_mono dR hμ hν b hn
  have w0 := worst_nonneg (μ := μ) (ν := ν) R b r
  simp only at w
  rcases le_total 0 C with hC | hC
  · calc _ ≤ G * (C * worst R b r μ ν) := h2.trans (mul_le_mul_of_nonneg_left h1 hG)
      _ ≤ G * (C * worst R b n μ ν) := by gcongr
      _ = _ := by ring
  · have l0 : labelled r μ ν ≤ 0 := h1.trans (mul_nonpos_of_nonpos_of_nonneg hC w0)
    have l1 : labelled n μ ν ≤ 0 := h2.trans (mul_nonpos_of_nonneg_of_nonpos hG l0)
    have l2 := worst_le_labelled (μ := μ) (ν := ν) kR b n
    have l3 : worst R b n μ ν = 0 := le_antisymm (l2.trans l1) (worst_nonneg _ _ _)
    rw [l3, mul_zero]; exact l1

theorem kept_pooled (B : Finset ι) (n : ℕ) (x y : Fin n → ι) (h : kept B n x y) :
    pooled B n x y := pooled_of_lost (lost_of_kept h)

/-- The constant at the first size r. -/
def firstConstant (m r : ℕ) : ℝ := (m:ℝ) ^ r * (8 * (r:ℝ) + 1) ^ (7*r^2)

theorem firstConstant_nonneg (m r : ℕ) : 0 ≤ firstConstant m r := by
  unfold firstConstant; positivity

theorem lost_too {n b : ℕ} {C : ℝ} (hC : 0 ≤ C) (h : labelled n μ ν ≤ C * worst pooled b n μ ν) :
    labelled n μ ν ≤ C * worst lost b n μ ν :=
  h.trans (mul_le_mul_of_nonneg_left (worst_pooled_le_lost b n) hC)

theorem explicit_mixtures (b : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι) (h : ℕ) (h0 : 1 ≤ h)
    (hh : 2 * h < bound (Fintype.card ι) b) :
    (∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost h μ → atMost h ν →
      labelled (2*h-1) μ ν ≤ firstConstant (Fintype.card ι) (2*h-1) * worst lost b (2*h-1) μ ν ∧
      labelled (2*h-1) μ ν ≤ firstConstant (Fintype.card ι) (2*h-1) * worst pooled b (2*h-1) μ ν) ∧
    ∀ R : Kind ι, R = lost ∨ R = pooled → ∀ C : ℝ,
      (∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost h μ → atMost h ν →
        labelled (2*h-1) μ ν ≤ C * worst R b (2*h-1) μ ν) →
      ∀ n, 2*h-1 < n → ∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost h μ → atMost h ν →
        labelled n μ ν ≤ C * growthTwo h n * worst R b n μ ν := by
  refine ⟨fun μ ν hμ hν aμ aν => ?_, fun R hR C hC n hn μ ν hμ hν aμ aν => ?_⟩
  · have := first_mixtures hμ hν hb hm.le h0 hh aμ aν
    exact ⟨lost_too (firstConstant_nonneg _ _) this, this⟩
  · have a := long_mixtures hμ hν h0 hn aμ aν
    rcases hR with rfl | rfl
    · exact transfer hμ hν lost_drops (fun _ _ _ _ => lost_of_kept) hn.le (growthTwo_nonneg _ _)
        (hC μ ν hμ hν aμ aν) a
    · exact transfer hμ hν pooled_drops kept_pooled hn.le (growthTwo_nonneg _ _)
        (hC μ ν hμ hν aμ aν) a

theorem explicit_laws (b : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι) (h : ℕ) (h0 : 1 ≤ h)
    (hh : 2 * h < bound (Fintype.card ι) b) :
    (∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost h μ →
      labelled (2*h) μ ν ≤ firstConstant (Fintype.card ι) (2*h) * worst lost b (2*h) μ ν ∧
      labelled (2*h) μ ν ≤ firstConstant (Fintype.card ι) (2*h) * worst pooled b (2*h) μ ν) ∧
    ∀ R : Kind ι, R = lost ∨ R = pooled → ∀ C : ℝ,
      (∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost h μ →
        labelled (2*h) μ ν ≤ C * worst R b (2*h) μ ν) →
      ∀ n, 2*h < n → ∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost h μ →
        labelled n μ ν ≤ C * growthAny (Fintype.card ι) h n * worst R b n μ ν := by
  refine ⟨fun μ ν hμ hν aμ => ?_, fun R hR C hC n hn μ ν hμ hν aμ => ?_⟩
  · have := first_laws hμ hν hb hm.le h0 hh aμ
    exact ⟨lost_too (firstConstant_nonneg _ _) this, this⟩
  · have a := long_laws hμ hν hn aμ
    rcases hR with rfl | rfl
    · exact transfer hμ hν lost_drops (fun _ _ _ _ => lost_of_kept) hn.le (growthAny_nonneg _ _ _)
        (hC μ ν hμ hν aμ) a
    · exact transfer hμ hν pooled_drops kept_pooled hn.le (growthAny_nonneg _ _ _)
        (hC μ ν hμ hν aμ) a

theorem comparison (b : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι) (h : ℕ) (h0 : 1 ≤ h)
    (hh : 2 * h < bound (Fintype.card ι) b) (n : ℕ) :
    ∃ C : ℝ,
      (2*h-1 ≤ n → ∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost h μ → atMost h ν →
        labelled n μ ν ≤ C * worst lost b n μ ν ∧ labelled n μ ν ≤ C * worst pooled b n μ ν) ∧
      (2*h ≤ n → ∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost h μ →
        labelled n μ ν ≤ C * worst lost b n μ ν ∧ labelled n μ ν ≤ C * worst pooled b n μ ν) := by
  obtain ⟨a1, a2⟩ := explicit_mixtures (ι := ι) b hb hm h h0 hh
  obtain ⟨c1, c2⟩ := explicit_laws (ι := ι) b hb hm h h0 hh
  set A := firstConstant (Fintype.card ι) (2*h-1) with hA
  set D := firstConstant (Fintype.card ι) (2*h) with hD
  have A0 : 0 ≤ A := firstConstant_nonneg _ _
  have D0 : 0 ≤ D := firstConstant_nonneg _ _
  have G0 := growthTwo_nonneg h n
  have K0 := growthAny_nonneg (Fintype.card ι) h n
  have e1 : 0 ≤ A * growthTwo h n := mul_nonneg A0 G0
  have e2 : 0 ≤ D * growthAny (Fintype.card ι) h n := mul_nonneg D0 K0
  refine ⟨A + A * growthTwo h n + D + D * growthAny (Fintype.card ι) h n,
    fun hn μ ν hμ hν aμ aν => ?_, fun hn μ ν hμ hν aμ => ?_⟩
  · have : labelled n μ ν ≤ (A + A * growthTwo h n + D + D * growthAny (Fintype.card ι) h n) *
        worst pooled b n μ ν := by
      have w := worst_nonneg (μ := μ) (ν := ν) pooled b n
      rcases hn.eq_or_lt with rfl | hn
      · refine (a1 μ ν hμ hν aμ aν).2.trans (mul_le_mul_of_nonneg_right (by linarith) w)
      · refine (a2 pooled (Or.inr rfl) A (fun μ ν hμ hν aμ aν => (a1 μ ν hμ hν aμ aν).2) n hn
          μ ν hμ hν aμ aν).trans (mul_le_mul_of_nonneg_right (by linarith) w)
    exact ⟨lost_too (by linarith) this, this⟩
  · have : labelled n μ ν ≤ (A + A * growthTwo h n + D + D * growthAny (Fintype.card ι) h n) *
        worst pooled b n μ ν := by
      have w := worst_nonneg (μ := μ) (ν := ν) pooled b n
      rcases hn.eq_or_lt with rfl | hn
      · refine (c1 μ ν hμ hν aμ).2.trans (mul_le_mul_of_nonneg_right (by linarith) w)
      · refine (c2 pooled (Or.inr rfl) D (fun μ ν hμ hν aμ => (c1 μ ν hμ hν aμ).2) n hn
          μ ν hμ hν aμ).trans (mul_le_mul_of_nonneg_right (by linarith) w)
    exact ⟨lost_too (by linarith) this, this⟩

theorem fractional (b : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι) (h : ℕ)
    (hh : 2 * h < bound (Fintype.card ι) b) (n : ℕ) (hn : 1 ≤ n) (R : Kind ι)
    (hR : R = lost ∨ R = pooled) (μ ν : Measure (ι → ℝ)) (hμ : isLaw μ) (hν : isLaw ν)
    (aμ : atMost h μ) :
    labelled n μ ν ≤ (Fintype.card ι : ℝ) ^ n / 2 * (8 * (n:ℝ) + 1) ^ (4*n^2) *
      (3 * worst R b n μ ν / 2) ^ ((1:ℝ) / n) ∧
    (worst R b n μ ν = 0 → labelled n μ ν = 0) := by
  have main : labelled n μ ν ≤ (Fintype.card ι : ℝ) ^ n / 2 * (8 * (n:ℝ) + 1) ^ (4*n^2) *
      (3 * worst R b n μ ν / 2) ^ ((1:ℝ) / n) := by
    have h1 := every_size hμ hν hb hm.le hn hh aμ
    rcases hR with rfl | rfl
    · refine h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ ?_ (by positivity))
        (by positivity))
      · have := worst_nonneg (μ := μ) (ν := ν) pooled b n; positivity
      · have := worst_pooled_le_lost (μ := μ) (ν := ν) b n; linarith
    · exact h1
  refine ⟨main, fun h0 => ?_⟩
  have pos : (0:ℝ) < 1 / n := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    positivity
  rw [h0, mul_zero, zero_div, Real.zero_rpow pos.ne', mul_zero] at main
  exact le_antisymm main (distance_nonneg _ _ _)

end ChangingBlocks
