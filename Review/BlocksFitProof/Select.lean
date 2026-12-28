module

public import Review.BlocksFitProof.Data

set_option linter.unusedSectionVars false
@[expose] public section

/-! # The estimator: the smallest number of types that fits -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Fit

variable {ι : Type*} [Fintype ι]

/-- The law ν agrees with the observed frequencies of all events up to r. -/
def fits (R : Kind ι) {b n N : ℕ} (d : Data ι b n N) (ν : Measure (ι → ℝ)) (r : ℝ) : Prop :=
  ∀ B, ∀ E : Finset (Fin n → ι), readable R B.1 E → |off ν E (d B)| ≤ r

theorem fits_congr {R : Kind ι} {b n N : ℕ} {d e : Data ι b n N}
    (h : ∀ B j, R B.1 n (d B j) (e B j)) : fits R d = fits R e := by
  funext ν r
  refine propext (forall_congr' fun B => forall_congr' fun E => forall_congr' fun hE => ?_)
  have : share E (d B) = share E (e B) := by
    unfold share
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hE _ _ (h B j)]
  rw [off, off, this]

/-- A law of at most k types that fits as well as any other up to s. -/
def best (F : Measure (ι → ℝ) → ℝ → Prop) (s : ℝ) (k : ℕ) (ν : Measure (ι → ℝ)) : Prop :=
  isLaw ν ∧ atMost k ν ∧ ∀ ν', isLaw ν' → atMost k ν' → ∀ r, F ν' r → F ν (r+s)

theorem exists_best [Nonempty ι] {F : Measure (ι → ℝ) → ℝ → Prop} (F0 : ∀ ν r, F ν r → 0 ≤ r)
    (Fm : ∀ ν r r', r ≤ r' → F ν r → F ν r') {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 1 ≤ k) :
    ∃ ν, best F s k ν := by
  let S : Set ℝ := {r | ∃ ν, isLaw ν ∧ atMost k ν ∧ F ν r}
  by_cases ne : S.Nonempty
  · have bd : BddBelow S := ⟨0, fun r ⟨ν, _, _, h⟩ => F0 ν r h⟩
    obtain ⟨r0, ⟨ν, lν, aν, h⟩, lt⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right (sInf S) hs)
    refine ⟨ν, lν, aν, fun ν' l a r f => Fm ν r0 _ ?_ h⟩
    have := csInf_le bd (show r ∈ S from ⟨ν', l, a, f⟩)
    linarith
  · let p : ι → ℝ := Pi.single (Classical.arbitrary ι) 1
    have hp : p ∈ simplex ι := by
      refine ⟨fun i => ?_, by simp [p]⟩
      by_cases h : i = Classical.arbitrary ι
      · subst h; simp [p]
      · simp [p, h]
    refine ⟨Measure.dirac p, ⟨inferInstance, ?_⟩, ⟨{p}, by simpa using hk, ?_⟩,
      fun ν' l a r f => absurd ⟨r, ν', l, a, f⟩ ne⟩
    · exact ae_dirac_iff (by
        rw [← Rates.vec_range]; exact Rates.vec_embedding.measurableSet_range) |>.mpr hp
    · rw [ae_dirac_eq]; simp

/-- Some law of at most k types fits up to t. -/
def good (F : Measure (ι → ℝ) → ℝ → Prop) (t : ℝ) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ ν, isLaw ν ∧ atMost k ν ∧ F ν t

def number (F : Measure (ι → ℝ) → ℝ → Prop) (t : ℝ) : ℕ :=
  if h : ∃ k, good F t k then Nat.find h else 1

theorem number_pos (F : Measure (ι → ℝ) → ℝ → Prop) (t : ℝ) : 1 ≤ number F t := by
  unfold number
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

def select (F : Measure (ι → ℝ) → ℝ → Prop) (s t : ℝ) : Measure (ι → ℝ) :=
  if h : ∃ ν, best F s (number F t) ν then h.choose else 0

theorem select_best [Nonempty ι] {F : Measure (ι → ℝ) → ℝ → Prop} (F0 : ∀ ν r, F ν r → 0 ≤ r)
    (Fm : ∀ ν r r', r ≤ r' → F ν r → F ν r') {s : ℝ} (hs : 0 < s) (t : ℝ) :
    best F s (number F t) (select F s t) := by
  have h := exists_best F0 Fm hs (number_pos F t)
  rw [select, dif_pos h]
  exact h.choose_spec

/-- If the truth fits, the selected law has at most as many types. With fewer types it fits up to
t+s, with as many as well as the truth up to s. -/
theorem select_spec [Nonempty ι] {F : Measure (ι → ℝ) → ℝ → Prop} (F0 : ∀ ν r, F ν r → 0 ≤ r)
    (Fm : ∀ ν r r', r ≤ r' → F ν r → F ν r') {s t : ℝ} (hs : 0 < s) {h : ℕ} (hh : 1 ≤ h)
    {μ : Measure (ι → ℝ)} (lμ : isLaw μ) (aμ : atMost h μ) (fμ : F μ t) :
    ∃ k, 1 ≤ k ∧ k ≤ h ∧ isLaw (select F s t) ∧ atMost k (select F s t) ∧
      F (select F s t) (t+s) ∧ (k = h → ∀ r, F μ r → F (select F s t) (r+s)) := by
  have ex : ∃ k, good F t k := ⟨h, hh, μ, lμ, aμ, fμ⟩
  obtain ⟨l, a, f⟩ := select_best F0 Fm hs t
  have e : number F t = Nat.find ex := by rw [number, dif_pos ex]
  obtain ⟨_, ν, lν, aν, fν⟩ := Nat.find_spec ex
  refine ⟨number F t, number_pos F t, ?_, l, a, f ν lν (by rw [e]; exact aν) t fν, fun k r hr =>
    f μ lμ (by rw [k]; exact aμ) r hr⟩
  rw [e]
  exact Nat.find_min' ex ⟨hh, μ, lμ, aμ, fμ⟩

/-- Two laws that fit the same data have close reports. -/
theorem worst_of_fits {R : Kind ι} {b n N : ℕ} {d : Data ι b n N} {μ ν : Measure (ι → ℝ)} {r r' : ℝ}
    (h : fits R d μ r) (h' : fits R d ν r') (r0 : 0 ≤ r + r') : worst R b n μ ν ≤ r + r' := by
  refine Real.iSup_le (fun B => distance_le r0 fun E hE => ?_) r0
  have h1 := h B E hE
  have h2 := h' B E hE
  have e : eventChance μ E - eventChance ν E = off ν E (d B) - off μ E (d B) := by
    unfold off; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith

theorem empty_event (μ : Measure (ι → ℝ)) {n N : ℕ} (y : Fin N → Fin n → ι) :
    off μ ∅ y = 0 := by simp [off, share, eventChance]

/-- The Wasserstein distance of two laws is at most one. -/
theorem wasserstein_le_one {μ ν : Measure (ι → ℝ)} (hμ : isLaw μ) (hν : isLaw ν) :
    Rates.wasserstein μ ν ≤ 1 := by
  have := hμ.1
  have := hν.1
  refine (iInf₂_le (μ.prod ν) ⟨by simp, by simp⟩).trans ?_
  have h : ∀ᵐ z ∂(μ.prod ν), edist z.1 z.2 ≤ 1 := by
    have h1 : ∀ᵐ z ∂(μ.prod ν), z.1 ∈ simplex ι := Measure.quasiMeasurePreserving_fst.ae hμ.2
    have h2 : ∀ᵐ z ∂(μ.prod ν), z.2 ∈ simplex ι := Measure.quasiMeasurePreserving_snd.ae hν.2
    filter_upwards [h1, h2] with z a c
    rw [edist_dist, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ((dist_pi_le_iff zero_le_one).mpr fun i => ?_)
    rw [Real.dist_eq, abs_le]
    have := a.1 i; have := c.1 i
    have := simplex_le_one a i; have := simplex_le_one c i
    constructor <;> linarith
  refine (lintegral_mono_ae h).trans ?_
  simp

end Fit
end ChangingBlocks
