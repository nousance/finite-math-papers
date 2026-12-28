module

public import Review.BlocksDesignProof.Image

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Combining the estimates of the pooled laws -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Design
open Rates Fit Transfer

/-- One estimator for all numbers of types from groups with all labels, with the rate of Theorem
5.5 of the paper on lost labels. The constant depends on the slots and on h only.  -/
def LabelledFit (κ : Type*) [Fintype κ] : Prop :=
  ∃ C : ℕ → ℝ, (∀ h, 0 ≤ C h) ∧ ∀ n N : ℕ, 1 ≤ n → 1 ≤ N →
    ∃ T : (Fin N → Fin n → κ) → Measure (κ → ℝ), (∀ d, isLaw (T d)) ∧
      (∀ d e, (∀ j i, count (d j) i = count (e j) i) → T d = T e) ∧
      ∀ h, 1 ≤ h → 2*h-1 ≤ n → ∀ μ, isLaw μ → atMost h μ →
        ∑ d, ENNReal.ofReal (LostSample.draws (one μ) d) * wasserstein (T d) μ ≤
          ENNReal.ofReal (C h * LostRisk.rate 1 h n N)

variable {ι : Type*} [Fintype ι] {b : ℕ}

/-- The law ν agrees with the estimates τ of the pooled laws up to r. -/
def agrees (τ : (B : {B : Finset ι // B.card = b}) → Measure (Option {i // i ∉ B.1} → ℝ))
    (ν : Measure (ι → ℝ)) (r : ℝ) : Prop :=
  ∀ B, near (ν.map (project B.1)) (τ B) r

def join (H : ℕ) (s : ℝ)
    (τ : (B : {B : Finset ι // B.card = b}) → Measure (Option {i // i ∉ B.1} → ℝ)) :
    Measure (ι → ℝ) :=
  if h : ∃ ν, best (agrees τ) s H ν then h.choose else 0

/-- The joint estimate is as good as the estimates of the pooled laws. -/
theorem join_spec [Nonempty ι] (hb : 2 ≤ b) (hm : b ≤ Fintype.card ι) {H : ℕ} (hH : 1 ≤ H)
    (hF : 2 * H < bound (Fintype.card ι) b) : ∃ A : ℝ, 0 ≤ A ∧ ∀ s, 0 < s → ∀
    (τ : (B : {B : Finset ι // B.card = b}) → Measure (Option {i // i ∉ B.1} → ℝ)),
    (∀ B, isLaw (τ B)) → isLaw (join H s τ) ∧ ∀ μ, isLaw μ → atMost H μ →
      wasserstein (join H s τ) μ ≤ ENNReal.ofReal A *
        (∑ B, wasserstein (τ B) (μ.map (project B.1)) + ENNReal.ofReal s) := by
  let K : ℕ := 3 * (2*H) * (2*H-1) * (2*H).factorial * (Fintype.card ι * (2*H)).factorial
  refine ⟨K * ((2*H : ℕ) * 2), by positivity, fun s hs τ hτ => ?_⟩
  obtain ⟨B0, _, hB0⟩ := Finset.exists_subset_card_eq (s := (univ : Finset ι)) (n := b) (by simpa using hm)
  have ex := exists_best (F := agrees τ) (fun ν r h => (h ⟨B0, hB0⟩).nonneg)
    (fun ν r r' l h B => (h B).mono l) hs hH
  have sp : best (agrees τ) s H (join H s τ) := by
    rw [join, dif_pos ex]; exact ex.choose_spec
  obtain ⟨l, a, f⟩ := sp
  refine ⟨l, fun μ lμ aμ => ?_⟩
  set T := join H s τ with hT
  let r (B : {B : Finset ι // B.card = b}) : ℝ := (wasserstein (τ B) (μ.map (project B.1))).toReal
  have r0 (B) : 0 ≤ r B := ENNReal.toReal_nonneg
  have re (B) : ENNReal.ofReal (r B) = wasserstein (τ B) (μ.map (project B.1)) :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
      (wasserstein_le_one (hτ B) (project_law B.1 lμ)))
  have fμ : agrees τ μ (∑ B, r B) := fun B =>
    (near_of_wasserstein (hτ B) (project_law B.1 lμ)).symm.mono
      (Finset.single_le_sum (fun B _ => r0 B) (mem_univ B))
  have fT := f μ lμ aμ _ fμ
  obtain ⟨Z1, c1, z1⟩ := a
  obtain ⟨Z2, c2, z2⟩ := aμ
  have cZ : (Z1 ∪ Z2).card ≤ 2*H := (Finset.card_union_le _ _).trans (by omega)
  have u1 : ∀ᵐ p ∂T, p ∈ Z1 ∪ Z2 := z1.mono fun p hp => Finset.mem_union_left _ hp
  have u2 : ∀ᵐ p ∂μ, p ∈ Z1 ∪ Z2 := z2.mono fun p hp => Finset.mem_union_right _ hp
  have t := transfer_bound hb hm hF l lμ ⟨Z1 ∪ Z2, cZ, u1, u2⟩
  set q := (∑ B, r B + s) + ∑ B, r B with hq
  have sum0 : 0 ≤ ∑ B, r B := Finset.sum_nonneg fun B _ => r0 B
  have each (B : {B : Finset ι // B.card = b}) :
      wass (T.map (project B.1)) (μ.map (project B.1)) ≤ ENNReal.ofReal ((2*H : ℕ) * q) :=
    wasserstein_of_near (project_law B.1 l).1 (project_law B.1 lμ).1 (project_carried B.1 u1)
      (project_carried B.1 u2) (Finset.card_image_le.trans cZ) ((fT B).trans (fμ B).symm)
  refine t.trans ((mul_le_mul_right (iSup_le each) _).trans ?_)
  have e1 : ∑ B, wasserstein (τ B) (μ.map (project B.1)) + ENNReal.ofReal s =
      ENNReal.ofReal (∑ B, r B + s) := by
    rw [ENNReal.ofReal_add sum0 hs.le, ENNReal.ofReal_sum_of_nonneg fun B _ => r0 B]
    simp only [re]
  rw [e1, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : q ≤ 2 * (∑ B, r B + s) := by rw [hq]; linarith
  calc (K:ℝ) * ((2*H : ℕ) * q) ≤ K * ((2*H : ℕ) * (2 * (∑ B, r B + s))) := by gcongr
    _ = _ := by ring

theorem rate_nonneg (b h n N : ℕ) : 0 ≤ LostRisk.rate b h n N := by
  unfold LostRisk.rate; split_ifs <;> positivity

theorem small_rate {h n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    (n:ℝ)^(-(1/2:ℝ)) * (N:ℝ)^(-(1/2:ℝ)) ≤ LostRisk.rate 1 h n N := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold LostRisk.rate
  split_ifs
  · norm_num
  · have a : (n:ℝ)^(-(1/2:ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos n1 (by norm_num)
    have c : 0 ≤ (N:ℝ)^(-(1/2:ℝ)) := by positivity
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_right a c).trans (one_mul _).le

/-- N groups for every block: one estimator for all h. -/
theorem balanced_upper [Nonempty ι] (hb : 2 ≤ b) (hm : b ≤ Fintype.card ι)
    (input : ∀ B : {B : Finset ι // B.card = b}, LabelledFit (Option {i // i ∉ B.1})) :
    ∃ C : ℕ → ℝ, (∀ h, 0 ≤ C h) ∧ ∀ R : Kind ι, R = lost ∨ R = pooled → ∀ n N : ℕ, 1 ≤ n → 1 ≤ N →
      ∃ T : Data ι b n N → Measure (ι → ℝ), estimator R T ∧
        ∀ h, 1 ≤ h → 2*h < bound (Fintype.card ι) b → 2*h-1 ≤ n → ∀ μ, isLaw μ → atMost h μ →
          error T μ ≤ ENNReal.ofReal (C h * LostRisk.rate 1 h n N) := by
  -- the largest admissible number of types
  by_cases hF : 2 * 1 < bound (Fintype.card ι) b
  swap
  · refine ⟨0, fun _ => le_rfl, fun R _ n N _ _ => ?_⟩
    obtain ⟨ν, lν, _⟩ := exists_best (ι := ι) (F := fun _ _ => False) (fun _ _ h => h.elim)
      (fun _ _ _ _ h => h) one_pos le_rfl
    exact ⟨fun _ => ν, ⟨fun _ => lν, fun _ _ _ => rfl⟩, fun h h1 h2 => absurd h2 (by omega)⟩
  set H := (bound (Fintype.card ι) b - 1) / 2 with hH
  obtain ⟨A, A0, hA⟩ := join_spec (ι := ι) hb hm (H := H) (by omega) (by omega)
  choose C C0 hC using input
  refine ⟨fun h => A * (∑ B, C B h + 1), fun h => mul_nonneg A0 (add_nonneg
    (Finset.sum_nonneg fun B _ => C0 B h) zero_le_one), fun R hR n N hn hN => ?_⟩
  choose t lt rt et using fun B => hC B n N hn hN
  set s := (n:ℝ)^(-(1/2:ℝ)) * (N:ℝ)^(-(1/2:ℝ)) with hs
  have s0 : 0 < s := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    have : (0:ℝ) < N := by exact_mod_cast hN
    positivity
  let τ (d : Data ι b n N) (B : {B : Finset ι // B.card = b}) :
      Measure (Option {i // i ∉ B.1} → ℝ) := t B fun j x => merged B.1 (d B j x)
  refine ⟨fun d => join H s (τ d), ⟨fun d => (hA s s0 (τ d) fun B => lt B _).1, fun d e h => ?_⟩,
    fun h h1 h2 h3 μ lμ aμ => ?_⟩
  · refine congrArg (join H s) (funext fun B => rt B _ _ fun j o => ?_)
    exact merged_count (pooled_kind hR (h B j)) o
  · have aH : atMost H μ := by
      obtain ⟨Z, c, z⟩ := aμ
      exact ⟨Z, c.trans (by omega), z⟩
    have pt (d : Data ι b n N) := (hA s s0 (τ d) fun B => lt B _).2 μ lμ aH
    have ρ0 := rate_nonneg 1 h n N
    have tot : ∑ d : Data ι b n N, ENNReal.ofReal (dataChance μ d) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun d _ => dataChance_nonneg lμ d, data_total lμ,
        ENNReal.ofReal_one]
    calc error (fun d => join H s (τ d)) μ
        ≤ ∑ d, ENNReal.ofReal (dataChance μ d) * (ENNReal.ofReal A *
            (∑ B, wasserstein (τ d B) (μ.map (project B.1)) + ENNReal.ofReal s)) :=
          Finset.sum_le_sum fun d _ => mul_le_mul_right (pt d) _
      _ = ENNReal.ofReal A * (∑ B, ∑ d, ENNReal.ofReal (dataChance μ d) *
            wasserstein (τ d B) (μ.map (project B.1)) + ENNReal.ofReal s) := by
          rw [Finset.sum_comm]
          simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
          congr 1
          · exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun B _ => by ring
          · rw [← Finset.sum_mul, tot, one_mul]
      _ ≤ ENNReal.ofReal A * (∑ B, ENNReal.ofReal (C B h * LostRisk.rate 1 h n N) +
            ENNReal.ofReal (LostRisk.rate 1 h n N)) := by
          refine mul_le_mul_right (add_le_add (Finset.sum_le_sum fun B _ => ?_)
            (ENNReal.ofReal_le_ofReal (small_rate hn hN))) _
          rw [data_one lμ B fun y => wasserstein (t B fun j x => merged B.1 (y j x)) (μ.map (project B.1)),
            draws_project B.1 lμ fun z => wasserstein (t B z) (μ.map (project B.1))]
          exact et B h h1 h3 _ (project_law B.1 lμ) (project_atMost B.1 aμ)
      _ = _ := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun B _ => mul_nonneg (C0 B h) ρ0,
            ← ENNReal.ofReal_add (Finset.sum_nonneg fun B _ => mul_nonneg (C0 B h) ρ0) ρ0,
            ← ENNReal.ofReal_mul A0, ← Finset.sum_mul]
          congr 1; ring

end Design
end ChangingBlocks
