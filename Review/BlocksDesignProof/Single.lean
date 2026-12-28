module

public import Review.BlocksDesignProof.Thin

set_option linter.unusedSectionVars false
@[expose] public section

/-! # One type: averages of the counts outside the blocks -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Design
open Rates Fit Transfer

/-- Second moment of a sum over some of several independent draws. -/
theorem variance {J Y : Type*} [Fintype J] [DecidableEq J] [Fintype Y] {P : Y → ℝ}
    (P0 : ∀ y, 0 ≤ P y) (P1 : ∑ y, P y = 1) {f : Y → ℝ} (fm : ∑ y, P y * f y = 0)
    (fb : ∀ y, |f y| ≤ 1) (K : Finset J) :
    ∑ x : J → Y, (∏ j, P (x j)) * (∑ j ∈ K, f (x j))^2 ≤ K.card := by
  have term (j k : J) : ∑ x : J → Y, (∏ j, P (x j)) * (f (x j) * f (x k)) ≤ if j = k then 1 else 0 := by
    split_ifs with h
    · subst h
      rw [marginal' P1 j fun y => f y * f y]
      calc _ ≤ ∑ y, P y * 1 := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by
              have := abs_le.mp (fb y); nlinarith) (P0 y)
        _ = 1 := by simp [P1]
    · let g : Bool → J := fun c => if c then j else k
      have gi : Function.Injective g := by
        intro a c e
        cases a <;> cases c <;> simp [g] at e ⊢
        · exact h e.symm
        · exact h e
      have := sub_marginal P1 gi fun z => f (z true) * f (z false)
      refine le_of_eq (this.trans ?_)
      have e (z : Bool → Y) : (∏ j, P (z j)) * (f (z true) * f (z false)) = ∏ c, P (z c) * f (z c) := by
        simp only [Fintype.prod_bool]; ring
      simp only [e]
      rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ : Bool => univ) fun _ y => P y * f y]
      simp [fm]
  calc _ = ∑ j ∈ K, ∑ k ∈ K, ∑ x : J → Y, (∏ j, P (x j)) * (f (x j) * f (x k)) := by
        have e (x : J → Y) : (∑ j ∈ K, f (x j))^2 = ∑ j ∈ K, ∑ k ∈ K, f (x j) * f (x k) := by
          rw [sq, Finset.sum_mul_sum]
        simp only [e, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ ≤ ∑ j ∈ K, ∑ k ∈ K, if j = k then (1:ℝ) else 0 :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => term j k
    _ = _ := by simp

variable {ι : Type*} [Fintype ι] {b : ℕ}

/-- The groups that show slot i. -/
def seen {N : ℕ} (β : Fin N → Blk ι b) (i : ι) : Finset (Fin N) := univ.filter fun j => i ∉ (β j).1

def average {n N : ℕ} (β : Fin N → Blk ι b) (y : Fin N → Fin n → ι) (i : ι) : ℝ :=
  (∑ j ∈ seen β i, (count (y j) i : ℝ)) / (n * (seen β i).card)

/-- The averages of the slots seen. A slot never seen gets what is left. -/
def guess {n N : ℕ} (β : Fin N → Blk ι b) (y : Fin N → Fin n → ι) (i : ι) : ℝ :=
  if (seen β i).Nonempty then average β y i else 1 - ∑ k with (seen β k).Nonempty, average β y k

theorem exists_nearest [Nonempty ι] (x : ι → ℝ) :
    ∃ p ∈ simplex ι, ∀ q ∈ simplex ι, dist x p ≤ dist x q := by
  have c : IsCompact (simplex ι) := LostTypes.simplex_compact
  have ne : (simplex ι).Nonempty := by
    refine ⟨Pi.single (Classical.arbitrary ι) 1, fun k => ?_, by simp⟩
    by_cases h : k = Classical.arbitrary ι
    · subst h; simp
    · simp [h]
  obtain ⟨p, hp, h⟩ := c.exists_isMinOn ne (f := fun p => dist x p)
    (continuous_const.dist continuous_id).continuousOn
  exact ⟨p, hp, fun q hq => h hq⟩

def nearest [Nonempty ι] (x : ι → ℝ) : ι → ℝ := (exists_nearest x).choose

theorem nearest_mem [Nonempty ι] (x : ι → ℝ) : nearest x ∈ simplex ι := (exists_nearest x).choose_spec.1

theorem nearest_dist [Nonempty ι] (x : ι → ℝ) {q : ι → ℝ} (hq : q ∈ simplex ι) :
    dist (nearest x) q ≤ 2 * dist x q := by
  have h := (exists_nearest x).choose_spec.2 q hq
  have t := dist_triangle_left (nearest x) q x
  change dist x (nearest x) ≤ dist x q at h
  linarith

def single [Nonempty ι] {n N : ℕ} (d : Drawn ι b n N) : Measure (ι → ℝ) :=
  Measure.dirac (nearest (guess (fun j => (d j).1) fun j => (d j).2))

theorem dirac_law {q : ι → ℝ} (hq : q ∈ simplex ι) : isLaw (Measure.dirac q) :=
  ⟨inferInstance, ae_dirac_iff (by
    rw [← Rates.vec_range]; exact Rates.vec_embedding.measurableSet_range) |>.mpr hq⟩

theorem single_estimator [Nonempty ι] {R : Kind ι} (hR : R = lost ∨ R = pooled) (n N : ℕ) :
    drawnEstimator R (single (ι := ι) (b := b) (n := n) (N := N)) := by
  refine ⟨fun d => dirac_law (nearest_mem _), fun d e h => ?_⟩
  have eβ : (fun j => (d j).1) = fun j => (e j).1 := funext fun j => (h j).1
  unfold single
  congr 2
  rw [eβ]
  have av (i) : average (fun j => (e j).1) (fun j => (d j).2) i =
      average (fun j => (e j).1) (fun j => (e j).2) i := by
    unfold average
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have k : i ∉ (d j).1.1 := by rw [(h j).1]; exact (Finset.mem_filter.mp hj).2
    exact_mod_cast pooled_kind hR (h j).2 i k
  funext i
  simp only [guess, av]

theorem wasserstein_dirac (p q : ι → ℝ) :
    wasserstein (Measure.dirac p) (Measure.dirac q) ≤ ENNReal.ofReal (dist p q) := by
  refine (iInf₂_le (Measure.dirac (p, q)) ⟨Measure.map_dirac' measurable_fst _,
    Measure.map_dirac' measurable_snd _⟩).trans ?_
  rw [lintegral_dirac, edist_dist]

/-- When at most one slot was never seen, the guess is as good as the averages. -/
theorem guess_dist {n N : ℕ} {β : Fin N → Blk ι b} {q : ι → ℝ} (hq : q ∈ simplex ι)
    (one : ∀ i k, ¬ (seen β i).Nonempty → ¬ (seen β k).Nonempty → i = k) (y : Fin N → Fin n → ι) :
    dist (guess β y) q ≤ ∑ i with (seen β i).Nonempty, |average β y i - q i| := by
  have s0 : 0 ≤ ∑ i with (seen β i).Nonempty, |average β y i - q i| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine (dist_pi_le_iff s0).mpr fun i => ?_
  rw [Real.dist_eq, guess]
  split_ifs with h
  · exact Finset.single_le_sum (f := fun i => |average β y i - q i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_filter.mpr ⟨mem_univ i, h⟩)
  · have e : q i = 1 - ∑ k with (seen β k).Nonempty, q k := by
      have := Finset.sum_filter_add_sum_filter_not univ (fun k => (seen β k).Nonempty) q
      have s : (univ.filter fun k => ¬ (seen β k).Nonempty) = {i} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hk => one k i hk h, fun hk => hk ▸ h⟩
      rw [s, Finset.sum_singleton, hq.2] at this
      linarith
    rw [e]
    have : 1 - ∑ k with (seen β k).Nonempty, average β y k - (1 - ∑ k with (seen β k).Nonempty, q k) =
        -∑ k with (seen β k).Nonempty, (average β y k - q k) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [this, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _

/-- Mean error of the average of one slot. -/
theorem average_error {n N : ℕ} (hn : 1 ≤ n) {β : Fin N → Blk ι b} {q : ι → ℝ} (hq : q ∈ simplex ι)
    {i : ι} (hi : (seen β i).Nonempty) :
    ∑ y : Fin N → Fin n → ι, LostSample.draws (one (Measure.dirac q)) y * |average β y i - q i| ≤
      1 / √(n * (seen β i).card) := by
  set M : ℝ := n * (seen β i).card with hM
  have M0 : 0 < M := by
    have : 0 < (seen β i).card := hi.card_pos
    rw [hM]; positivity
  have r0 : 0 < √M := Real.sqrt_pos.mpr M0
  let f : ι → ℝ := fun s => (if s = i then 1 else 0) - q i
  have q1 := simplex_le_one hq i
  have q0 := hq.1 i
  have v := variance (J := Fin N × Fin n) hq.1 hq.2 (f := f) (by
      simp only [f, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.2]
      simp) (fun s => by
      simp only [f]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith) (seen β i ×ˢ univ)
  have cK : ((seen β i ×ˢ (univ : Finset (Fin n))).card : ℝ) = M := by
    rw [Finset.card_product, hM]; simp; ring
  rw [cK, ← Equiv.sum_comp (Equiv.curry (Fin N) (Fin n) ι).symm] at v
  have dr (y : Fin N → Fin n → ι) : ∏ j : Fin N × Fin n, q ((Equiv.curry (Fin N) (Fin n) ι).symm y j) =
      LostSample.draws (one (Measure.dirac q)) y := by
    rw [Fintype.prod_prod_type, LostSample.draws]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [one, integral_dirac]; rfl
  have su (y : Fin N → Fin n → ι) : ∑ j ∈ seen β i ×ˢ (univ : Finset (Fin n)),
      f ((Equiv.curry (Fin N) (Fin n) ι).symm y j) = M * (average β y i - q i) := by
    rw [Finset.sum_product]
    have (j : Fin N) : ∑ t : Fin n, f ((Equiv.curry (Fin N) (Fin n) ι).symm y (j, t)) = count (y j) i - n * q i := by
      change ∑ t : Fin n, ((if y j t = i then (1:ℝ) else 0) - q i) = _
      rw [Finset.sum_sub_distrib, Finset.sum_boole]
      simp [count]
    simp only [this]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, average, mul_sub, ← hM,
      mul_div_cancel₀ _ M0.ne', hM]
    ring
  simp only [dr, su] at v
  have p0 (y : Fin N → Fin n → ι) : 0 ≤ LostSample.draws (one (Measure.dirac q)) y :=
    LostSample.draws_nonneg (one_nonneg (dirac_law hq)) y
  have pt (y : Fin N → Fin n → ι) : LostSample.draws (one (Measure.dirac q)) y * |average β y i - q i| ≤
      1/(2*M*√M) * (LostSample.draws (one (Measure.dirac q)) y * (M * (average β y i - q i))^2) +
        LostSample.draws (one (Measure.dirac q)) y * (1/(2*√M)) := by
    have : |average β y i - q i| ≤ 1/(2*M*√M) * (M * (average β y i - q i))^2 + 1/(2*√M) := by
      have sM : √M * √M = M := Real.mul_self_sqrt M0.le
      rw [mul_pow, ← sq_abs (average β y i - q i)]
      set z := |average β y i - q i|
      have e : 1/(2*M*√M) * (M^2 * z^2) + 1/(2*√M) = (M * z^2 + 1) / (2*√M) := by
        field_simp
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (√M * z - 1)]
    calc _ ≤ LostSample.draws (one (Measure.dirac q)) y *
          (1/(2*M*√M) * (M * (average β y i - q i))^2 + 1/(2*√M)) :=
          mul_le_mul_of_nonneg_left this (p0 y)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun y _ => pt y).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    LostSample.draws_total (one_total (dirac_law hq) n), one_mul]
  have := mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ 1/(2*M*√M))
  have e : 1/(2*M*√M) * M + 1/(2*√M) = 1/√M := by field_simp; norm_num
  linarith

end Design
end ChangingBlocks
