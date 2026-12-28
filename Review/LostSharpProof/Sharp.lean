module

public import Review.LostSharpProof.Pair
public import FiniteMath.LostLabels.Sharp

@[expose] public section

/-!
# The exponents of the stability theorem are best possible
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace LostSharp
open LostTypes

variable {ι κ : Type*} [Fintype ι] {c : ι → κ}

/-- Weights on l + h nodes, with alternating signs, that cancel low degrees. -/
theorem weights {l h : ℕ} (hh : 0 < h) (hl : l = h ∨ l = h+1) :
    ∃ m : ℕ → ℝ, (∀ i < l+h, 0 < m i) ∧ ∑ i ∈ range l, m (2*i) = 1 ∧
      ∑ i ∈ range h, m (2*i+1) = 1 ∧
      ∀ g : Polynomial ℝ, g.natDegree < l+h-1 →
        ∑ k ∈ range (l+h), (-1)^k * m k * g.eval (param k) = 0 := by
  obtain ⟨m, hm, cancel⟩ := LostLabels.alternating param_anti (l+h)
  let S := ∑ i ∈ range h, m (2*i+1)
  have posS : 0 < S := by
    refine Finset.sum_pos (fun i hi => hm _ ?_) (Finset.nonempty_range_iff.mpr hh.ne')
    rw [Finset.mem_range] at hi
    omega
  have total : ∑ i ∈ range l, m (2*i) = S := by
    have := cancel 1 (by rw [Polynomial.natDegree_one]; omega)
    simp only [Polynomial.eval_one, mul_one] at this
    rw [LostLabels.split_sum m hl] at this
    exact sub_eq_zero.mp this
  refine ⟨fun k => m k / S, fun i hi => div_pos (hm i hi) posS, ?_, ?_, fun g hg => ?_⟩
  · rw [← Finset.sum_div, total, div_self posS.ne']
  · rw [← Finset.sum_div]; exact div_self posS.ne'
  · have e (k : ℕ) : (-1)^k * (m k / S) * g.eval (param k) =
        ((-1)^k * m k * g.eval (param k)) / S := by ring
    simp only [e]
    rw [← Finset.sum_div, cancel g hg, zero_div]

theorem weights_abs {l h : ℕ} (hl : l = h ∨ l = h+1) {m : ℕ → ℝ} (hm : ∀ i < l+h, 0 < m i)
    (h1 : ∑ i ∈ range l, m (2*i) = 1) (h2 : ∑ i ∈ range h, m (2*i+1) = 1) :
    ∑ k ∈ range (l+h), |(-1)^k * m k| = 2 := by
  have e : ∑ k ∈ range (l+h), |(-1)^k * m k| = ∑ k ∈ range (l+h), (-1)^k * ((-1)^k * m k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (hm k (Finset.mem_range.mp hk)), ← mul_assoc, ← mul_pow]
    norm_num
  rw [e, LostLabels.split_sum (fun k => (-1)^k * m k) hl]
  simp only [pow_succ, pow_mul]
  norm_num
  rw [h1, h2]
  norm_num

/-- The even and the odd nodes as mixtures. -/
def Frame.even (F : Frame c) (m : ℕ → ℝ) (ρ : Set.Icc (0:ℝ) 1) (l : ℕ) :
    Measure (Types (LostLabels.renamings c)) :=
  mix (fun i : Fin l => m (2*i)) fun i => F.type ρ (2*i)
def Frame.odd (F : Frame c) (m : ℕ → ℝ) (ρ : Set.Icc (0:ℝ) 1) (h : ℕ) :
    Measure (Types (LostLabels.renamings c)) :=
  mix (fun i : Fin h => m (2*i+1)) fun i => F.type ρ (2*i+1)

theorem Frame.gap (F : Frame c) [MeasurableSingletonClass (Types (LostLabels.renamings c))]
    {l h : ℕ} (hl : l = h ∨ l = h+1) {m : ℕ → ℝ} (hm : ∀ i < l+h, 0 < m i)
    (ρ : Set.Icc (0:ℝ) 1) {n : ℕ} (x : Fin n → ι) :
    gapOf (F.even m ρ l) (F.odd m ρ h) x = (∏ t, F.p (x t)) *
      ∑ k ∈ range (l+h), (-1)^k * m k *
        ∑ σ : LostLabels.renamings c, ∏ t, (1 + ρ * F.w k (σ.1 (x t))) := by
  unfold gapOf Frame.even Frame.odd
  rw [mix_integral _ (fun i => hm _ (by omega)), mix_integral _ (fun i => hm _ (by omega)),
    Fin.sum_univ_eq_sum_range (fun i => m (2*i) * averageT _ x (F.type ρ (2*i))) l,
    Fin.sum_univ_eq_sum_range (fun i => m (2*i+1) * averageT _ x (F.type ρ (2*i+1))) h,
    ← LostLabels.split_sum (fun k => m k * averageT _ x (F.type ρ k)) hl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [F.average]
  ring

theorem variation_comm {G : Subgroup (Equiv.Perm ι)} (n : ℕ) (μ ν : Measure (Types G)) :
    variation G n μ ν = variation G n ν μ := by
  unfold variation
  simp only [abs_sub_comm]

/-- The total variation at relative distance ρ with nρ² = θ²/4. -/
theorem Frame.variation_le (F : Frame c)
    [MeasurableSingletonClass (Types (LostLabels.renamings c))] {l h : ℕ} (hl : l = h ∨ l = h+1)
    {w : ℕ → ℝ} (hw : ∀ i < l+h, 0 < w i)
    (w1 : ∑ i ∈ range l, w (2*i) = 1) (w2 : ∑ i ∈ range h, w (2*i+1) = 1)
    (cancel : ∀ g : Polynomial ℝ, g.natDegree < l+h-1 →
        ∑ k ∈ range (l+h), (-1)^k * w k * g.eval (param k) = 0)
    (hb : 0 < LostLabels.largest c) (ρ : Set.Icc (0:ℝ) 1) {L n : ℕ} (L0 : 0 < L)
    (hL : L = LostLabels.largest c * (l+h-1)) {θ ε : ℝ} (ε0 : 0 ≤ ε) (θL : θ^L = ε) (θ1 : θ ≤ 1)
    (θ0 : 0 ≤ θ) (q : (n:ℝ) * (ρ:ℝ)^2 = θ^2/4) :
    variation _ n (F.even w ρ l) (F.odd w ρ h) ≤ ε := by
  have cg : (0:ℝ) < Fintype.card (LostLabels.renamings c) := by exact_mod_cast Fintype.card_pos
  have mom := F.moment (N := l+h) (fun k => (-1)^k * w k) cancel hb ρ (n := n) (by
    rw [q]; nlinarith)
  rw [weights_abs hl hw w1 w2, q, ← hL, div_pow, ← pow_mul, mul_comm 2 L, pow_mul, θL] at mom
  have four : (4:ℝ) ≤ 4^L := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) L0
  have b1 := first_moment F.pos F.total _ (B := 2 * Fintype.card (LostLabels.renamings c) * ε)
    (by positivity) (mom.trans (by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left four
        (sq_nonneg (Fintype.card (LostLabels.renamings c) * ε))
      have := sq_nonneg (Fintype.card (LostLabels.renamings c) * ε)
      linarith))
  have s := sum_gap (F.even w ρ l) (F.odd w ρ h) n
  have b2 : ∑ x : Fin n → ι, |gapOf (F.even w ρ l) (F.odd w ρ h) x| ≤
      2 * Fintype.card (LostLabels.renamings c) * ε := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) b1
    rw [F.gap hl hw, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun t _ => F.pos _)]
  rw [s] at b2
  exact le_of_mul_le_mul_left b2 (by positivity)

/-- Two mixtures with l and h types, l = h or l = h+1. -/
theorem sharp_pair {b l h : ℕ} (hb : 0 < b) (hh : 0 < h) (hl : l = h ∨ l = h+1) :
    ∃ a : ℝ, 0 < a ∧ ∀ (m : ℕ) (_ : 2 ≤ m) (c : Fin m → Fin m), LostLabels.largest c = b →
      ∀ (n : ℕ) (ε : ℝ), 1 ≤ n → 0 < ε → ε ≤ 1 →
      ∃ μ ν : Measure (Types (LostLabels.renamings c)), IsProbabilityMeasure μ ∧
        IsProbabilityMeasure ν ∧ types l μ ∧ types h ν ∧ variation _ n μ ν ≤ ε ∧
        ENNReal.ofReal (a * (n:ℝ)^(-(1/2:ℝ)) * ε^(1/((b*(l+h-1) : ℕ):ℝ))) ≤ wasserstein _ μ ν ∧
        ENNReal.ofReal (a * (n:ℝ)^(-(1/2:ℝ)) * ε^(1/((b*(l+h-1) : ℕ):ℝ))) ≤ wasserstein _ ν μ := by
  obtain ⟨δ, δ0, hδ⟩ := gap_exists hb (l+h)
  obtain ⟨w, hw, w1, w2, cancel⟩ := weights hh hl
  refine ⟨δ/2, by positivity, fun m hm c hc n ε hn ε0 ε1 => ?_⟩
  subst hc
  obtain ⟨F⟩ := frame_exists c (by simpa using hm)
  have sing := singletons (block_separates (c := c) hb)
  set L := LostLabels.largest c * (l+h-1) with hL
  have L0 : 0 < L := Nat.mul_pos hb (by omega)
  set θ := ε^(1/(L:ℝ)) with hθ
  have θ0 : 0 < θ := Real.rpow_pos_of_pos ε0 _
  have θ1 : θ ≤ 1 := Real.rpow_le_one ε0.le ε1 (by positivity)
  have θL : θ^L = ε := by
    rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul ε0.le, one_div_mul_cancel (by positivity),
      Real.rpow_one]
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  set r := (n:ℝ)^(-(1/2:ℝ)) with hr
  have r0 : 0 < r := Real.rpow_pos_of_pos n0 _
  have r1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
  have r2 : n * r^2 = 1 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul n0.le]
    norm_num
    rw [Real.rpow_neg_one, mul_inv_cancel₀ n0.ne']
  have ρ0 : 0 < r*θ/2 := by positivity
  let ρ : Set.Icc (0:ℝ) 1 := ⟨r*θ/2, ρ0.le, by nlinarith⟩
  have q : (n:ℝ) * (ρ:ℝ)^2 = θ^2/4 := by
    change n * (r*θ/2)^2 = _
    linear_combination (θ^2/4) * r2
  have dist {j k : ℕ} (hj : j < l+h) (hk : k < l+h) (ne : j ≠ k) :
      δ/2*r*θ ≤ typeDist _ (F.type ρ j) (F.type ρ k) := by
    refine le_trans (le_of_eq ?_) (F.apart hδ ρ hj hk ne)
    change _ = r*θ/2*δ
    ring
  have ne {j k : ℕ} (hj : j < l+h) (hk : k < l+h) (e : F.type ρ j = F.type ρ k) : j = k := by
    by_contra h
    have := dist hj hk h
    rw [e, typeDist_self] at this
    have : 0 < δ/2*r*θ := by positivity
    linarith
  have p1 : IsProbabilityMeasure (F.even w ρ l) := mix_probability _ (fun i => hw _ (by omega)) (by
    rw [← w1, Fin.sum_univ_eq_sum_range (fun i => w (2*i)) l])
  have p2 : IsProbabilityMeasure (F.odd w ρ h) := mix_probability _ (fun i => hw _ (by omega)) (by
    rw [← w2, Fin.sum_univ_eq_sum_range (fun i => w (2*i+1)) h])
  let S : Finset (Types (LostLabels.renamings c)) := univ.image fun i : Fin l => F.type ρ (2*i)
  let T : Finset (Types (LostLabels.renamings c)) := univ.image fun i : Fin h => F.type ρ (2*i+1)
  have aS : ∀ᵐ t ∂F.even w ρ l, t ∈ (S : Set _) := mix_ae _ _ S.measurableSet fun i => by simp [S]
  have aT : ∀ᵐ t ∂F.odd w ρ h, t ∈ (T : Set _) := mix_ae _ _ T.measurableSet fun i => by simp [T]
  have far (s) (hs : s ∈ (S : Set (Types (LostLabels.renamings c)))) (t)
      (ht : t ∈ (T : Set (Types (LostLabels.renamings c)))) : δ/2*r*θ ≤ typeDist _ s t := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
    exact dist (by omega) (by omega) (by omega)
  refine ⟨F.even w ρ l, F.odd w ρ h, p1, p2,
    mix_types (fun i => hw _ (by omega)) (fun i j e => Fin.ext (by
      have := ne (by omega) (by omega) e; omega)),
    mix_types (fun i => hw _ (by omega)) (fun i j e => Fin.ext (by
      have := ne (by omega) (by omega) e; omega)), ?_,
    wasserstein_ge aS aT far, wasserstein_ge aT aS fun s hs t ht => by
      rw [typeDist_comm]; exact far t ht s hs⟩
  exact F.variation_le hl hw w1 w2 cancel hb ρ L0 hL ε0.le θL θ1 θ0.le q

theorem stable_sharp (b h : ℕ) (hb : 1 ≤ b) (hh : 1 ≤ h) :
    ∃ a : ℝ, 0 < a ∧ ∀ (m : ℕ) (_ : 2 ≤ m) (c : Fin m → Fin m), LostLabels.largest c = b →
      ∀ (n : ℕ) (ε : ℝ), 1 ≤ n → 0 < ε → ε ≤ 1 →
      (∃ μ ν : Measure (Types (LostLabels.renamings c)),
        IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ types h μ ∧ types h ν ∧
        variation _ n μ ν ≤ ε ∧
        ENNReal.ofReal (a * (n:ℝ)^(-(1/2:ℝ)) * ε^(1/((b*(2*h-1) : ℕ):ℝ))) ≤ wasserstein _ μ ν) ∧
      (∃ μ ν : Measure (Types (LostLabels.renamings c)),
        IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ types h μ ∧ types (h+1) ν ∧
        variation _ n μ ν ≤ ε ∧
        ENNReal.ofReal (a * (n:ℝ)^(-(1/2:ℝ)) * ε^(1/((b*(2*h) : ℕ):ℝ))) ≤ wasserstein _ μ ν) := by
  obtain ⟨a, a0, ha⟩ := sharp_pair (l := h) hb hh (.inl rfl)
  obtain ⟨d, d0, hd⟩ := sharp_pair (l := h+1) hb hh (.inr rfl)
  refine ⟨min a d, lt_min a0 d0, fun m hm c hc n ε hn ε0 ε1 => ⟨?_, ?_⟩⟩
  · obtain ⟨μ, ν, p1, p2, t1, t2, v, w, _⟩ := ha m hm c hc n ε hn ε0 ε1
    refine ⟨μ, ν, p1, p2, t1, t2, v, le_trans (ENNReal.ofReal_le_ofReal ?_) w⟩
    rw [← two_mul]
    gcongr
    exact min_le_left _ _
  · obtain ⟨ν, μ, p1, p2, t1, t2, v, _, w⟩ := hd m hm c hc n ε hn ε0 ε1
    refine ⟨μ, ν, p2, p1, t2, t1, by rwa [variation_comm], le_trans (ENNReal.ofReal_le_ofReal ?_) w⟩
    rw [show h+1+h-1 = 2*h by omega]
    gcongr
    exact min_le_right _ _

end LostSharp
