module

public import Review.LostRiskProof.Points
public import Review.LostStableProof.Final
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# Lower bounds for the risk
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace LostRisk
open LostTypes LostSharp

variable {ι κ : Type*} [Fintype ι] {c : ι → κ}

theorem mix_atMost {G : Subgroup (Equiv.Perm ι)} [MeasurableSingletonClass (Types G)] {l h : ℕ}
    (hl : l ≤ h) (v : Fin l → ℝ) (t : Fin l → Types G) : LostPrinciple.atMost h (mix v t) :=
  ⟨univ.image t, Finset.card_image_le.trans (by simpa using hl),
    mix_ae v t (univ.image t).measurableSet fun i => by simp⟩

/-- The even and odd nodes at relative distance ρ, when their reports are close. -/
theorem Frame.risk_ge (F : Frame c) [MeasurableSingletonClass (Types (LostLabels.renamings c))]
    {h : ℕ} (hh : 0 < h) {m : ℕ → ℝ} (hm : ∀ i < h+h, 0 < m i)
    (h1 : ∑ i ∈ range h, m (2*i) = 1) (h2 : ∑ i ∈ range h, m (2*i+1) = 1) {δ : ℝ}
    (hδ : ∀ j < h+h, ∀ k < h+h, j ≠ k → ∀ s < LostLabels.largest c,
      δ ≤ LostSharp.apart (LostLabels.largest c) j k s) (ρ : Set.Icc (0:ℝ) 1) {n N : ℕ} (hN : 1 ≤ N)
    (aff : 1 - 1/(4*N) ≤ affinity _ n (F.even m ρ h) (F.odd m ρ h)) :
    ENNReal.ofReal (ρ*δ/8) ≤ risk (LostLabels.renamings c) h n N := by
  have p1 : IsProbabilityMeasure (F.even m ρ h) := mix_probability _ (fun i => hm _ (by omega)) (by
    rw [← h1, Fin.sum_univ_eq_sum_range (fun i => m (2*i)) h])
  have p2 : IsProbabilityMeasure (F.odd m ρ h) := mix_probability _ (fun i => hm _ (by omega)) (by
    rw [← h2, Fin.sum_univ_eq_sum_range (fun i => m (2*i+1)) h])
  have ne : (univ : Finset (Fin h)).Nonempty := ⟨⟨0, hh⟩, Finset.mem_univ _⟩
  let φ : C(Types (LostLabels.renamings c), ℝ) :=
    ⟨fun t => univ.inf' ne fun i : Fin h => typeDist _ t (F.type ρ (2*i)),
      Continuous.finset_inf'_apply ne fun i _ => dist_continuous _⟩
  have φe (t) : φ t = univ.inf' ne fun i : Fin h => typeDist _ t (F.type ρ (2*i)) := rfl
  have hφ (s t) : φ s - φ t ≤ typeDist _ s t := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ne fun i : Fin h => typeDist _ t (F.type ρ (2*i))
    have := Finset.inf'_le (fun i : Fin h => typeDist _ s (F.type ρ (2*i))) (Finset.mem_univ i)
    have tri := typeDist_triangle s t (F.type ρ (2*i))
    rw [φe, φe, hi]
    linarith
  have r := two_points hN p1 p2 (mix_atMost le_rfl _ _) (mix_atMost le_rfl _ _) φ hφ aff
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) r
  have e1 : ∫ t, φ t ∂F.even m ρ h = 0 := by
    rw [Frame.even, mix_integral _ fun i => hm _ (by omega)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have a1 : φ (F.type ρ (2*i)) ≤ 0 := by
      have := Finset.inf'_le (fun j : Fin h => typeDist _ (F.type ρ (2*i)) (F.type ρ (2*j)))
        (Finset.mem_univ i)
      rwa [typeDist_self] at this
    have a2 : 0 ≤ φ (F.type ρ (2*i)) := Finset.le_inf' ne _ fun j _ => typeDist_nonneg _ _
    rw [le_antisymm a1 a2, mul_zero]
  have e2 : ρ*δ ≤ ∫ t, φ t ∂F.odd m ρ h := by
    rw [Frame.odd, mix_integral _ fun i => hm _ (by omega)]
    calc ρ*δ = ∑ i : Fin h, m (2*i+1) * (ρ*δ) := by
          rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => m (2*i+1)) h, h2, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (Finset.le_inf' ne _ fun j _ => F.apart hδ ρ (by omega) (by omega) (by omega))
          (hm _ (by omega)).le
  rw [e1, zero_sub, abs_neg]
  have := le_abs_self (∫ t, φ t ∂F.odd m ρ h)
  linarith

/-! ## Reports below the threshold -/

theorem Frame.below (F : Frame c) {M : ℕ} (s : ℕ → ℝ)
    (cancel : ∀ g : Polynomial ℝ, g.natDegree < M-1 → ∑ k ∈ range M, s k * g.eval (param k) = 0)
    (hb : 0 < LostLabels.largest c) (ρ : ℝ) {n : ℕ} (hn : n < LostLabels.largest c * (M-1))
    (x : Fin n → ι) :
    ∑ k ∈ range M, s k * ∑ σ : LostLabels.renamings c, ∏ t, (1 + ρ * F.w k (σ.1 (x t))) = 0 := by
  have e (k : ℕ) : s k * ∑ σ : LostLabels.renamings c, ∏ t, (1 + ρ * F.w k (σ.1 (x t))) =
      ∑ S : Finset (Fin n), ρ^S.card * (s k * sums c (fun j => x (S.equivFin.symm j)) (F.w k)) := by
    simp only [Finset.prod_one_add, Finset.powerset_univ]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Finset.prod_mul_distrib, Finset.prod_const]
    rw [← Finset.mul_sum, sums]
    have (σ : LostLabels.renamings c) : ∏ t ∈ S, F.w k (σ.1 (x t)) =
        ∏ j, F.w k (σ.1 (x (S.equivFin.symm j))) := by
      rw [Equiv.prod_comp S.equivFin.symm fun t => F.w k (σ.1 (x t)),
        Finset.prod_coe_sort S fun t => F.w k (σ.1 (x t))]
    simp only [this]
    ring
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun S _ => ?_
  rw [← Finset.mul_sum]
  obtain ⟨g, dg, eg⟩ := F.poly S.card fun j => x (S.equivFin.symm j)
  have cS : S.card ≤ n := by simpa using Finset.card_le_univ S
  have : g.natDegree < M-1 :=
    dg.trans_lt ((Nat.div_lt_iff_lt_mul hb).mpr (by rw [mul_comm]; exact cS.trans_lt hn))
  simp only [eg]
  rw [cancel g this, mul_zero]

theorem risk_below (b h : ℕ) (hb : 0 < b) (hh : 1 ≤ h) : ∃ a : ℝ, 0 < a ∧
    ∀ (m : ℕ) (_ : 2 ≤ m) (c : Fin m → Fin m), LostLabels.largest c = b → ∀ (n N : ℕ), 1 ≤ N →
      n < b*(2*h-1) → ENNReal.ofReal a ≤ risk (LostLabels.renamings c) h n N := by
  obtain ⟨δ, δ0, hδ⟩ := gap_exists hb (h+h)
  obtain ⟨w, hw, w1, w2, cancel⟩ := weights hh (.inl rfl)
  refine ⟨δ/8, by positivity, fun m hm c hc n N hN hn => ?_⟩
  subst hc
  obtain ⟨F⟩ := frame_exists c (by simpa using hm)
  have sing := singletons (block_separates (c := c) hb)
  let ρ : Set.Icc (0:ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have p1 : IsProbabilityMeasure (F.even w ρ h) := mix_probability _ (fun i => hw _ (by omega)) (by
    rw [← w1, Fin.sum_univ_eq_sum_range (fun i => w (2*i)) h])
  have := Frame.risk_ge F hh hw w1 w2 hδ ρ (n := n) hN (by
    have e (x : Fin n → Fin m) : blurred (F.odd w ρ h) x = blurred (F.even w ρ h) x := by
      have := F.gap (.inl rfl) hw ρ x
      rw [Frame.below F (fun k => (-1)^k * w k) cancel hb ρ (by rwa [← two_mul]) x, mul_zero] at this
      rw [blurred, blurred, ← sub_eq_zero.mp this]
    have a : affinity _ n (F.even w ρ h) (F.odd w ρ h) = 1 := by
      rw [affinity_eq, ← blurred_total n (F.even w ρ h)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [e, Real.sqrt_mul_self (blurred_nonneg _ _)]
    rw [a]
    have : (0:ℝ) ≤ 1/(4*N) := by positivity
    linarith)
  simpa [ρ] using this

/-! ## Weights -/

/-- Probability of one result after a random renaming, for one type. -/
def share (G : Subgroup (Equiv.Perm ι)) {n : ℕ} (x : Fin n → ι) (t : Types G) : ℝ :=
  averageT G x t / Fintype.card G

theorem share_nonneg {G : Subgroup (Equiv.Perm ι)} {n : ℕ} (x : Fin n → ι) (t : Types G) :
    0 ≤ share G x t := by
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  rw [averageT_eq]
  exact mul_nonneg (by positivity) (chance_nonneg _ _)

theorem blurred_mix {G : Subgroup (Equiv.Perm ι)} [MeasurableSingletonClass (Types G)] {l : ℕ}
    {v : Fin l → ℝ} (hv : ∀ i, 0 < v i) (t : Fin l → Types G) {n : ℕ} (x : Fin n → ι) :
    blurred (mix v t) x = ∑ i, v i * share G x (t i) := by
  rw [blurred, mix_integral _ hv, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _

theorem risk_weights (b h : ℕ) (hb : 0 < b) (hh : 2 ≤ h) : ∃ a : ℝ, 0 < a ∧
    ∀ (m : ℕ) (_ : 2 ≤ m) (c : Fin m → Fin m), LostLabels.largest c = b → ∀ (n N : ℕ), 1 ≤ N →
      ENNReal.ofReal (a * (N:ℝ)^(-(1/2:ℝ))) ≤ risk (LostLabels.renamings c) h n N := by
  obtain ⟨δ, δ0, hδ⟩ := gap_exists hb 2
  refine ⟨δ/16, by positivity, fun m hm c hc n N hN => ?_⟩
  subst hc
  obtain ⟨F⟩ := frame_exists c (by simpa using hm)
  have sing := singletons (block_separates (c := c) hb)
  let ρ : Set.Icc (0:ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  set r := (N:ℝ)^(-(1/2:ℝ)) with hr
  have r0 : 0 < r := Real.rpow_pos_of_pos N0 _
  have r1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num)
  have r2 : r^2 = 1/N := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul N0.le]
    norm_num
    rw [Real.rpow_neg_one]
  set t := r/4 with ht
  have t0 : 0 < t := by positivity
  have t1 : t ≤ 1/4 := by linarith
  let T : Fin 2 → Types (LostLabels.renamings c) := fun i => F.type ρ i
  have d : δ ≤ typeDist _ (T 1) (T 0) := by
    have k := F.apart hδ ρ (j := 1) (k := 0) (by norm_num) (by norm_num) (by norm_num)
    rwa [show (ρ:ℝ)*δ = δ from one_mul δ] at k
  have hu (i : Fin 2) : 0 < (![1/2+t, 1/2-t] : Fin 2 → ℝ) i := by
    fin_cases i <;> simp <;> linarith
  have hv (i : Fin 2) : 0 < (![1/2-t, 1/2+t] : Fin 2 → ℝ) i := by
    fin_cases i <;> simp <;> linarith
  set μ := mix ![1/2+t, 1/2-t] T with hμ
  set ν := mix ![1/2-t, 1/2+t] T with hν
  have p1 : IsProbabilityMeasure μ := mix_probability _ hu (by simp; ring)
  have p2 : IsProbabilityMeasure ν := mix_probability _ hv (by simp; ring)
  let φ : C(Types (LostLabels.renamings c), ℝ) := ⟨fun s => typeDist _ s (T 0), dist_continuous _⟩
  have φe (s) : φ s = typeDist _ s (T 0) := rfl
  have aff : 1 - 1/(4*N) ≤ affinity _ n μ ν := by
    rw [affinity_eq]
    have low (x : Fin n → Fin m) : (1 - 1/(4*(N:ℝ)))/2 * (blurred μ x + blurred ν x) ≤
        √(blurred μ x * blurred ν x) := by
      set α := share _ x (T 0) with hα
      set β := share _ x (T 1) with hβ
      have e1 : blurred μ x = (1/2+t)*α + (1/2-t)*β := by
        rw [hμ, blurred_mix hu]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hα, hβ]
      have e2 : blurred ν x = (1/2-t)*α + (1/2+t)*β := by
        rw [hν, blurred_mix hv]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hα, hβ]
      have α0 : 0 ≤ α := share_nonneg _ _
      have β0 : 0 ≤ β := share_nonneg _ _
      have q : 4*t^2 = 1/(4*(N:ℝ)) := by rw [ht, div_pow, r2]; field_simp
      rw [← q]
      have q1 : 4*t^2 ≤ 1 := by nlinarith
      refine Real.le_sqrt_of_sq_le ?_
      rw [e1, e2]
      have s : (1/2+t)*α + (1/2-t)*β + ((1/2-t)*α + (1/2+t)*β) = α+β := by ring
      rw [s, mul_pow]
      have h1 : ((1 - 4*t^2)/2)^2 ≤ 1/4 - t^2 := by nlinarith [sq_nonneg t]
      have h2 : (1/4 - t^2) * (α+β)^2 ≤
          ((1/2+t)*α + (1/2-t)*β) * ((1/2-t)*α + (1/2+t)*β) := by
        nlinarith [mul_nonneg α0 β0, mul_nonneg (sq_nonneg t) (mul_nonneg α0 β0)]
      exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans h2
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun x _ => low x)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, blurred_total, blurred_total]
    ring
  have R := two_points (h := h) hN p1 p2 (mix_atMost hh _ _) (mix_atMost hh _ _) φ
    (fun s s' => by have := typeDist_triangle s s' (T 0); rw [φe, φe]; linarith) aff
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) R
  rw [hμ, hν, mix_integral _ hu, mix_integral _ hv]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, φe, typeDist_self]
  have e : (1/2+t)*0 + (1/2-t)*typeDist _ (T 1) (T 0) - ((1/2-t)*0 + (1/2+t)*typeDist _ (T 1) (T 0)) =
      -(2*t*typeDist _ (T 1) (T 0)) := by ring
  rw [e, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (typeDist_nonneg _ _)), ht]
  have := mul_le_mul_of_nonneg_left d r0.le
  linarith

/-! ## Nearby types -/

theorem exp_le {y : ℝ} (h : |y| ≤ 1/2) : Real.exp (y - 2*y^2) ≤ 1 + y := by
  have h0 := (abs_le.mp h).1
  have h1 := Real.add_one_le_exp (-(y - 2*y^2))
  rw [Real.exp_neg] at h1
  have e0 := Real.exp_pos (y - 2*y^2)
  have h2 : 1 ≤ (1+y) * (-(y - 2*y^2) + 1) := by nlinarith [sq_nonneg y]
  have h3 : 1 ≤ (1+y) * (Real.exp (y - 2*y^2))⁻¹ :=
    h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  rwa [← div_eq_mul_inv, le_div_iff₀ e0, one_mul] at h3

/-- Sum of the densities over all renamings. -/
def Frame.density (F : Frame c) (ρ : ℝ) (k : ℕ) {n : ℕ} (x : Fin n → ι) : ℝ :=
  ∑ σ : LostLabels.renamings c, ∏ t, (1 + ρ * F.w k (σ.1 (x t)))

theorem Frame.density_nonneg (F : Frame c) (ρ : Set.Icc (0:ℝ) 1) (k : ℕ) {n : ℕ} (x : Fin n → ι) :
    0 ≤ Frame.density F ρ k x := Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
  factor_nonneg ρ.2.1 ρ.2.2 (F.small _ _)

theorem Frame.density_ge (F : Frame c) (hc : ∀ k i, ∑ σ : LostLabels.renamings c, F.w k (σ.1 i) = 0)
    {ρ : ℝ} (r0 : 0 ≤ ρ) (r1 : ρ ≤ 1/2) {n : ℕ} (small : n * ρ^2 ≤ 1/4) (k : ℕ) (x : Fin n → ι) :
    (Fintype.card (LostLabels.renamings c) : ℝ) / 2 ≤ Frame.density F ρ k x := by
  have term (σ : LostLabels.renamings c) :
      1/2 * (1 + ρ * ∑ t, F.w k (σ.1 (x t))) ≤ ∏ t, (1 + ρ * F.w k (σ.1 (x t))) := by
    have h1 : Real.exp (-(1/2)) * Real.exp (ρ * ∑ t, F.w k (σ.1 (x t))) ≤
        ∏ t, (1 + ρ * F.w k (σ.1 (x t))) := by
      calc _ ≤ Real.exp (∑ t, (ρ * F.w k (σ.1 (x t)) - 2*(ρ * F.w k (σ.1 (x t)))^2)) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
            have : ∑ t, 2*(ρ * F.w k (σ.1 (x t)))^2 ≤ n * (2*ρ^2) := by
              refine (Finset.sum_le_card_nsmul _ _ (2*ρ^2) fun t _ => ?_).trans (by simp)
              rw [mul_pow]
              have := (sq_le_one_iff_abs_le_one _).mpr (F.small k (σ.1 (x t)))
              nlinarith [sq_nonneg ρ]
            linarith
        _ = ∏ t, Real.exp (ρ * F.w k (σ.1 (x t)) - 2*(ρ * F.w k (σ.1 (x t)))^2) := Real.exp_sum _ _
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun t _ => exp_le (by
            rw [abs_mul, abs_of_nonneg r0]
            exact (mul_le_of_le_one_right r0 (F.small _ _)).trans r1)
    have h2 := Real.add_one_le_exp (-(1/2:ℝ))
    have h3 := Real.add_one_le_exp (ρ * ∑ t, F.w k (σ.1 (x t)))
    have h4 := Real.exp_pos (ρ * ∑ t, F.w k (σ.1 (x t)))
    have h5 := mul_le_mul_of_nonneg_right (by linarith : (1/2:ℝ) ≤ Real.exp (-(1/2))) h4.le
    linarith
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun σ _ => term σ)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  simp only [hc]
  simp
  ring

/-- One of the two sums of densities is not small. -/
theorem Frame.sum_ge (F : Frame c) {h : ℕ} (hh : 0 < h) {m : ℕ → ℝ} (hm : ∀ i < h+h, 0 < m i)
    (h1 : ∑ i ∈ range h, m (2*i) = 1) {ρ : Set.Icc (0:ℝ) 1} (r1 : (ρ:ℝ) ≤ 1/2) {n : ℕ}
    (small : n * (ρ:ℝ)^2 ≤ 1/4) (x : Fin n → ι) :
    min (m 1) (1/2) * Fintype.card (LostLabels.renamings c) ≤
      ∑ i ∈ range h, m (2*i) * Frame.density F ρ (2*i) x +
      ∑ i ∈ range h, m (2*i+1) * Frame.density F ρ (2*i+1) x := by
  have cg : (0:ℝ) ≤ Fintype.card (LostLabels.renamings c) := Nat.cast_nonneg _
  have n1 : 0 ≤ ∑ i ∈ range h, m (2*i) * Frame.density F ρ (2*i) x :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hm _ (by have := Finset.mem_range.mp hi; omega)).le
      (Frame.density_nonneg F ρ _ x)
  have n2 (i) (hi : i ∈ range h) : 0 ≤ m (2*i+1) * Frame.density F ρ (2*i+1) x :=
    mul_nonneg (hm _ (by have := Finset.mem_range.mp hi; omega)).le (Frame.density_nonneg F ρ _ x)
  rcases F.centred with hc | hc
  · have : (Fintype.card (LostLabels.renamings c) : ℝ)/2 ≤
        ∑ i ∈ range h, m (2*i) * Frame.density F ρ (2*i) x := by
      calc _ = ∑ i ∈ range h, m (2*i) * ((Fintype.card (LostLabels.renamings c) : ℝ)/2) := by
            rw [← Finset.sum_mul, h1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
            (Frame.density_ge F hc ρ.2.1 r1 small _ x)
            (hm _ (by have := Finset.mem_range.mp hi; omega)).le
    have a := mul_le_mul_of_nonneg_right (min_le_right (m 1) (1/2)) cg
    have b := Finset.sum_nonneg n2
    linarith
  · have d : Frame.density F ρ 1 x = Fintype.card (LostLabels.renamings c) := by
      simp [Frame.density, hc]
    have b := Finset.single_le_sum n2 (Finset.mem_range.mpr hh)
    simp only [mul_zero, zero_add] at b
    rw [d] at b
    have a := mul_le_mul_of_nonneg_right (min_le_left (m 1) (1/2)) cg
    linarith

theorem sqrt_gap {A B c₀ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h0 : 0 < c₀) (h : c₀ ≤ A + B) :
    A + B - 2*√(A*B) ≤ (A-B)^2 / c₀ := by
  rw [Real.sqrt_mul hA, le_div_iff₀ h0]
  have a := Real.sq_sqrt hA
  have b := Real.sq_sqrt hB
  have a0 := Real.sqrt_nonneg A
  have b0 := Real.sqrt_nonneg B
  set u := √A
  set v := √B
  rw [← a, ← b] at h ⊢
  have e : (u^2 + v^2 - 2*(u*v)) = (u-v)^2 := by ring
  have e2 : (u^2 - v^2)^2 = (u-v)^2 * (u+v)^2 := by ring
  rw [e, e2]
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg a0 b0]) (sq_nonneg _)

theorem Frame.near (F : Frame c) [MeasurableSingletonClass (Types (LostLabels.renamings c))]
    {h : ℕ} (hh : 0 < h) {m : ℕ → ℝ} (hm : ∀ i < h+h, 0 < m i)
    (h1 : ∑ i ∈ range h, m (2*i) = 1) (h2 : ∑ i ∈ range h, m (2*i+1) = 1)
    (cancel : ∀ g : Polynomial ℝ, g.natDegree < h+h-1 →
        ∑ k ∈ range (h+h), (-1)^k * m k * g.eval (param k) = 0)
    (hb : 0 < LostLabels.largest c) {ρ : Set.Icc (0:ℝ) 1} (r1 : (ρ:ℝ) ≤ 1/2) {n : ℕ}
    (small : n * (ρ:ℝ)^2 ≤ 1/4) :
    1 - 8/3 / min (m 1) (1/2) * (n * (ρ:ℝ)^2)^(LostLabels.largest c * (h+h-1)) ≤
      affinity _ n (F.even m ρ h) (F.odd m ρ h) := by
  set c₀ := min (m 1) (1/2) with hc₀
  have c0 : 0 < c₀ := lt_min (hm 1 (by omega)) (by norm_num)
  have cg : (0:ℝ) < Fintype.card (LostLabels.renamings c) := by exact_mod_cast Fintype.card_pos
  set g : ℝ := (Fintype.card (LostLabels.renamings c) : ℝ) with hg
  have p1 : IsProbabilityMeasure (F.even m ρ h) := mix_probability _ (fun i => hm _ (by omega)) (by
    rw [← h1, Fin.sum_univ_eq_sum_range (fun i => m (2*i)) h])
  have p2 : IsProbabilityMeasure (F.odd m ρ h) := mix_probability _ (fun i => hm _ (by omega)) (by
    rw [← h2, Fin.sum_univ_eq_sum_range (fun i => m (2*i+1)) h])
  let P (x : Fin n → ι) : ℝ := ∏ t, F.p (x t)
  let A (x : Fin n → ι) : ℝ := ∑ i ∈ range h, m (2*i) * Frame.density F ρ (2*i) x
  let B (x : Fin n → ι) : ℝ := ∑ i ∈ range h, m (2*i+1) * Frame.density F ρ (2*i+1) x
  have P0 (x) : 0 ≤ P x := Finset.prod_nonneg fun _ _ => F.pos _
  have A0 (x) : 0 ≤ A x := Finset.sum_nonneg fun i hi =>
    mul_nonneg (hm _ (by have := Finset.mem_range.mp hi; omega)).le (Frame.density_nonneg F ρ _ x)
  have B0 (x) : 0 ≤ B x := Finset.sum_nonneg fun i hi =>
    mul_nonneg (hm _ (by have := Finset.mem_range.mp hi; omega)).le (Frame.density_nonneg F ρ _ x)
  have eA (x) : blurred (F.even m ρ h) x = P x / g * A x := by
    rw [blurred, Frame.even, mix_integral _ fun i => hm _ (by omega),
      Fin.sum_univ_eq_sum_range (fun i => m (2*i) * averageT _ x (F.type ρ (2*i))) h, ← hg,
      div_mul_eq_mul_div, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [F.average]
    simp only [P, Frame.density]
    ring
  have eB (x) : blurred (F.odd m ρ h) x = P x / g * B x := by
    rw [blurred, Frame.odd, mix_integral _ fun i => hm _ (by omega),
      Fin.sum_univ_eq_sum_range (fun i => m (2*i+1) * averageT _ x (F.type ρ (2*i+1))) h, ← hg,
      div_mul_eq_mul_div, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [F.average]
    simp only [P, Frame.density]
    ring
  have mom := F.moment (N := h+h) (fun k => (-1)^k * m k) cancel hb ρ (n := n) small
  rw [weights_abs (.inl rfl) hm h1 h2] at mom
  have AB (x : Fin n → ι) : ∑ k ∈ range (h+h), (-1)^k * m k *
      ∑ σ : LostLabels.renamings c, ∏ t, (1 + (ρ:ℝ) * F.w k (σ.1 (x t))) = A x - B x := by
    simp only [mul_assoc]
    exact LostLabels.split_sum (fun k => m k * Frame.density F ρ k x) (.inl rfl)
  simp only [AB] at mom
  have pt (x) : blurred (F.even m ρ h) x + blurred (F.odd m ρ h) x -
      2*√(blurred (F.even m ρ h) x * blurred (F.odd m ρ h) x) ≤
      1/(g^2*c₀) * (P x * (A x - B x)^2) := by
    have s := sqrt_gap (A0 x) (B0 x) (mul_pos c0 cg) (Frame.sum_ge F hh hm h1 r1 small x)
    have Pg : 0 ≤ P x / g := div_nonneg (P0 x) cg.le
    rw [eA, eB, show P x / g * A x * (P x / g * B x) = (P x / g)^2 * (A x * B x) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Pg]
    calc _ = P x / g * (A x + B x - 2*√(A x * B x)) := by ring
      _ ≤ P x / g * ((A x - B x)^2 / (c₀*g)) := mul_le_mul_of_nonneg_left s Pg
      _ = _ := by field_simp
  have total := Finset.sum_le_sum fun x (_ : x ∈ (univ : Finset (Fin n → ι))) => pt x
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, blurred_total, blurred_total,
    ← Finset.mul_sum, ← Finset.mul_sum, ← affinity_eq] at total
  have t2 := total.trans (mul_le_mul_of_nonneg_left mom (by positivity))
  have e : 1/(g^2*c₀) * (4/3 * (g*2)^2 * (n * (ρ:ℝ)^2)^(LostLabels.largest c * (h+h-1))) =
      2 * (8/3 / c₀ * (n * (ρ:ℝ)^2)^(LostLabels.largest c * (h+h-1))) := by
    field_simp
    ring
  rw [e] at t2
  linarith

theorem risk_near (b h : ℕ) (hb : 0 < b) (hh : 1 ≤ h) : ∃ a : ℝ, 0 < a ∧
    ∀ (m : ℕ) (_ : 2 ≤ m) (c : Fin m → Fin m), LostLabels.largest c = b → ∀ (n N : ℕ),
      1 ≤ n → 1 ≤ N → ENNReal.ofReal (a * ((n:ℝ)^(-(1/2:ℝ)) * (N:ℝ)^(-(1/((2*(b*(2*h-1)) : ℕ):ℝ))))) ≤
        risk (LostLabels.renamings c) h n N := by
  obtain ⟨δ, δ0, hδ⟩ := gap_exists hb (h+h)
  obtain ⟨w, hw, w1, w2, cancel⟩ := weights hh (.inl rfl)
  set c₀ := min (w 1) (1/2) with hc₀
  have c0 : 0 < c₀ := lt_min (hw 1 (by omega)) (by norm_num)
  have c1 : c₀ ≤ 1/2 := min_le_right _ _
  set s := 3*c₀/32 with hs
  have s0 : 0 < s := by positivity
  have s1 : s ≤ 1/2 := by linarith
  refine ⟨s*δ/8, by positivity, fun m hm c hc n N hn hN => ?_⟩
  subst hc
  obtain ⟨F⟩ := frame_exists c (by simpa using hm)
  have sing := singletons (block_separates (c := c) hb)
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  set L := LostLabels.largest c * (2*h-1) with hL
  have L0 : 0 < L := Nat.mul_pos hb (by omega)
  set r := (n:ℝ)^(-(1/2:ℝ)) with hr
  have r0 : 0 < r := Real.rpow_pos_of_pos n0 _
  have r1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
  have r2 : n * r^2 = 1 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul n0.le]
    norm_num
    rw [Real.rpow_neg_one, mul_inv_cancel₀ n0.ne']
  set u := (N:ℝ)^(-(1/((2*L : ℕ):ℝ))) with hu
  have u0 : 0 < u := Real.rpow_pos_of_pos N0 _
  have u1 : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN)
    (by rw [neg_nonpos]; positivity)
  have u2 : (u^2)^L = 1/N := by
    rw [← pow_mul, hu, ← Real.rpow_natCast, ← Real.rpow_mul N0.le, neg_mul,
      one_div_mul_cancel (by positivity), Real.rpow_neg_one, one_div]
  have ru : r*u ≤ 1 := by nlinarith
  have ru0 : 0 < r*u := by positivity
  let ρ : Set.Icc (0:ℝ) 1 := ⟨s*(r*u), by positivity, by nlinarith⟩
  have ρs : (ρ:ℝ) ≤ 1/2 := by change s*(r*u) ≤ 1/2; nlinarith
  have q : (n:ℝ) * (ρ:ℝ)^2 = s^2*u^2 := by
    change n * (s*(r*u))^2 = _
    linear_combination (s^2*u^2) * r2
  have uu : u^2 ≤ 1 := pow_le_one₀ u0.le u1
  have ss : s^2 ≤ s := by nlinarith
  have small : (n:ℝ) * (ρ:ℝ)^2 ≤ 1/4 := by
    rw [q]
    have : s^2 ≤ 1/4 := by nlinarith
    nlinarith [sq_nonneg s]
  have nr := Frame.near F hh hw w1 w2 cancel hb ρs small
  have R := Frame.risk_ge F hh hw w1 w2 hδ ρ (n := n) hN (by
    refine le_trans ?_ nr
    rw [← hc₀, ← two_mul, ← hL, q, mul_pow, u2]
    have h1 : (s^2)^L ≤ s := (pow_le_of_le_one (sq_nonneg _) (ss.trans (by linarith)) L0.ne').trans ss
    have h2 : 8/3 / c₀ * ((s^2)^L * (1/N)) ≤ 8/3 / c₀ * (s * (1/N)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
    have h3 : 8/3 / c₀ * (s * (1/N)) = 1/(4*(N:ℝ)) := by rw [hs]; field_simp; norm_num
    linarith)
  refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) R
  change _ = s*(r*u)*δ/8
  ring

/-! ## Constants for all block structures -/

theorem least_of (m : ℕ) (f : ℕ → ℝ) (hf : ∀ b, 0 < b → 0 < f b) :
    ∃ a, 0 < a ∧ ∀ b, 0 < b → b ≤ m → a ≤ f b := by
  induction m with
  | zero => exact ⟨1, one_pos, fun b h1 h2 => by omega⟩
  | succ m ih =>
    obtain ⟨a, a0, ha⟩ := ih
    refine ⟨min a (f (m+1)), lt_min a0 (hf _ (by omega)), fun b h1 h2 => ?_⟩
    rcases Nat.lt_or_ge m b with k | k
    · obtain rfl : b = m+1 := by omega
      exact min_le_right _ _
    · exact (min_le_left _ _).trans (ha b h1 k)

theorem largest_le {m : ℕ} (c : Fin m → Fin m) : LostLabels.largest c ≤ m :=
  Finset.sup_le fun i _ => (Finset.card_le_univ _).trans (by simp)

/-- The order of the risk. -/
def rate (b h n N : ℕ) : ℝ :=
  if h = 1 then (n:ℝ)^(-(1/2:ℝ)) * (N:ℝ)^(-(1/((2*b : ℕ):ℝ)))
  else (N:ℝ)^(-(1/2:ℝ)) + (n:ℝ)^(-(1/2:ℝ)) * (N:ℝ)^(-(1/((2*(b*(2*h-1)) : ℕ):ℝ)))

theorem lower (m h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h) : ∃ a : ℝ, 0 < a ∧ ∀ (c : Fin m → Fin m)
    (n N : ℕ), LostLabels.largest c * (2*h-1) ≤ n → 1 ≤ N →
      ENNReal.ofReal (a * rate (LostLabels.largest c) h n N) ≤ risk (LostLabels.renamings c) h n N := by
  have near : ∀ b, ∃ a : ℝ, 0 < b → 0 < a ∧ ∀ (m : ℕ) (_ : 2 ≤ m) (c : Fin m → Fin m),
      LostLabels.largest c = b → ∀ (n N : ℕ), 1 ≤ n → 1 ≤ N →
      ENNReal.ofReal (a * ((n:ℝ)^(-(1/2:ℝ)) * (N:ℝ)^(-(1/((2*(b*(2*h-1)) : ℕ):ℝ))))) ≤
        risk (LostLabels.renamings c) h n N := fun b => by
    by_cases hb : 0 < b
    · obtain ⟨a, h⟩ := risk_near b h hb hh
      exact ⟨a, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hb⟩
  have weight : ∀ b, ∃ a : ℝ, 0 < b → 0 < a ∧ (2 ≤ h → ∀ (m : ℕ) (_ : 2 ≤ m) (c : Fin m → Fin m),
      LostLabels.largest c = b → ∀ (n N : ℕ), 1 ≤ N →
      ENNReal.ofReal (a * (N:ℝ)^(-(1/2:ℝ))) ≤ risk (LostLabels.renamings c) h n N) := fun b => by
    by_cases hb : 0 < b
    · by_cases h2 : 2 ≤ h
      · obtain ⟨a, a0, h⟩ := risk_weights b h hb h2
        exact ⟨a, fun _ => ⟨a0, fun _ => h⟩⟩
      · exact ⟨1, fun _ => ⟨one_pos, fun h => absurd h h2⟩⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose f hf using near
  choose g hg using weight
  obtain ⟨a, a0, ha⟩ := least_of m f fun b hb => (hf b hb).1
  obtain ⟨d, d0, hd⟩ := least_of m g fun b hb => (hg b hb).1
  refine ⟨min a d / 2, by have := lt_min a0 d0; positivity, fun c n N hn hN => ?_⟩
  have hb := largest_pos c ⟨0, by omega⟩
  have hn1 : 1 ≤ n := le_trans (Nat.mul_pos hb (by omega)) hn
  have m0 := lt_min a0 d0
  have x0 : 0 ≤ (n:ℝ)^(-(1/2:ℝ)) *
      (N:ℝ)^(-(1/((2*(LostLabels.largest c*(2*h-1)) : ℕ):ℝ))) := by positivity
  have y0 : 0 ≤ (N:ℝ)^(-(1/2:ℝ)) := by positivity
  have r1 := (hf _ hb).2 m hm c rfl n N hn1 hN
  have b1 := mul_le_mul_of_nonneg_right
    ((min_le_left a d).trans (ha _ hb (largest_le c))) x0
  by_cases h1 : h = 1
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) r1
    refine le_trans ?_ b1
    rw [rate, ite_eq_left h1]
    subst h1
    simp only [Nat.mul_one, Nat.reduceSub] at x0 ⊢
    have := mul_nonneg m0.le x0
    linarith
  · have r2 := (hg _ hb).2 (by omega) m hm c rfl n N hN
    have b2 := mul_le_mul_of_nonneg_right
      ((min_le_right a d).trans (hd _ hb (largest_le c))) y0
    rw [rate, ite_eq_right h1]
    set X := (n:ℝ)^(-(1/2:ℝ)) * (N:ℝ)^(-(1/((2*(LostLabels.largest c*(2*h-1)) : ℕ):ℝ)))
    set Y := (N:ℝ)^(-(1/2:ℝ))
    rcases le_total X Y with k | k
    · refine le_trans (ENNReal.ofReal_le_ofReal (le_trans ?_ b2)) r2
      have := mul_le_mul_of_nonneg_left k m0.le
      linarith
    · refine le_trans (ENNReal.ofReal_le_ofReal (le_trans ?_ b1)) r1
      have := mul_le_mul_of_nonneg_left k m0.le
      linarith

theorem below (m h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h) : ∃ a : ℝ, 0 < a ∧ ∀ (c : Fin m → Fin m)
    (n N : ℕ), n < LostLabels.largest c * (2*h-1) → 1 ≤ N →
      ENNReal.ofReal a ≤ risk (LostLabels.renamings c) h n N := by
  have H : ∀ b, ∃ a : ℝ, 0 < b → 0 < a ∧ ∀ (m : ℕ) (_ : 2 ≤ m) (c : Fin m → Fin m),
      LostLabels.largest c = b → ∀ (n N : ℕ), 1 ≤ N → n < b*(2*h-1) →
      ENNReal.ofReal a ≤ risk (LostLabels.renamings c) h n N := fun b => by
    by_cases hb : 0 < b
    · obtain ⟨a, h⟩ := risk_below b h hb hh
      exact ⟨a, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose f hf using H
  obtain ⟨a, a0, ha⟩ := least_of m f fun b hb => (hf b hb).1
  refine ⟨a, a0, fun c n N hn hN => ?_⟩
  have hb := largest_pos c ⟨0, by omega⟩
  exact (ENNReal.ofReal_le_ofReal (ha _ hb (largest_le c))).trans
    ((hf _ hb).2 m hm c rfl n N hN hn)

end LostRisk
