module

public import Review.BlocksDesignProof.Random

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Theorem 4.5 from the labelled estimator -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Design
open Rates Fit Transfer

theorem power_scale {c a : ℝ} (c0 : 0 < c) (c1 : c ≤ 1) (a0 : 0 ≤ a) (a1 : a ≤ 1/2) {N M : ℝ}
    (N0 : 0 < N) (h : c * N ≤ M) : M^(-a) ≤ c^(-(1/2:ℝ)) * N^(-a) := by
  calc M^(-a) ≤ (c*N)^(-a) := Real.rpow_le_rpow_of_nonpos (by positivity) h (by linarith)
    _ = c^(-a) * N^(-a) := Real.mul_rpow c0.le N0.le
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge c0 c1 (by linarith)) (by positivity)

/-- The rate changes by a constant factor when the number of groups does. -/
theorem rate_scale {c : ℝ} (c0 : 0 < c) (c1 : c ≤ 1) {h n N M : ℕ} (hh : 1 ≤ h) (hN : 1 ≤ N)
    (l : c * N ≤ M) : LostRisk.rate 1 h n M ≤ c^(-(1/2:ℝ)) * LostRisk.rate 1 h n N := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have n0 : 0 ≤ (n:ℝ)^(-(1/2:ℝ)) := by positivity
  have e : 1/((2*(1*(2*h-1)) : ℕ):ℝ) ≤ 1/2 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    exact_mod_cast (by omega : 2 ≤ 2*(1*(2*h-1)))
  unfold LostRisk.rate
  split_ifs
  · have := power_scale c0 c1 (a := 1/((2*1 : ℕ):ℝ)) (by positivity) (by norm_num) N0 l
    calc _ ≤ (n:ℝ)^(-(1/2:ℝ)) * (c^(-(1/2:ℝ)) * (N:ℝ)^(-(1/((2*1 : ℕ):ℝ)))) :=
          mul_le_mul_of_nonneg_left this n0
      _ = _ := by ring
  · have t1 := power_scale c0 c1 (a := 1/2) (by norm_num) le_rfl N0 l
    have t2 := mul_le_mul_of_nonneg_left (power_scale c0 c1 (by positivity) e N0 l) n0
    refine (add_le_add t1 t2).trans (le_of_eq (by ring))

/-- N groups for every block: the lower bound. -/
theorem balanced_lower (m b : ℕ) (hb : 2 ≤ b) (hm : b < m) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : Kind (Fin m), R = lost ∨ R = pooled → ∀ n N : ℕ, 2*h-1 ≤ n → 1 ≤ N →
      ∀ T : Data (Fin m) b n N → Measure (Fin m → ℝ), estimator R T →
        ∃ μ, isLaw μ ∧ atMost h μ ∧ ENNReal.ofReal (c * LostRisk.rate 1 h n N) ≤ error T μ := by
  obtain ⟨a, a0, ha⟩ := lower_any m h (by omega) hh
  have K0 : 0 < m.choose b := Nat.choose_pos hm.le
  have K1 : (1:ℝ) ≤ m.choose b := by exact_mod_cast K0
  have K2 : (0:ℝ) < m.choose b := by linarith
  set z := ((m.choose b:ℝ)⁻¹)^(-(1/2:ℝ)) with hz
  have z0 : 0 < z := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨a / z, by positivity, fun R hR n N hn hN T hT => ?_⟩
  obtain ⟨μ, lμ, aμ, l⟩ := ha R (kept_kind hR) b n N hm.le hn hN T hT
  refine ⟨μ, lμ, aμ, (ENNReal.ofReal_le_ofReal ?_).trans l⟩
  have := rate_scale (c := (m.choose b:ℝ)⁻¹) (by positivity) (inv_le_one_of_one_le₀ K1) (n := n) hh
    (N := m.choose b * N) (M := N) (Nat.mul_pos K0 hN) (by push_cast; field_simp; exact le_rfl)
  rw [div_mul_eq_mul_div, div_le_iff₀ z0]
  calc a * LostRisk.rate 1 h n N ≤ a * (z * LostRisk.rate 1 h n (m.choose b * N)) :=
        mul_le_mul_of_nonneg_left this a0.le
    _ = _ := by ring

/-- The rate for random blocks. -/
def drawnRate (ρ : ℝ) (h n N : ℕ) : ℝ :=
  if h = 1 then (n:ℝ)^(-(1/2:ℝ)) * (N:ℝ)^(-(1/2:ℝ)) + ρ^N
  else (N:ℝ)^(-(1/2:ℝ)) + (n:ℝ)^(-(1/2:ℝ)) * (N:ℝ)^(-(1/((4*h-2 : ℕ):ℝ)))

theorem unit_most {ι : Type*} [Fintype ι] (i : ι) : atMost 1 (Measure.dirac (Pi.single i 1 : ι → ℝ)) :=
  ⟨{Pi.single i 1}, by simp, by rw [ae_dirac_eq]; simp⟩

theorem rate_one (n N : ℕ) : LostRisk.rate 1 1 n N = (n:ℝ)^(-(1/2:ℝ)) * (N:ℝ)^(-(1/2:ℝ)) := by
  rw [LostRisk.rate, if_pos rfl]; norm_num

theorem rate_many {h : ℕ} (h1 : h ≠ 1) (hh : 1 ≤ h) (n N : ℕ) : LostRisk.rate 1 h n N =
    (N:ℝ)^(-(1/2:ℝ)) + (n:ℝ)^(-(1/2:ℝ)) * (N:ℝ)^(-(1/((4*h-2 : ℕ):ℝ))) := by
  rw [LostRisk.rate, if_neg h1, show 2*(1*(2*h-1)) = 4*h-2 by omega]

theorem random_lower (m b : ℕ) (hb : 2 ≤ b) (hm : b < m) (w : Blk (Fin m) b → ℝ) (hw : weights w)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : Kind (Fin m), R = lost ∨ R = pooled → ∀ n N : ℕ, 2*h-1 ≤ n → 1 ≤ N →
      ∀ T : Drawn (Fin m) b n N → Measure (Fin m → ℝ), drawnEstimator R T →
        ∃ μ, isLaw μ ∧ atMost h μ ∧
          ENNReal.ofReal (c * drawnRate (together w) h n N) ≤ drawnError w T μ := by
  obtain ⟨a, a0, ha⟩ := drawn_lower m h (by omega) hh
  refine ⟨min a (1/2) / 2, by positivity, fun R hR n N hn hN T hT => ?_⟩
  obtain ⟨μ, lμ, aμ, l⟩ := ha R (kept_kind hR) b w hw n N hn hN T hT
  have r0 := rate_nonneg 1 h n N
  by_cases h1 : h = 1
  · subst h1
    have ρ0 := pow_nonneg (together_nonneg hw) N
    rw [rate_one] at l r0
    set r := (n:ℝ)^(-(1/2:ℝ)) * (N:ℝ)^(-(1/2:ℝ)) with hr
    rw [drawnRate, if_pos rfl, ← hr]
    have s0 : 0 < min a (1/2) := by positivity
    by_cases big : together w ^ N ≤ r
    · refine ⟨μ, lμ, aμ, (ENNReal.ofReal_le_ofReal ?_).trans l⟩
      calc min a (1/2) / 2 * (r + together w ^ N) ≤ min a (1/2) / 2 * (2*r) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = min a (1/2) * r := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (min_le_left _ _) r0
    · have ne : Nonempty {p : Fin m × Fin m // p.1 ≠ p.2} :=
        ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩⟩
      obtain ⟨p, hp⟩ := exists_eq_ciSup_of_finite
        (f := fun p : {p : Fin m × Fin m // p.1 ≠ p.2} => hidden w p.1.1 p.1.2)
      have k := hidden_lower hw hR p.2 (n := n) hT
      change hidden w p.1.1 p.1.2 = together w at hp
      rw [hp] at k
      have le : min a (1/2) / 2 * (r + together w ^ N) ≤ together w ^ N / 2 := by
        have := not_le.mp big
        calc _ ≤ min a (1/2) / 2 * (2 * together w ^ N) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = min a (1/2) * together w ^ N := by ring
          _ ≤ 1/2 * together w ^ N := mul_le_mul_of_nonneg_right (min_le_right _ _) ρ0
          _ = _ := by ring
      by_contra no
      push Not at no
      have e1 := (no _ (unit_law p.1.1) (unit_most _)).trans_le (ENNReal.ofReal_le_ofReal le)
      have e2 := (no _ (unit_law p.1.2) (unit_most _)).trans_le (ENNReal.ofReal_le_ofReal le)
      have := k.trans_lt (ENNReal.add_lt_add e1 e2)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at this
      exact lt_irrefl _ this
  · rw [rate_many h1 hh] at l r0
    refine ⟨μ, lμ, aμ, (ENNReal.ofReal_le_ofReal ?_).trans l⟩
    rw [drawnRate, if_neg h1]
    refine mul_le_mul_of_nonneg_right ?_ r0
    have := min_le_left a (1/2)
    linarith

/-- Random blocks: one estimator for all h. -/
theorem random_upper [Nonempty ι] [Fintype ι] {b : ℕ} (hb : 2 ≤ b) (hm : b < Fintype.card ι)
    (input : ∀ B : {B : Finset ι // B.card = b}, LabelledFit (Option {i // i ∉ B.1}))
    (w : Blk ι b → ℝ) (hw : weights w) :
    ∃ C : ℕ → ℝ, ∀ R : Kind ι, R = lost ∨ R = pooled → ∀ n N : ℕ, 1 ≤ n → 1 ≤ N →
      ∃ T : Drawn ι b n N → Measure (ι → ℝ), drawnEstimator R T ∧
        ∀ h, 1 ≤ h → 2*h < bound (Fintype.card ι) b → 2*h-1 ≤ n → ∀ μ, isLaw μ → atMost h μ →
          drawnError w T μ ≤ ENNReal.ofReal (C h * drawnRate (together w) h n N) := by
  obtain ⟨p, p0, p1, hp, hi⟩ := exists_least hw hm
  obtain ⟨C, C0, hC⟩ := balanced_upper hb hm.le input
  set D := (p/2)^(-(1/2:ℝ)) with hD
  have D0 : 0 ≤ D := by positivity
  set A := 2 * (Fintype.card ι * (√(2/p) + 2/p^2)) with hA
  have A0 : 0 ≤ A := by positivity
  set A' := (Fintype.card ι : ℝ)^2 with hA'
  set K := Fintype.card (Blk ι b) * (2/p^2) with hK
  have K0 : 0 ≤ K := by positivity
  refine ⟨fun h => C h * D + (A + A' + K), fun R hR n N hn hN => ?_⟩
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have N1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  set M := ⌈N * (p/2)⌉₊ with hM
  have M1 : 1 ≤ M := Nat.one_le_ceil_iff.mpr (by positivity)
  have Mge : p/2 * N ≤ M := by rw [mul_comm]; exact Nat.le_ceil _
  obtain ⟨T, eT, hT⟩ := hC R hR n M hn M1
  refine ⟨patched T single, patched_estimator eT (single_estimator hR n N), fun h h1 h2 h3 μ lμ aμ => ?_⟩
  have v0 (β : Fin N → Blk ι b) : 0 ≤ ∏ j, w (β j) := Finset.prod_nonneg fun j _ => (hw.1 _).le
  have ρ0 := pow_nonneg (together_nonneg hw) N
  have first : error T μ ≤ ENNReal.ofReal (C h * D * LostRisk.rate 1 h n N) := by
    refine (hT h h1 h2 h3 μ lμ aμ).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (rate_scale (half_pos p0) (by linarith) h1 hN Mge) (C0 h)
  have r0 := rate_nonneg 1 h n N
  have dr : LostRisk.rate 1 h n N ≤ drawnRate (together w) h n N := by
    unfold drawnRate
    split_ifs with k
    · subst k; rw [rate_one]; linarith
    · rw [rate_many k h1]
  have second : (∑ β : Fin N → Blk ι b, if full M β then 0 else ENNReal.ofReal (∏ j, w (β j)) *
      ∑ y : Fin N → Fin n → ι, ENNReal.ofReal (LostSample.draws (one μ) y) *
        wasserstein (single (pair β y)) μ) ≤
        ENNReal.ofReal ((A + A' + K) * drawnRate (together w) h n N) := by
    by_cases k : h = 1
    · subst k
      -- one type
      obtain ⟨Z, cZ, z⟩ := aμ
      obtain ⟨q, hq, rfl⟩ : ∃ q ∈ simplex ι, μ = Measure.dirac q := by
        have := lμ.1
        obtain ⟨q, hqZ, hqs⟩ := (z.and lμ.2).exists
        have hZ : Z = {q} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hqZ, fun r hr => Finset.card_le_one.mp cZ r hr q hqZ⟩
        refine ⟨q, hqs, ?_⟩
        have ae : ∀ᵐ x ∂μ, x = q := z.mono fun x hx => by rw [hZ] at hx; simpa using hx
        have mq : (Measure.dirac q : Measure (ι → ℝ)) {q}ᶜ = 0 := by simp
        refine LostPrinciple.eq_of_atoms (Z := {q})
          (ae.mono fun x hx => Finset.mem_singleton.mpr hx) (by rw [ae_dirac_eq]; simp) fun x hx => ?_
        obtain rfl : x = q := by simpa using hx
        have c0 : μ ({x} : Set (ι → ℝ))ᶜ = 0 := ae_iff.mp ae
        have : μ {x} = 1 := (prob_compl_eq_zero_iff (measurableSet_singleton x)).mp c0
        simp [Measure.real, this]
      refine le_trans ?_ ((single_error hw p0 hi hn hN hq).trans (ENNReal.ofReal_le_ofReal ?_))
      · rw [drawnError_eq hw (dirac_law hq)]
        refine Finset.sum_le_sum fun β _ => ?_
        split_ifs
        · exact zero_le
        · exact le_rfl
      · rw [drawnRate, if_pos rfl]
        have x0 : 0 ≤ (n:ℝ)^(-(1/2:ℝ)) * (N:ℝ)^(-(1/2:ℝ)) := by positivity
        have A'0 : 0 ≤ A' := by positivity
        nlinarith [mul_nonneg A0 ρ0, mul_nonneg A'0 x0, mul_nonneg K0 x0, mul_nonneg K0 ρ0]
    · have few : ∑ β : Fin N → Blk ι b with ¬ full M β, ∏ j, w (β j) ≤ K * (1/N) := by
        have each (B : Blk ι b) := few_tail hw {B} p0 (by simpa using hp B) hN
        calc _ ≤ ∑ β : Fin N → Blk ι b, ∑ B, if ((univ.filter fun j => β j ∈ ({B} : Finset (Blk ι b))).card : ℝ) <
              N * (p/2) then ∏ j, w (β j) else 0 := by
              rw [Finset.sum_filter]
              refine Finset.sum_le_sum fun β _ => ?_
              have nn : ∀ B ∈ (univ : Finset (Blk ι b)), (0:ℝ) ≤ if ((univ.filter fun j => β j ∈
                  ({B} : Finset (Blk ι b))).card : ℝ) < N * (p/2) then ∏ j, w (β j) else 0 := fun B _ => by
                split_ifs
                · exact v0 β
                · exact le_rfl
              split_ifs with f
              · exact Finset.sum_nonneg nn
              · unfold full at f
                push Not at f
                obtain ⟨B, hB⟩ := f
                refine le_trans (le_of_eq ?_) (Finset.single_le_sum nn (mem_univ B))
                rw [if_pos]
                have := Nat.lt_ceil.mp hB
                simpa [times] using this
          _ = ∑ B : Blk ι b, ∑ β : Fin N → Blk ι b with ((univ.filter fun j => β j ∈
                ({B} : Finset (Blk ι b))).card : ℝ) < N * (p/2), ∏ j, w (β j) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun B _ => (Finset.sum_filter _ _).symm
          _ ≤ ∑ _B : Blk ι b, 2 / (p^2 * N) := Finset.sum_le_sum fun B _ => each B
          _ = _ := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hK]
              field_simp
      calc _ ≤ ∑ β : Fin N → Blk ι b, if ¬ full M β then ENNReal.ofReal (∏ j, w (β j)) else 0 := by
            refine Finset.sum_le_sum fun β _ => ?_
            by_cases f : full M β
            · simp [f]
            · rw [if_neg f, if_pos f]
              refine mul_le_of_le_one_right zero_le ?_
              rw [← draws_ofReal lμ n N]
              exact Finset.sum_le_sum fun y _ => mul_le_of_le_one_right zero_le
                (wasserstein_le_one (dirac_law (nearest_mem _)) lμ)
        _ = ENNReal.ofReal (∑ β : Fin N → Blk ι b with ¬ full M β, ∏ j, w (β j)) := by
            rw [← Finset.sum_filter, ENNReal.ofReal_sum_of_nonneg fun β _ => v0 β]
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal (few.trans ?_)
            have x1 : 1/(N:ℝ) ≤ drawnRate (together w) h n N := by
              rw [drawnRate, if_neg k, one_div, ← Real.rpow_neg_one]
              refine (Real.rpow_le_rpow_of_exponent_le N1 (by norm_num : (-1:ℝ) ≤ -(1/2))).trans ?_
              exact le_add_of_nonneg_right (by positivity)
            have d0 := r0.trans dr
            have A'0 : 0 ≤ A' := by positivity
            calc K * (1/N) ≤ K * drawnRate (together w) h n N := mul_le_mul_of_nonneg_left x1 K0
              _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) d0
  refine (patched_error hw lμ T single).trans ((add_le_add first second).trans ?_)
  have d0 := r0.trans dr
  have A'0 : 0 ≤ A' := by positivity
  rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (C0 h) D0) r0) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left dr (mul_nonneg (C0 h) D0)
  rw [add_mul (C h * D)]
  linarith

end Design
end ChangingBlocks
