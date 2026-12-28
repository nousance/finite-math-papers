module

public import Review.LostFitProof.Final
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

/-!
# Equal group sizes under a budget of trials
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostBudget
open LostSample LostTypes LostRisk LostStable LostMove LostFit

variable {ι : Type*} [Fintype ι]

/-- The least risk over all common group sizes n and numbers N of groups with nN ≤ T. -/
def riskEqual (G : Subgroup (Equiv.Perm ι)) (h T : ℕ) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (N : ℕ) (_ : 1 ≤ n ∧ 1 ≤ N ∧ n*N ≤ T), risk G h n N

/-- T^(-1/2) for h = 1 and T^(-L/(4L-2)) for h ≥ 2, where L = b(2h-1). -/
def rateEqual (b h T : ℕ) : ℝ :=
  if h = 1 then (T:ℝ)^(-(1/2:ℝ))
  else (T:ℝ)^(-(((b*(2*h-1) : ℕ):ℝ)/(4*((b*(2*h-1) : ℕ):ℝ)-2)))

theorem law_total (G : Subgroup (Equiv.Perm ι)) (n N : ℕ) (μ : Measure (Types G))
    [IsProbabilityMeasure μ] :
    ∑ d : Fin N → Quotient (reportSetoid G n), ∏ j, ∫ t, chance G (d j).out t ∂μ = 1 :=
  draws_total (P := fun r : Quotient (reportSetoid G n) => ∫ t, chance G r.out t ∂μ) (report_total n μ) N

theorem risk_le_one [Nonempty ι] (G : Subgroup (Equiv.Perm ι)) [MeasurableSingletonClass (Types G)]
    (h n N : ℕ) : risk G h n N ≤ 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let p : Simplex ι := ⟨Pi.single i₀ 1, fun i => by
    by_cases h : i = i₀
    · subst h; simp
    · simp [Pi.single_eq_of_ne h], by simp⟩
  refine iInf₂_le_of_le (fun _ => Measure.dirac (typeOf G p)) (fun _ => inferInstance)
    (iSup₂_le fun μ ⟨pμ, S, _, hS⟩ => ?_)
  have L0 (d : Fin N → Quotient (reportSetoid G n)) : 0 ≤ ∏ j, ∫ t, chance G (d j).out t ∂μ :=
    Finset.prod_nonneg fun _ _ => report_nonneg _ _
  calc _ ≤ ∑ d : Fin N → Quotient (reportSetoid G n),
        ENNReal.ofReal (∏ j, ∫ t, chance G (d j).out t ∂μ) * 1 := by
        refine Finset.sum_le_sum fun d _ => mul_le_mul_right ?_ _
        have := wasserstein_atoms (ν := Measure.dirac (typeOf G p)) (S := {typeOf G p}) hS (
          (ae_dirac_iff (p := fun x => x ∈ ({typeOf G p} : Finset (Types G))) (by
            simp only [Finset.mem_singleton]; exact measurableSet_singleton _)).mpr (by simp)) (M := 1) fun a _ b _ => typeDist_le_one a b
        rwa [ENNReal.ofReal_one] at this
    _ = 1 := by
        simp only [mul_one]
        rw [← ENNReal.ofReal_sum_of_nonneg fun d _ => L0 d, law_total, ENNReal.ofReal_one]

/-- The two terms of the risk are balanced by their product. -/
theorem balance {n N T : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) (hT : n*N ≤ T) {L : ℝ} (hL : 1 ≤ L) :
    (T:ℝ)^(-(L/(4*L-2))) ≤ (N:ℝ)^(-(1/2:ℝ)) + (n:ℝ)^(-(1/2:ℝ)) * (N:ℝ)^(-(1/(2*L))) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have T1 : (n:ℝ)*N ≤ T := by exact_mod_cast hT
  have l0 : 0 < 2*L-1 := by linarith
  have l1 : 2*L-1 ≠ 0 := l0.ne'
  have L0 : 0 < L := by linarith
  set α := (L-1)/(2*L-1) with hα
  set β := L/(2*L-1) with hβ
  have α0 : 0 ≤ α := div_nonneg (by linarith) l0.le
  have β0 : 0 ≤ β := by positivity
  have αβ : α + β = 1 := by rw [hα, hβ, ← add_div, div_eq_one_iff_eq l1]; ring
  have w : L/(4*L-2) = β/2 := by rw [hβ, show 4*L-2 = 2*(2*L-1) by ring]; field_simp
  set x := (N:ℝ)^(-(1/2:ℝ)) with hx
  set y := (n:ℝ)^(-(1/2:ℝ)) * (N:ℝ)^(-(1/(2*L))) with hy
  have x0 : 0 ≤ x := by positivity
  have y0 : 0 ≤ y := by positivity
  have g := Real.geom_mean_le_arith_mean2_weighted α0 β0 x0 y0 αβ
  have e : x^α * y^β = ((n:ℝ)*N)^(-(β/2)) := by
    rw [hx, hy, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul N0.le,
      ← Real.rpow_mul N0.le, ← Real.rpow_mul n0.le, Real.mul_rpow n0.le N0.le, mul_left_comm,
      ← Real.rpow_add N0]
    congr 2
    · ring
    · rw [hα, hβ]; field_simp; ring
  rw [w]
  calc _ ≤ ((n:ℝ)*N)^(-(β/2)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) T1 (by linarith)
    _ ≤ α*x + β*y := by rw [← e]; exact g
    _ ≤ 1*x + 1*y := add_le_add (mul_le_mul_of_nonneg_right (by linarith) x0)
        (mul_le_mul_of_nonneg_right (by linarith) y0)
    _ = _ := by ring

/-- A choice of the group size that balances the two terms. -/
theorem choose_size {T : ℕ} (hT : 1 ≤ T) {L : ℕ} (hL : 3 ≤ L) (big : L^3 ≤ T) :
    ∃ n N : ℕ, 1 ≤ n ∧ 1 ≤ N ∧ n*N ≤ T ∧ L ≤ n ∧
      (N:ℝ)^(-(1/2:ℝ)) + (n:ℝ)^(-(1/2:ℝ)) * (N:ℝ)^(-(1/(2*(L:ℝ)))) ≤
        6 * (T:ℝ)^(-((L:ℝ)/(4*L-2))) := by
  have T0 : (0:ℝ) < T := by exact_mod_cast hT
  have T1 : (1:ℝ) ≤ T := by exact_mod_cast hT
  have L3 : (3:ℝ) ≤ L := by exact_mod_cast hL
  have l0 : 0 < 2*(L:ℝ)-1 := by linarith
  have l1 : 2*(L:ℝ)-1 ≠ 0 := l0.ne'
  have L0 : (0:ℝ) < L := by linarith
  set α := ((L:ℝ)-1)/(2*L-1) with hα
  have α1 : 1/3 ≤ α := by rw [hα, div_le_div_iff₀ (by norm_num) l0]; linarith
  have α2 : α ≤ 1 := by rw [hα, div_le_one l0]; linarith
  set s := (T:ℝ)^α with hs
  have s0 : 0 < s := by positivity
  have s1 : 1 ≤ s := Real.one_le_rpow T1 (by linarith)
  have Ls : (L:ℝ) ≤ s := by
    have b : ((L:ℝ)^3) ≤ T := by exact_mod_cast big
    calc (L:ℝ) = ((L:ℝ)^3)^(1/3:ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul L0.le]; norm_num
      _ ≤ (T:ℝ)^(1/3:ℝ) := Real.rpow_le_rpow (by positivity) b (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le T1 α1
  have sT : s ≤ T := by
    calc s ≤ (T:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le T1 α2
      _ = T := Real.rpow_one _
  set n := ⌈s⌉₊ with hn
  have n1 : s ≤ n := Nat.le_ceil _
  have n2 : (n:ℝ) ≤ 2*s := by
    have := Nat.ceil_lt_add_one s0.le
    linarith
  have nT : n ≤ T := Nat.ceil_le.mpr sT
  have npos : 1 ≤ n := by exact_mod_cast s1.trans n1
  have n0 : (0:ℝ) < n := by exact_mod_cast npos
  have Npos : 1 ≤ T/n := Nat.div_pos nT npos
  have N0 : (0:ℝ) < ((T/n : ℕ):ℝ) := by exact_mod_cast Npos
  have N1 : (T:ℝ)/(4*s) ≤ ((T/n : ℕ):ℝ) := by
    have h1 := Nat.div_add_mod T n
    have h2 := Nat.mod_lt T npos
    have : T ≤ 2 * n * (T/n) := by nlinarith
    have : (T:ℝ) ≤ 2 * n * ((T/n : ℕ):ℝ) := by exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨n, T/n, npos, Npos, Nat.mul_div_le T n, by exact_mod_cast Ls.trans n1, ?_⟩
  have Ts : (T:ℝ)/(4*s) = (T:ℝ)^(1-α) / 4 := by
    rw [Real.rpow_sub T0, Real.rpow_one, ← hs]; field_simp
  have q0 : (0:ℝ) < (T:ℝ)^(1-α) / 4 := by positivity
  have low {e : ℝ} (e0 : 0 ≤ e) (e1 : e ≤ 1/2) :
      ((T/n : ℕ):ℝ)^(-e) ≤ 2 * (T:ℝ)^(-((1-α)*e)) := by
    rw [Ts] at N1
    refine (Real.rpow_le_rpow_of_nonpos q0 N1 (by linarith)).trans ?_
    rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul T0.le, mul_neg,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4), div_inv_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (4:ℝ)^e ≤ 4^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) e1
      _ = 2 := by
        rw [show (4:ℝ) = 2^(2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have a1 := low (e := 1/2) (by norm_num) le_rfl
  have a2 := low (e := 1/(2*(L:ℝ))) (by positivity)
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  have a3 : (n:ℝ)^(-(1/2:ℝ)) ≤ (T:ℝ)^(-(α/2)) := by
    refine (Real.rpow_le_rpow_of_nonpos s0 n1 (by norm_num)).trans (le_of_eq ?_)
    rw [hs, ← Real.rpow_mul T0.le]; congr 1; ring
  have αc : 1-α = L/(2*(L:ℝ)-1) := by
    rw [hα, eq_div_iff l1, sub_mul, div_mul_cancel₀ _ l1]; ring
  have w1 : (1-α)*(1/2) = (L:ℝ)/(4*L-2) := by
    rw [αc, show 4*(L:ℝ)-2 = (2*L-1)*2 by ring, div_mul_div_comm, mul_one]
  have w2 : α/2 + (1-α)*(1/(2*(L:ℝ))) = (L:ℝ)/(4*L-2) := by
    have : (1-α)*(1/(2*(L:ℝ))) = 1/((2*L-1)*2) := by
      rw [αc, div_mul_div_comm, div_eq_div_iff (mul_ne_zero l1 (by positivity)) (mul_ne_zero l1 two_ne_zero)]
      ring
    rw [this, hα, div_div, ← add_div, show 4*(L:ℝ)-2 = (2*L-1)*2 by ring]
    congr 1; ring
  rw [w1] at a1
  have a4 : (n:ℝ)^(-(1/2:ℝ)) * ((T/n : ℕ):ℝ)^(-(1/(2*(L:ℝ)))) ≤ 2 * (T:ℝ)^(-((L:ℝ)/(4*L-2))) := by
    refine (mul_le_mul a3 a2 (by positivity) (by positivity)).trans (le_of_eq ?_)
    rw [mul_left_comm, ← Real.rpow_add T0, ← neg_add, w2]
  have : (0:ℝ) ≤ (T:ℝ)^(-((L:ℝ)/(4*L-2))) := by positivity
  linarith

theorem equal_sizes (m h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h) : ∃ a C : ℝ, 0 < a ∧ ∀ (c : Fin m → Fin m)
    (T : ℕ), 1 ≤ T →
      ENNReal.ofReal (a * rateEqual (LostLabels.largest c) h T) ≤ riskEqual (LostLabels.renamings c) h T ∧
      riskEqual (LostLabels.renamings c) h T ≤ ENNReal.ofReal (C * rateEqual (LostLabels.largest c) h T) := by
  have ne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨a₁, C₁, a10, H⟩ := order m h hm hh
  obtain ⟨a₂, a20, H2⟩ := LostRisk.below m h hm hh
  let Q := (m*(2*h-1))^3
  refine ⟨min a₁ a₂, 6*max C₁ 0 + Q, lt_min a10 a20, fun c T hT => ?_⟩
  have hb := largest_pos c ⟨0, by omega⟩
  have bm := largest_le c
  have sing := singletons (block_separates (c := c) hb)
  set b := LostLabels.largest c with hbdef
  set L := b*(2*h-1) with hL
  have L1 : 1 ≤ L := Nat.mul_pos hb (by omega)
  have LR : (1:ℝ) ≤ L := by exact_mod_cast L1
  have T0 : (0:ℝ) < T := by exact_mod_cast hT
  have T1 : (1:ℝ) ≤ T := by exact_mod_cast hT
  have LQ : L^3 ≤ Q := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ bm) 3
  obtain ⟨w, w0, w1, hw⟩ : ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ rateEqual b h T = (T:ℝ)^(-w) := by
    unfold rateEqual
    split_ifs
    · exact ⟨1/2, by norm_num, by norm_num, rfl⟩
    · refine ⟨(L:ℝ)/(4*L-2), div_nonneg (by linarith) (by linarith), ?_, rfl⟩
      rw [div_le_one (by linarith)]; linarith
  have r0 : 0 < rateEqual b h T := by rw [hw]; positivity
  have r1 : rateEqual b h T ≤ 1 := by
    rw [hw]; exact Real.rpow_le_one_of_one_le_of_nonpos T1 (by linarith)
  have cast : ((2*(b*(2*h-1)) : ℕ):ℝ) = 2*(L:ℝ) := by rw [← hL, Nat.cast_mul]; norm_num
  constructor
  · refine le_iInf fun n => le_iInf fun N => le_iInf fun ⟨hn, hN, hnN⟩ => ?_
    rcases Nat.lt_or_ge n L with lt | ge
    · refine (ENNReal.ofReal_le_ofReal ?_).trans (H2 c n N lt hN)
      calc _ ≤ a₂ * 1 := mul_le_mul (min_le_right _ _) r1 r0.le a20.le
        _ = a₂ := mul_one _
    · refine (ENNReal.ofReal_le_ofReal ?_).trans (H c n N ge hN).1
      refine mul_le_mul (min_le_left _ _) ?_ r0.le a10.le
      have n0 : (0:ℝ) < n := by exact_mod_cast hn
      have N0 : (0:ℝ) < N := by exact_mod_cast hN
      rw [rateEqual, rate]
      split_ifs with h1
      · have T2 : (n:ℝ)*N ≤ T := by exact_mod_cast hnN
        have b1 : (1:ℝ) ≤ b := by exact_mod_cast hb
        calc (T:ℝ)^(-(1/2:ℝ)) ≤ ((n:ℝ)*N)^(-(1/2:ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) T2 (by norm_num)
          _ = (n:ℝ)^(-(1/2:ℝ)) * (N:ℝ)^(-(1/2:ℝ)) := Real.mul_rpow n0.le N0.le
          _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left (power_le hN ?_) (by positivity)
            rw [neg_le_neg_iff]
            exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by push_cast; linarith)
      · have := balance hn hN hnN LR
        rw [cast]
        exact this
  · have C0 : 0 ≤ max C₁ 0 := le_max_right _ _
    have fin {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) (hnN : n*N ≤ T) (Ln : L ≤ n)
        (k : rate b h n N ≤ 6 * rateEqual b h T) :
        riskEqual (LostLabels.renamings c) h T ≤
          ENNReal.ofReal ((6*max C₁ 0 + Q) * rateEqual b h T) := by
      refine (iInf_le_of_le n (iInf_le_of_le N (iInf_le_of_le ⟨hn, hN, hnN⟩ (H c n N Ln hN).2))).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have p0 : 0 ≤ rate b h n N := by unfold rate; split_ifs <;> positivity
      calc _ ≤ max C₁ 0 * rate b h n N := mul_le_mul_of_nonneg_right (le_max_left _ _) p0
        _ ≤ max C₁ 0 * (6 * rateEqual b h T) := mul_le_mul_of_nonneg_left k C0
        _ ≤ _ := by
          have : 0 ≤ (Q:ℝ) * rateEqual b h T := by positivity
          linarith
    rcases Nat.lt_or_ge T (L^3) with lt | ge
    · have one : riskEqual (LostLabels.renamings c) h T ≤ risk (LostLabels.renamings c) h 1 1 :=
        iInf_le_of_le 1 (iInf_le_of_le 1 (iInf_le _ ⟨le_rfl, le_rfl, by omega⟩))
      refine (one.trans (risk_le_one _ h 1 1)).trans ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have TQ : (T:ℝ) ≤ Q := by exact_mod_cast lt.le.trans LQ
      have : 1 ≤ Q * rateEqual b h T := by
        rw [hw, Real.rpow_neg T0.le, ← div_eq_mul_inv, one_le_div (by positivity)]
        calc (T:ℝ)^w ≤ (T:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le T1 w1
          _ = T := Real.rpow_one _
          _ ≤ _ := TQ
      have : 0 ≤ 6*max C₁ 0 * rateEqual b h T := by positivity
      linarith
    · by_cases h1 : h = 1
      · refine fin hT le_rfl (by omega) ((Nat.le_self_pow (by norm_num) L).trans ge) ?_
        rw [rate, rateEqual, ite_eq_left h1, ite_eq_left h1]
        have : (0:ℝ) ≤ (T:ℝ)^(-(1/2:ℝ)) := by positivity
        simp only [Nat.cast_one, Real.one_rpow, mul_one]
        linarith
      · have L3 : 3 ≤ L := by
          have : 1*3 ≤ b*(2*h-1) := Nat.mul_le_mul hb (by omega)
          omega
        obtain ⟨n, N, hn, hN, hnN, Ln, k⟩ := choose_size hT L3 ge
        refine fin hn hN hnN Ln ?_
        rw [rate, rateEqual, ite_eq_right h1, ite_eq_right h1]
        rw [cast]
        exact k

end LostBudget
