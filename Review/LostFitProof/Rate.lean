module

public import Review.LostFitProof.Upper
public import Review.LostRiskProof.Lower

@[expose] public section

/-!
# The expected error of the fit has the order of the risk
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostFit
open LostSample LostTypes LostRisk LostStable LostMove

variable {ι κ : Type*} [Fintype ι]

/-- Contribution of untypical observations for one type. -/
theorem odd_one {G : Subgroup (Equiv.Perm ι)} [MeasurableSingletonClass (Types G)] {n N : ℕ}
    (hn : 1 ≤ n) (hN : 1 ≤ N) {μ : Measure (Types G)} [IsProbabilityMeasure μ] {T : Finset (Types G)}
    (hμ : ∀ᵐ x ∂μ, x ∈ T) {β : (Fin N → {s // s ∈ T} × Quotient (reportSetoid G n)) → ℝ}
    (β0 : ∀ x, 0 ≤ β x) (β1 : ∀ x, β x ≤ 1) {P : ℝ} (P0 : 0 ≤ P) (hβ : mean μ T n β ≤ P / (N:ℝ)^3) :
    mean μ T n (fun x => β x * (1/√n * (N:ℝ)^(1/8:ℝ) +
      ∑ i, typeDist G (seen G hn (given x i)) (types x i))) ≤
        1/√n * ((2*P + Fintype.card ι) * (1/√N)) := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have N1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have r0 : (0:ℝ) < √N := Real.sqrt_pos.mpr N0
  have r1 : (1:ℝ) ≤ √N := by rw [Real.one_le_sqrt]; exact N1
  have rr : √(N:ℝ)*√N = N := Real.mul_self_sqrt N0.le
  have s0 : (0:ℝ) < √n := Real.sqrt_pos.mpr n0
  have ss : √(n:ℝ)*√n = n := Real.mul_self_sqrt n0.le
  set lam := 1/√(n:ℝ) * (N*√N) with hl
  have l0 : 0 < lam := by positivity
  have pt (x : Fin N → {s // s ∈ T} × Quotient (reportSetoid G n)) :
      β x * (1/√n * (N:ℝ)^(1/8:ℝ) + ∑ i, typeDist G (seen G hn (given x i)) (types x i)) ≤
      (1/√n * (N:ℝ)^(1/8:ℝ) + N * (lam/2)) * β x +
        1/(2*lam) * ∑ i, typeDist G (seen G hn (given x i)) (types x i)^2 := by
    have one (i : Fin N) : β x * typeDist G (seen G hn (given x i)) (types x i) ≤
        lam/2 * β x + 1/(2*lam) * typeDist G (seen G hn (given x i)) (types x i)^2 := by
      set y := typeDist G (seen G hn (given x i)) (types x i)
      have sq : (0:ℝ) ≤ (lam * β x - y)^2 / (2*lam) := by positivity
      have e : (lam * β x - y)^2 / (2*lam) = lam/2 * (β x * β x) - β x * y + 1/(2*lam)*y^2 := by
        field_simp; ring
      have : lam/2 * (β x * β x) ≤ lam/2 * β x :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (β0 x) (β1 x)) (by positivity)
      linarith
    have := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin N))) => one i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum] at this
    rw [mul_add]
    linarith
  refine (mean_mono pt).trans ?_
  rw [mean_add, mean_mul, mean_mul, mean_sum]
  have sq : ∑ i : Fin N, mean μ T n (fun x => typeDist G (seen G hn (given x i)) (types x i)^2) ≤
      N * (Fintype.card ι * (1/n)) := by
    refine (Finset.sum_le_sum fun i _ => places_square hn hμ i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have p1 : (N:ℝ)^(1/8:ℝ) ≤ N*N*√N := by
    calc _ ≤ (N:ℝ)^(1:ℝ) := power_le hN (by norm_num)
      _ = N*1*1 := by rw [Real.rpow_one]; ring
      _ ≤ _ := by gcongr
  have mβ : 0 ≤ mean μ T n β := Finset.sum_nonneg fun x _ =>
    mul_nonneg (draws_nonneg (joint_nonneg μ T n) x) (β0 x)
  have a1 : (1/√n * (N:ℝ)^(1/8:ℝ) + N * (lam/2)) * mean μ T n β ≤ 1/√n * (3/2*(P*(1/√N))) := by
    calc _ ≤ (1/√n * (N*N*√N) + N * (lam/2)) * (P/(N:ℝ)^3) := by gcongr
      _ = 1/√n * (3/2*(P*(√N/N))) := by rw [hl]; field_simp; ring
      _ = _ := by
        have : √(N:ℝ)/N = 1/√N := by rw [div_eq_div_iff N0.ne' r0.ne', one_mul, rr]
        rw [this]
  have a2 : 1/(2*lam) * ∑ i : Fin N, mean μ T n (fun x =>
      typeDist G (seen G hn (given x i)) (types x i)^2) ≤ 1/√n * (1/2*(Fintype.card ι*(1/√N))) := by
    refine (mul_le_mul_of_nonneg_left sq (by positivity)).trans (le_of_eq ?_)
    have : 1/(n:ℝ) = 1/√n * (1/√n) := by rw [div_mul_div_comm, ss, one_mul]
    rw [hl, this]
    field_simp
  refine (add_le_add a1 a2).trans ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have b1 : 0 ≤ P*(1/√(N:ℝ)) := by positivity
  have b2 : 0 ≤ (Fintype.card ι:ℝ)*(1/√(N:ℝ)) := by positivity
  linarith

/-- The fit attains the rate. -/
theorem fit_rate (c : ι → κ) (hb : 0 < LostLabels.largest c) {h : ℕ} (hh : 1 ≤ h) {C₀ : ℝ}
    (C00 : 0 ≤ C₀) (ctl : Controlled (LostLabels.renamings c) C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n N : ℕ) (hn : 1 ≤ n), LostLabels.largest c * (2*h-1) ≤ n → 1 ≤ N →
    ∀ (q : (Fin N → Quotient (reportSetoid (LostLabels.renamings c) n)) →
        Fin N → Types (LostLabels.renamings c)),
      (∀ d, Fits hn (1/√n * (N:ℝ)^(1/8:ℝ)) (threshold N) (1/√N) d (q d)) →
    ∀ (μ : Measure (Types (LostLabels.renamings c))), IsProbabilityMeasure μ →
      LostPrinciple.atMost h μ →
      ∑ d : Fin N → Quotient (reportSetoid (LostLabels.renamings c) n),
        ENNReal.ofReal (∏ j, law μ n (d j)) * wasserstein _ (equal (q d)) μ ≤
          ENNReal.ofReal (C * rate (LostLabels.largest c) h n N) := by
  set b := LostLabels.largest c with hbdef
  obtain ⟨C₁, C10, hC₁⟩ := good_error c hb hh
  set L := b*(2*h-1) with hL
  have L1 : 1 ≤ L := Nat.mul_pos hb (by omega)
  set P := rare (Fintype.card ι) h C₀ with hP
  have P0 : 0 ≤ P := by rw [hP, rare]; positivity
  set A := C₁ * (1026 + h*(16*(2*h)) + 2*C₀ + 2*h) + (2*P + Fintype.card ι) + (C₁*h + P) with hA
  have A0 : 0 ≤ A := by positivity
  refine ⟨A, A0, fun n N hn hbn hN q fit μ pμ ⟨T, cT, hμ⟩ => ?_⟩
  have sing := singletons (block_separates (c := c) hb)
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have r0 : (0:ℝ) < √N := Real.sqrt_pos.mpr N0
  have h0 : (0:ℝ) < h := by exact_mod_cast hh
  have LR : (1:ℝ) ≤ L := by exact_mod_cast L1
  have δ0 : (0:ℝ) < 1/√n := by have := Real.sqrt_pos.mpr n0; positivity
  set δ := 1/√(n:ℝ) with hδ
  set u := (N:ℝ)^(-(1/((2*L : ℕ):ℝ))) with hu
  have u0 : 0 < u := Real.rpow_pos_of_pos N0 _
  have t0 := threshold_pos hN
  have εu : (1/√(N:ℝ))^(1/(L:ℝ)) = u := by
    rw [root_power, ← Real.rpow_mul N0.le, hu]
    congr 1
    push_cast
    field_simp
  have ε_le : 1/√(N:ℝ) ≤ u := by
    rw [root_power]
    refine power_le hN ?_
    rw [neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by push_cast; linarith)
  let B (x : Fin N → {s // s ∈ T} × Quotient (reportSetoid (LostLabels.renamings c) n)) : ℝ :=
    ∑ s ∈ T, |(equal (types x)).real {s} - μ.real {s}|
  let η (x : Fin N → {s // s ∈ T} × Quotient (reportSetoid (LostLabels.renamings c) n)) : ℝ :=
    discrepancy _ n (frequency (given x)) (law μ n)
  have B0 (x) : 0 ≤ B x := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have η0 (x) : 0 ≤ η x := disc_nonneg _ _ _
  let O := oddities (N := N) hn μ T h
  let β (x : Fin N → {s // s ∈ T} × Quotient (reportSetoid (LostLabels.renamings c) n)) : ℝ :=
    min 1 (O x)
  let M (x : Fin N → {s // s ∈ T} × Quotient (reportSetoid (LostLabels.renamings c) n)) : ℝ :=
    if h = 1 then δ * (N:ℝ)^(1/8:ℝ) + ∑ i, typeDist _ (seen _ hn (given x i)) (types x i) else 1
  let W := 1026 + (h:ℝ)*(16*(2*h))
  let Φ (x : Fin N → {s // s ∈ T} × Quotient (reportSetoid (LostLabels.renamings c) n)) : ℝ :=
    C₁ * B x + C₁*(δ*u) * (W + 2*√N * (η x + B x))
  have Φ0 (x) : 0 ≤ Φ x := by
    have := B0 x
    have := η0 x
    positivity
  have β0 (x) : 0 ≤ β x := le_min zero_le_one (typical hn hh hN cT hμ x).1
  have M0 (x) : 0 ≤ M x := by
    simp only [M]
    split_ifs
    · exact add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => typeDist_nonneg _ _)
    · exact zero_le_one
  have pt (x) : wasserstein _ (equal (q (given x))) μ ≤ ENNReal.ofReal (Φ x + β x * M x) := by
    obtain ⟨_, mis, odd | ⟨close, small⟩⟩ := typical hn hh hN cT hμ x
    · -- untypical observations
      have e : β x = 1 := min_eq_left odd
      have := equal_prob hN (q (given x))
      refine (wasserstein_atoms (M := M x) hμ (equal_mem (S := univ.image (q (given x))) fun i =>
        Finset.mem_image_of_mem _ (Finset.mem_univ i)) fun a ha s hs => ?_).trans
          (ENNReal.ofReal_le_ofReal (by rw [e, one_mul]; exact le_add_of_nonneg_left (Φ0 x)))
      simp only [M]
      split_ifs with h1
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        have es : s = types x i := Finset.card_le_one.mp (h1 ▸ cT) _ hs _ (x i).1.2
        have a1 := (fit (given x)).close i
        have a2 := typeDist_triangle (q (given x) i) (seen _ hn (given x i)) (types x i)
        rw [typeDist_comm (q (given x) i) (seen _ hn (given x i))] at a2
        have a3 := Finset.single_le_sum (f := fun i => typeDist _ (seen _ hn (given x i)) (types x i))
          (fun i _ => typeDist_nonneg _ _) (Finset.mem_univ i)
        rw [es]
        linarith
      · exact typeDist_le_one _ _
    · -- typical observations
      refine (hC₁ n N hn hbn hN _ _ _ (by positivity) (by positivity) μ pμ T cT hμ (given x) (types x)
        (q (given x)) (fun i => (x i).1.2) close small (fit _)).trans (ENNReal.ofReal_le_ofReal ?_)
      have R : (if h = 1 then δ * (N:ℝ)^(1/8:ℝ) * threshold N^2 else δ * (N:ℝ)^(1/8:ℝ) * threshold N) ≤
          δ*u*1024 := by
        split_ifs with h1
        · have : L = b := by rw [hL, h1]; omega
          have i := inside_one hN hb
          rw [← this] at i
          calc _ = δ * ((N:ℝ)^(1/8:ℝ) * threshold N^2) := by ring
            _ ≤ δ * (1024 * u) := mul_le_mul_of_nonneg_left i δ0.le
            _ = _ := by ring
        · have L2 : 2 ≤ L := by
            have : 1*2 ≤ b*(2*h-1) := Nat.mul_le_mul hb (by omega)
            omega
          have i := inside_more hN L2
          have : 0 ≤ δ*u := by positivity
          calc _ = δ * ((N:ℝ)^(1/8:ℝ) * threshold N) := by ring
            _ ≤ δ * (32 * u) := mul_le_mul_of_nonneg_left i δ0.le
            _ = δ*u*32 := by ring
            _ ≤ _ := by linarith
      have Y : (2*misfit (given x) (types x) + 1/√N)^(1/(L:ℝ)) ≤ u * (2 + 2*√N*(η x + B x)) := by
        have m0 : 0 ≤ misfit (given x) (types x) := disc_nonneg _ _ _
        refine (Real.rpow_le_rpow (by positivity) (z := 1/(L:ℝ)) (y := 2*(η x + B x) + 1/√N) (by
          change misfit (given x) (types x) ≤ η x + B x at mis
          linarith) (by positivity)).trans ?_
        refine (below_line (y₀ := 1/√N) (by positivity) (by rw [div_le_one (by linarith)]; exact LR)
          (add_nonneg (mul_nonneg two_pos.le (add_nonneg (η0 x) (B0 x))) (by positivity))
          (by positivity)).trans (le_of_eq ?_)
        rw [εu]
        congr 1
        field_simp
        ring
      have fw : ∑ k ∈ Finset.Ico 1 h, (2*threshold N)^(1/((b * (2*k) : ℕ):ℝ)) ≤ u * (h*(16*(2*h))) := by
        calc _ ≤ ∑ _k ∈ Finset.Ico 1 h, 16*(2*h) * u := Finset.sum_le_sum fun k hk =>
              fewer hb (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2 hN
          _ = ((h-1 : ℕ):ℝ) * (16*(2*h) * u) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ h * (16*(2*h) * u) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le h 1) (by positivity)
          _ = _ := by ring
      refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (β0 x) (M0 x)))
      have YS := mul_le_mul_of_nonneg_left (add_le_add Y fw) δ0.le
      calc _ ≤ C₁ * (B x + δ*u*1024 + δ * (u * (2 + 2*√N*(η x + B x)) + u * (h*(16*(2*h))))) := by
            refine mul_le_mul_of_nonneg_left ?_ C10
            exact add_le_add (add_le_add le_rfl R) YS
        _ = _ := by simp only [Φ, W]; ring
  refine (mean_error hμ hN q (fun x => add_nonneg (Φ0 x) (mul_nonneg (β0 x) (M0 x))) pt).trans
    (ENNReal.ofReal_le_ofReal ?_)
  -- means
  have EB : mean μ T n B ≤ h * (1/√N) := by
    refine (weights_mean hn hμ hN).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast cT) (by positivity)
  have Eη : mean μ T n η ≤ C₀ * (1/√N) := by
    have := (ctl n N hn hN μ pμ).1
    rw [← mean_given hμ] at this
    rw [mul_one_div]
    exact this
  have Eβ : mean μ T n β ≤ P/(N:ℝ)^3 :=
    (mean_mono fun x => min_le_right _ _).trans (oddities_mean ctl hh hn hN cT hμ)
  have EΦ : mean μ T n Φ ≤ C₁ * mean μ T n B + δ*u*(C₁ * (W + 2*C₀ + 2*h)) := by
    simp only [Φ]
    rw [mean_add, mean_mul, mean_mul, mean_add, mean_const hn hμ, mean_mul, mean_add]
    refine add_le_add le_rfl ?_
    have k : √(N:ℝ) * (mean μ T n η + mean μ T n B) ≤ C₀ + h := by
      have := mul_le_mul_of_nonneg_left (add_le_add Eη EB) r0.le
      refine this.trans (le_of_eq ?_)
      field_simp
    have := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ C₁*(δ*u)*2)
    calc _ = C₁*(δ*u)*W + C₁*(δ*u)*2*(√N * (mean μ T n η + mean μ T n B)) := by ring
      _ ≤ C₁*(δ*u)*W + C₁*(δ*u)*2*(C₀+h) := by linarith
      _ = _ := by ring
  rw [mean_add]
  have δu : 0 ≤ δ*u := by positivity
  have δe : (n:ℝ)^(-(1/2:ℝ)) = δ := root_power.symm
  have X1 : 0 ≤ C₁ * (W + 2*C₀ + 2*h) := by positivity
  have X2 : 0 ≤ C₁*h + P := by positivity
  have X3 : 0 ≤ 2*P + (Fintype.card ι:ℝ) := by positivity
  have Ae : A = C₁ * (W + 2*C₀ + 2*h) + (2*P + Fintype.card ι) + (C₁*h + P) := rfl
  by_cases h1 : h = 1
  · have LL : L = b := by rw [hL, h1]; omega
    have r : rate b h n N = δ*u := by rw [rate, ite_eq_left h1, δe, hu, LL]
    have eB : mean μ T n B = 0 := by
      have : B = fun _ => 0 := funext fun x => weights_one hN hμ (h1 ▸ cT) fun i => (x i).1.2
      rw [this, mean_const hn hμ]
    have eM : mean μ T n (fun x => β x * M x) ≤ δ * ((2*P + Fintype.card ι) * (1/√N)) := by
      simp only [M, h1, ite_true]
      exact odd_one hn hN hμ β0 (fun x => min_le_left _ _) P0 Eβ
    have eM' : δ * ((2*P + Fintype.card ι) * (1/√N)) ≤ δ*u*(2*P + Fintype.card ι) := by
      calc _ ≤ δ * ((2*P + Fintype.card ι) * u) := by gcongr
        _ = _ := by ring
    rw [eB, mul_zero, zero_add] at EΦ
    rw [r, Ae]
    have := mul_nonneg X2 δu
    linarith
  · have r : rate b h n N = 1/√N + δ*u := by rw [rate, ite_eq_right h1, δe, hu, root_power]
    have eM : mean μ T n (fun x => β x * M x) ≤ P * (1/√N) := by
      simp only [M, h1, ite_false, mul_one]
      refine Eβ.trans ?_
      rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le r0 ?_) P0
      have N1 : (1:ℝ) ≤ N := by exact_mod_cast hN
      calc √(N:ℝ) ≤ N := by
            rw [Real.sqrt_le_left (by linarith)]
            nlinarith
        _ ≤ (N:ℝ)^3 := le_self_pow₀ N1 (by norm_num)
    rw [r, Ae]
    have e1 := mul_le_mul_of_nonneg_left EB C10
    have a1 := mul_nonneg X2 δu
    have a2 := mul_nonneg X3 δu
    have a3 := mul_nonneg X1 (by positivity : 0 ≤ 1/√(N:ℝ))
    have a4 := mul_nonneg X3 (by positivity : 0 ≤ 1/√(N:ℝ))
    linarith

end LostFit
