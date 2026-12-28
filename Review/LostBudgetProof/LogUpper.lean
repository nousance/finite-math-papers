module

public import Review.LostBudgetProof.GridMean
public import Review.LostBudgetProof.TwoFinal

@[expose] public section

/-!
# Groups of all sizes: the least risk is at most of order √(log(2T)/T)
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostBudget
open LostSample LostTypes LostRisk LostStable LostMove LostFit

variable {ι κ : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)}

/-- Two sets of groups: the first for the candidates, the second for the fit. -/
abbrev twice (L J : ℕ) : Grid J ⊕ Grid J → ℕ
  | .inl p => len L J p
  | .inr p => len L J p

/-- The frequencies of one level after the replacement of the trials. -/
def levelData {L J : ℕ} (d : ∀ p : Grid J, Quotient (reportSetoid G (len L J p))) (l : ℕ) :
    Quotient (reportSetoid G (L*4^(J-l))) → ℝ :=
  if h : l < J+1 then turnedFrequency (N := 4^l) (fun k => d ⟨⟨l, h⟩, k⟩) else fun _ => 0

theorem levelData_eq {L J : ℕ} (d : ∀ p : Grid J, Quotient (reportSetoid G (len L J p))) (l : Fin (J+1)) :
    levelData d (l:ℕ) = turnedFrequency (N := 4^(l:ℕ)) (fun k => d ⟨l, k⟩) := by
  rw [levelData, dite_eq_left l.2]

/-- The mean error of the frequencies of one level. -/
theorem level_error [Nonempty ι] [MeasurableSingletonClass (Types G)] {μ : Measure (Types G)}
    [IsProbabilityMeasure μ] {S : Finset (Types G)} {L J : ℕ} (hL : 1 ≤ L) (hμ : ∀ᵐ x ∂μ, x ∈ S)
    (l : Fin (J+1)) : expect μ S (len L J) (fun ω => acc J l * discrepancy G (L*4^(J-(l:ℕ)))
      (levelData (fun p => (ω p).2) l) (smoothLaw μ (L*4^(J-(l:ℕ))))) ≤ 184 * Fintype.card ι * (1/2^J) := by
  simp only [levelData_eq]
  rw [expect_mul, expect_level hL hμ l fun d => discrepancy G (L*4^(J-(l:ℕ))) (turnedFrequency d)
    (smoothLaw μ (L*4^(J-(l:ℕ))))]
  have a := mean_turned (n := L*4^(J-(l:ℕ))) (N := 4^(l:ℕ)) hμ (Nat.mul_pos hL (by positivity))
    (Nat.one_le_pow _ _ (by norm_num))
  refine (mul_le_mul_of_nonneg_left a (acc_pos J l).le).trans (le_of_eq ?_)
  have e : √((4^(l:ℕ) : ℕ):ℝ) = 2^(l:ℕ) := by
    push_cast
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    exact Real.sqrt_sq (by positivity)
  rw [e, acc]
  field_simp

theorem level_design (c : ι → κ) (hb : 0 < LostLabels.largest c) {h : ℕ} (hh : 1 ≤ h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J T : ℕ, 2*(LostLabels.largest c * (2*h-1) * ((J+1)*4^J)) ≤ T →
      riskAny (LostLabels.renamings c) h T ≤ ENNReal.ofReal (C * (1/2^J)) := by
  obtain ⟨C₁, C0, hC⟩ := fitted_close c hb hh
  set L := LostLabels.largest c * (2*h-1) with hL
  have L1 : 1 ≤ L := Nat.mul_pos hb (by omega)
  have sing := singletons (block_separates (c := c) hb)
  have ne : Nonempty ι := by
    by_contra k
    rw [not_nonempty_iff] at k
    have : LostLabels.largest c = 0 := by simp [LostLabels.largest]
    omega
  set m := Fintype.card ι with hm
  set Y := 2*(h:ℝ)^2 + 4*Real.exp (24*m) with hY
  have Y0 : 0 ≤ Y := by positivity
  refine ⟨C₁ * (1 + h * (73 + 192*((m:ℝ)+1)) + Y * (184*m)), by positivity, fun J T hT => ?_⟩
  have ε0 : (0:ℝ) < 1/2^J := by positivity
  choose P cov least using fun d : ∀ p : Grid J, Quotient (reportSetoid (LostLabels.renamings c) (len L J p)) =>
    covers_least L1 d
  choose fit hfit using fun d : ∀ i, Quotient (reportSetoid (LostLabels.renamings c) (twice L J i)) =>
    fitted_exists hh L J (cov fun p => d (.inl p)).1 (levelData fun p => d (.inr p))
  refine any_le (twice L J) (fun i => by rcases i with p | p <;> exact len_pos L1 J p) (by
    rw [Fintype.sum_sum_type]
    change ∑ p, len L J p + ∑ p, len L J p ≤ T
    rw [len_sum]; omega) fit (fun d => (hfit d).1) fun μ pμ ⟨S, cS, hμ⟩ => ?_
  -- the error for given types and reports
  let miss (ω : Draw S (len L J)) : ℝ := ∑ s : {s // s ∈ S}, μ.real {s.1} * missedG L1 s ω
  let sel (l : Fin (J+1)) (ω : Draw S (len L J)) : ℝ := if Selected (P fun p => (ω p).2) J l then 1 else 0
  let err (l : Fin (J+1)) (ω : Draw S (len L J)) : ℝ := acc J l * discrepancy _ (L*4^(J-(l:ℕ)))
      (levelData (fun p => (ω p).2) l) (smoothLaw μ (L*4^(J-(l:ℕ))))
  have miss0 (ω) : 0 ≤ miss ω :=
    Finset.sum_nonneg fun s _ => mul_nonneg measureReal_nonneg (missedG_nonneg _ _ _)
  have sel0 (l ω) : 0 ≤ sel l ω := by simp only [sel]; split_ifs <;> norm_num
  have err0 (l ω) : 0 ≤ err l ω := mul_nonneg (acc_pos _ _).le (disc_nonneg _ _ _)
  let Ψ (ω : Draw S (twice L J)) : ℝ := C₁ * (1/2^J + miss (fun p => ω (.inl p)) +
    ∑ l, sel l (fun p => ω (.inl p)) * err l (fun p => ω (.inr p)))
  have Ψ0 (ω) : 0 ≤ Ψ ω := mul_nonneg C0 (add_nonneg (add_nonneg ε0.le (miss0 _))
    (Finset.sum_nonneg fun l _ => mul_nonneg (sel0 _ _) (err0 _ _)))
  refine (expect_error hμ fit Ψ0 fun ω => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · have hPn := (cov fun p => (ω (.inl p)).2).1
    choose near hnear dnear using fun y => Finset.exists_min_image (P fun p => (ω (.inl p)).2)
      (fun q => typeDist (LostLabels.renamings c) y q) hPn
    refine (hC J _ S _ _ μ pμ near (hfit fun i => (ω i).2) cS hμ hnear).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ?_) (le_of_eq ?_)) C0
    · rw [← Finset.sum_coe_sort S fun s => μ.real {s} * typeDist _ s (near s)]
      refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      obtain ⟨q, hq, hd⟩ := covers_near L1 s (fun p => ω (.inl p)) (cov fun p => (ω (.inl p)).2)
      exact (dnear _ q hq).trans hd
    · refine Finset.sum_congr rfl fun l _ => ?_
      simp only [sel, err, ite_mul, one_mul, zero_mul]
  · -- expected values
    have ls (i) : 1 ≤ twice L J i := by rcases i with p | p <;> exact len_pos L1 J p
    have a1 : expect μ S (twice L J) (fun ω => miss fun p => ω (.inl p)) = expect μ S (len L J) miss := by
      have := expect_split (μ := μ) (S := S) (twice L J) miss fun _ => 1
      simp only [mul_one] at this
      rw [this]
      have o : expect μ S (fun b : Grid J => twice L J (.inr b)) (fun _ => (1:ℝ)) = 1 :=
        expect_const (len_pos L1 J) hμ 1
      rw [o, mul_one]
    have a2 (l) : expect μ S (twice L J) (fun ω => sel l (fun p => ω (.inl p)) * err l (fun p => ω (.inr p))) =
        expect μ S (len L J) (sel l) * expect μ S (len L J) (err l) :=
      expect_split (μ := μ) (S := S) (twice L J) (sel l) (err l)
    have b1 : expect μ S (len L J) miss ≤ h * ((73 + 192*((m:ℝ)+1)) * (1/2^J)) := by
      simp only [miss]
      rw [expect_sum]
      simp only [expect_mul]
      refine (Finset.sum_le_sum fun s _ => missedG_mean L1 hμ s).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cS) (by positivity)
    have b2 : ∑ l, expect μ S (len L J) (sel l) * expect μ S (len L J) (err l) ≤ Y * (184*m*(1/2^J)) := by
      calc _ ≤ ∑ l, expect μ S (len L J) (sel l) * (184*m*(1/2^J)) :=
            Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (level_error L1 hμ l)
              (Finset.sum_nonneg fun ω _ => mul_nonneg (weight_nonneg ω) (sel0 l ω))
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (selected_mean L1 hμ cS P least) (by positivity)
    change expect μ S (twice L J) (fun ω => C₁ * (1/2^J + miss (fun p => ω (.inl p)) +
      ∑ l, sel l (fun p => ω (.inl p)) * err l (fun p => ω (.inr p)))) ≤ _
    rw [expect_mul, expect_add, expect_add, expect_const ls hμ, a1,
      expect_sum univ fun (l : Fin (J+1)) (ω : Draw S (twice L J)) =>
        sel l (fun p => ω (.inl p)) * err l (fun p => ω (.inr p))]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C0
    refine (add_le_add (add_le_add le_rfl b1) ((Finset.sum_congr rfl fun l _ => a2 l).trans_le b2)).trans ?_
    linarith

theorem upper_log (m h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h) : ∃ C : ℝ, ∀ (c : Fin m → Fin m) (T : ℕ), 1 ≤ T →
    riskAny (LostLabels.renamings c) h T ≤ ENNReal.ofReal (C * √(Real.log (2*T)/T)) := by
  have ne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have pos (c : Fin m → Fin m) := largest_pos c ⟨0, by omega⟩
  choose C C0 hC using fun c : Fin m → Fin m => level_design c (pos c) hh
  let L (c : Fin m → Fin m) : ℕ := LostLabels.largest c * (2*h-1)
  let B (c : Fin m → Fin m) : ℝ := (C c + 1) * (4*√(L c))
  have B0 (c) : 0 ≤ B c := mul_nonneg (by linarith [C0 c]) (by positivity)
  refine ⟨∑ c, B c, fun c T hT => ?_⟩
  have sing := singletons (block_separates (c := c) (pos c))
  have L1 : 1 ≤ L c := Nat.mul_pos (pos c) (by omega)
  have L0 : (0:ℝ) < L c := by exact_mod_cast L1
  have l0 : 0 < √(L c : ℝ) := Real.sqrt_pos.mpr L0
  have T0 : (0:ℝ) < T := by exact_mod_cast hT
  suffices H : riskAny (LostLabels.renamings c) h T ≤ ENNReal.ofReal (B c * √(Real.log (2*T)/T)) from
    H.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := B) (fun c _ => B0 c) (Finset.mem_univ c)) (Real.sqrt_nonneg _)))
  set R := √(Real.log (2*T)/T) with hR
  have R0 : 0 ≤ R := Real.sqrt_nonneg _
  have l2 := Real.log_two_gt_d9
  rcases Nat.lt_or_ge T (2 * L c) with small | big
  · refine (any_le_one h hT).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have a : 1/2 ≤ Real.log (2*T) := by
      have : Real.log 2 ≤ Real.log (2*T) := Real.log_le_log (by norm_num) (by
        have : (1:ℝ) ≤ T := by exact_mod_cast hT
        linarith)
      linarith
    have b : (1/(4*√(L c)))^2 ≤ Real.log (2*T)/T := by
      rw [div_pow, mul_pow, Real.sq_sqrt L0.le, div_le_div_iff₀ (by positivity) T0]
      have : (T:ℝ) ≤ 2 * L c := by exact_mod_cast small.le
      nlinarith
    have d := Real.le_sqrt_of_sq_le b
    rw [← hR, div_le_iff₀ (by positivity)] at d
    simp only [B]
    nlinarith [mul_nonneg (C0 c) (mul_nonneg R0 (by positivity : 0 ≤ 4*√(L c:ℝ)))]
  · set J := Nat.findGreatest (fun J => 2*(L c * ((J+1)*4^J)) ≤ T) T with hJ
    have h1 : 2*(L c * ((J+1)*4^J)) ≤ T :=
      Nat.findGreatest_spec (P := fun J => 2*(L c * ((J+1)*4^J)) ≤ T) (Nat.zero_le T) (by simpa using big)
    have h2 : T < 2*(L c * ((J+2)*4^(J+1))) := by
      by_contra k
      push Not at k
      rcases Nat.lt_or_ge T (J+1) with s | s
      · have p1 : 1 ≤ 4^(J+1) := Nat.one_le_pow _ _ (by norm_num)
        have p2 : J+2 ≤ (J+2)*4^(J+1) := Nat.le_mul_of_pos_right _ p1
        have p3 : (J+2)*4^(J+1) ≤ L c * ((J+2)*4^(J+1)) := Nat.le_mul_of_pos_left _ L1
        omega
      · exact Nat.findGreatest_is_greatest (P := fun J => 2*(L c * ((J+1)*4^J)) ≤ T) (Nat.lt_succ_self J) s k
    refine (hC c J T h1).trans (ENNReal.ofReal_le_ofReal ?_)
    have a : ((J:ℝ)+2)/2 ≤ Real.log (2*T) := by
      have p : (4:ℝ)^(J+1) ≤ 2*T := by
        have : 4^(J+1) ≤ 2*T := by
          have q1 : 4^J ≤ (J+1)*4^J := Nat.le_mul_of_pos_left _ (by omega)
          have q2 : (J+1)*4^J ≤ L c * ((J+1)*4^J) := Nat.le_mul_of_pos_left _ L1
          rw [pow_succ]; omega
        exact_mod_cast this
      have q := Real.log_le_log (by positivity) p
      rw [Real.log_pow, show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at q
      push_cast at q
      have : (0:ℝ) ≤ J := Nat.cast_nonneg _
      nlinarith
    have b : (1/(4*√(L c)*2^J))^2 ≤ Real.log (2*T)/T := by
      have e : (4*√(L c:ℝ)*2^J)^2 = 16*L c*4^J := by
        rw [mul_pow, mul_pow, Real.sq_sqrt L0.le, ← pow_mul, mul_comm J, pow_mul]; norm_num
      rw [div_pow, e, one_pow, div_le_div_iff₀ (by positivity) T0]
      have t : (T:ℝ) ≤ 2*(L c * ((J+2)*4^(J+1))) := by exact_mod_cast h2.le
      have t2 := mul_le_mul_of_nonneg_right a (by positivity : (0:ℝ) ≤ 16*L c*4^J)
      rw [pow_succ] at t
      linarith
    have d := Real.le_sqrt_of_sq_le b
    rw [← hR, div_le_iff₀ (by positivity)] at d
    have d2 : 1/2^J ≤ 4*√(L c) * R := by
      rw [div_le_iff₀ (by positivity)]; linarith
    calc C c * (1/2^J) ≤ (C c + 1) * (1/2^J) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (C c + 1) * (4*√(L c) * R) := mul_le_mul_of_nonneg_left d2 (by linarith [C0 c])
      _ = _ := by simp only [B]; ring

/-- Both cases together. -/
theorem any_sizes (m h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h) : ∃ a C : ℝ, 0 < a ∧ ∀ (c : Fin m → Fin m)
    (T : ℕ), 1 ≤ T →
      ENNReal.ofReal (a * (if h = 1 ∨ LostLabels.largest c = 1 ∧ h = 2 then (T:ℝ)^(-(1/2:ℝ))
        else √(Real.log (2*T)/T))) ≤ riskAny (LostLabels.renamings c) h T ∧
      riskAny (LostLabels.renamings c) h T ≤ ENNReal.ofReal (C * (if h = 1 ∨ LostLabels.largest c = 1 ∧ h = 2
        then (T:ℝ)^(-(1/2:ℝ)) else √(Real.log (2*T)/T))) := by
  obtain ⟨a₁, a10, h₁⟩ := lower_one m h hm hh
  obtain ⟨C₁, H₁⟩ := upper_one m hm
  obtain ⟨C₂, H₂⟩ := upper_two m hm
  obtain ⟨C₃, H₃⟩ := upper_log m h hm hh
  obtain ⟨a₂, a20, h₂⟩ : ∃ a : ℝ, 0 < a ∧ ∀ (c : Fin m → Fin m) (T : ℕ), 1 ≤ T →
      ¬ (h = 1 ∨ LostLabels.largest c = 1 ∧ h = 2) →
        ENNReal.ofReal (a * √(Real.log (2*T)/T)) ≤ riskAny (LostLabels.renamings c) h T := by
    by_cases h2 : 2 ≤ h
    · obtain ⟨a, a0, ha⟩ := lower_log m h hm h2
      exact ⟨a, a0, fun c T hT k => ha c T hT fun j => k (.inr j)⟩
    · exact ⟨1, one_pos, fun c T hT k => absurd (.inl (by omega)) k⟩
  refine ⟨min a₁ a₂, max (max C₁ C₂) C₃, lt_min a10 a20, fun c T hT => ?_⟩
  have p0 : 0 ≤ (T:ℝ)^(-(1/2:ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have q0 : 0 ≤ √(Real.log (2*T)/T) := Real.sqrt_nonneg _
  by_cases k : h = 1 ∨ LostLabels.largest c = 1 ∧ h = 2
  · rw [ite_eq_left k]
    refine ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) p0)).trans (h₁ c T hT), ?_⟩
    rcases k with rfl | ⟨k1, rfl⟩
    · exact (H₁ c T hT).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_left _ _)) p0))
    · exact (H₂ c T hT k1).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_left _ _)) p0))
  · rw [ite_eq_right k]
    exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) q0)).trans (h₂ c T hT k),
      (H₃ c T hT).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) q0))⟩

end LostBudget
