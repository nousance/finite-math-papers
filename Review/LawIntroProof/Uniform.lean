module

public import Review.LawExtraProof.PairsLimit
public import FiniteMath.FiniteLaw.JSSLimit

/-! The error in the leading term is not uniform near the fair coin. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Intro

open Finset Filter Matrix
open scoped Classical Topology Nat

variable {n k : ℕ}

def tailW (w : Fin 2 → ℝ) (k n : ℕ) : ℝ :=
  ∑ X : Matrix (Fin n) (Fin n) (Fin 2),
    if (X.map (![0,1] : Fin 2 → ℂ)).rank + k ≤ n then ∏ i, ∏ j, w (X i j) else 0

def exactW (w : Fin 2 → ℝ) (k n : ℕ) : ℝ :=
  ∑ X : Matrix (Fin n) (Fin n) (Fin 2),
    if (X.map (![0,1] : Fin 2 → ℂ)).rank + k = n then ∏ i, ∏ j, w (X i j) else 0

theorem continuous_event (E : Matrix (Fin n) (Fin n) (Fin 2) → Prop) [DecidablePred E] :
    Continuous (fun w : Fin 2 → ℝ => ∑ X, if E X then ∏ i, ∏ j, w (X i j) else 0) := by
  apply continuous_finsetSum
  intro X _
  split
  · exact continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => continuous_apply _
  · exact continuous_const

theorem tail_split (w : Fin 2 → ℝ) (k n : ℕ) : exactW w k n = tailW w k n - tailW w (k+1) n := by
  unfold exactW tailW
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro X _
  set r := (X.map (![0,1] : Fin 2 → ℂ)).rank
  rcases lt_trichotomy (r + k) n with h | h | h
  · rw [ite_eq_right h.ne,ite_eq_left h.le,ite_eq_left (by omega : r + (k+1) ≤ n),sub_self]
  · rw [ite_eq_left h,ite_eq_left h.le,ite_eq_right (by omega : ¬r + (k+1) ≤ n),sub_zero]
  · rw [ite_eq_right h.ne',ite_eq_right (by omega : ¬r + k ≤ n),ite_eq_right (by omega : ¬r + (k+1) ≤ n),sub_zero]

/-- Disjoint equal pairs at the fair coin. -/
theorem fair_lower (k n : ℕ) :
    FiniteMath.LawPairs.prob (n := n) (FiniteMath.LawPairs.equalPairs k) ≤ tailW (fun _ => 1/2) k n := by
  let e : Bool ≃ Fin 2 := finTwoEquiv.symm
  have hbit (b : Bool) : (![0,1] : Fin 2 → ℂ) (e b) = FiniteMath.LawPairs.bit b := by
    cases b <;> simp [e,FiniteMath.LawPairs.bit,finTwoEquiv]
  have h1 : tailW (fun _ => 1/2) k n = ∑ X : Matrix (Fin n) (Fin n) Bool,
      if (X.map FiniteMath.LawPairs.bit).rank + k ≤ n then ((1/2:ℝ)^n)^n else 0 := by
    unfold tailW
    symm
    refine Fintype.sum_equiv ((Equiv.refl (Fin n)).arrowCongr ((Equiv.refl (Fin n)).arrowCongr e)) _ _ fun X => ?_
    have : (Matrix.map (((Equiv.refl (Fin n)).arrowCongr ((Equiv.refl (Fin n)).arrowCongr e)) X)
        (![0,1] : Fin 2 → ℂ)) = Matrix.map X FiniteMath.LawPairs.bit := by
      ext i j
      exact hbit (X i j)
    rw [this]
    simp
  rw [h1]
  unfold FiniteMath.LawPairs.prob
  rw [← sum_filter,sum_const,nsmul_eq_mul,div_eq_mul_inv]
  have h2 : ((1/2:ℝ)^n)^n = (2^(n*n))⁻¹ := by rw [← pow_mul,one_div,inv_pow]
  rw [h2]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card fun X hX => mem_filter.mpr
    ⟨mem_univ _,FiniteMath.LawPairs.rank_equalPairs (mem_filter.mp hX).2⟩

theorem fair_next (k : ℕ) : ∀ᶠ n : ℕ in atTop, tailW (fun _ => 1/2) (k+1) n ≤ ((1/2:ℝ)^k)^n := by
  have ha : Function.Injective (![0,1] : Fin 2 → ℂ) := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all
  have h := JSS.fixed_corank_limit (![0,1] : Fin 2 → ℂ) ha (fun _ => 1/2) (fun _ => by norm_num) (by simp)
    (k+1) (Nat.succ_pos k)
  have hM : max ((∑ i, if (![0,1] : Fin 2 → ℂ) i = 0 then (1/2:ℝ) else 0)^(k+1))
      (∑ _i : Fin 2, (1/2:ℝ)^(k+1+1)) < (1/2:ℝ)^k := by
    have hp : (0:ℝ) < (1/2)^k := by positivity
    apply max_lt
    · simp only [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one,ite_true,one_ne_zero,ite_false,add_zero]
      rw [pow_succ]
      linarith
    · simp only [Fin.sum_univ_two,pow_succ]
      linarith
  filter_upwards [h.eventually_le_const hM,eventually_ge_atTop 1] with n h hn
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hT : 0 ≤ tailW (fun _ => 1/2) (k+1) n := sum_nonneg fun X _ => by
    split
    · positivity
    · exact le_rfl
  calc _ = (tailW (fun _ => 1/2) (k+1) n^(n:ℝ)⁻¹)^n := by
        rw [← Real.rpow_mul_natCast hT,inv_mul_cancel₀ hn0,Real.rpow_one]
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hT _) h n

/-- Pairs outnumber the leading patterns. -/
theorem pairs_win (hk : 2 ≤ k) (K : ℝ) : ∀ᶠ n : ℕ in atTop,
    2 * (n.choose k : ℝ) + 2 * (n.choose (k+1) : ℝ) + K + 1 <
      1/2 * ((n.descFactorial (2*k) : ℝ) / (2^k * k !)) := by
  let c : ℝ := 2 * (2^k * k !) * 2^(2*k)
  have hc : 0 < c := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt ((4 + |K| + 1) * c)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (4*k),eventually_ge_atTop 1] with n h1 h2 h3
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h3
  have hn0 : (0:ℝ) < n := by linarith
  have low : ((n:ℝ)/2)^(2*k) ≤ (n.descFactorial (2*k) : ℝ) := by
    have h : ((n + 1 - 2*k)^(2*k) : ℕ) ≤ n.descFactorial (2*k) := Nat.pow_sub_le_descFactorial n (2*k)
    refine le_trans ?_ (Nat.cast_le (α := ℝ).mpr h)
    push_cast
    apply pow_le_pow_left₀ (by positivity)
    rw [Nat.cast_sub (by omega)]
    have : (4:ℝ) * k ≤ n := by exact_mod_cast h2
    push_cast
    linarith
  have up (j : ℕ) (hj : j ≤ k+1) : (n.choose j : ℝ) ≤ (n:ℝ)^(k+1) := by
    have h : n.choose j ≤ n^j := Nat.choose_le_pow n j
    calc (n.choose j : ℝ) ≤ (n:ℝ)^j := by exact_mod_cast h
      _ ≤ _ := pow_le_pow_right₀ hn hj
  have hpow : (1:ℝ) ≤ (n:ℝ)^(k+1) := one_le_pow₀ hn
  have key : (4 + |K| + 1) * (n:ℝ)^(k+1) < (n:ℝ)^(2*k) / c := by
    rw [lt_div_iff₀ hc]
    have h5 : (n:ℝ)^(k+1) * n ≤ (n:ℝ)^(2*k) := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hn (by omega)
    have h6 : (4 + |K| + 1) * c < n := hN.trans_le (by exact_mod_cast h1)
    calc _ = (n:ℝ)^(k+1) * ((4 + |K| + 1) * c) := by ring
      _ < (n:ℝ)^(k+1) * n := mul_lt_mul_of_pos_left h6 (by positivity)
      _ ≤ _ := h5
  have h7 : (n:ℝ)^(2*k) / c ≤ 1/2 * ((n.descFactorial (2*k) : ℝ) / (2^k * k !)) := by
    calc _ = 1/2 * (((n:ℝ)/2)^(2*k) / (2^k * k !)) := by
          simp only [c]
          rw [div_pow]
          field_simp
      _ ≤ _ := by gcongr
  have h8 := up k (by omega)
  have h9 := up (k+1) le_rfl
  have h10 := le_abs_self K
  have h11 := abs_nonneg K
  nlinarith

/-- The two terms with one multiplier. -/
def leadW (w : Fin 2 → ℝ) (k n : ℕ) : ℝ :=
  2 * (n.choose k : ℝ) * w 0^(n*k) + 2 * (n.choose (k+1) : ℝ) * (w 0^(k+1) + w 1^(k+1))^n

def baseW (w : Fin 2 → ℝ) (k : ℕ) : ℝ := max (w 0^k) (w 0^(k+1) + w 1^(k+1))

theorem near_fair {k n : ℕ} {K δ : ℝ} (hδ : 0 < δ) {T : (Fin 2 → ℝ) → ℝ} (hT : Continuous T) {S : (Fin 2 → ℝ) → ℝ}
    (hS : Continuous S) (h1 : K * baseW (fun _ => 1/2) k^n < |T (fun _ => 1/2) - leadW (fun _ => 1/2) k n|)
    (h2 : K * baseW (fun _ => 1/2) k^n < |S (fun _ => 1/2) - leadW (fun _ => 1/2) k n|) :
    ∃ w : Fin 2 → ℝ, (∀ i, 0 < w i) ∧ w 0 + w 1 = 1 ∧ w 0 ≠ w 1 ∧ (∀ i, |w i - 1/2| < δ) ∧
      K * baseW w k^n < |T w - leadW w k n| ∧ K * baseW w k^n < |S w - leadW w k n| := by
  let path (η : ℝ) : Fin 2 → ℝ := ![1/2 + η,1/2 - η]
  have hp : Continuous path := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact (continuous_const.add continuous_id)
    · exact (continuous_const.sub continuous_id)
  have h0 : path 0 = fun _ => 1/2 := by
    funext i; fin_cases i <;> simp [path]
  have hl : Continuous (fun w : Fin 2 → ℝ => leadW w k n) := by unfold leadW; fun_prop
  have hb : Continuous (fun w : Fin 2 → ℝ => K * baseW w k^n) := by unfold baseW; fun_prop
  have open1 {R : (Fin 2 → ℝ) → ℝ} (hR : Continuous R)
      (h : K * baseW (fun _ => 1/2) k^n < |R (fun _ => 1/2) - leadW (fun _ => 1/2) k n|) :
      ∀ᶠ η in 𝓝 (0:ℝ), K * baseW (path η) k^n < |R (path η) - leadW (path η) k n| := by
    have ho := isOpen_lt (hb.comp hp) ((hR.sub hl).abs.comp hp)
    apply ho.mem_nhds
    change K * baseW (path 0) k^n < |R (path 0) - leadW (path 0) k n|
    rw [h0]
    exact h
  obtain ⟨ρ,hρ,hall⟩ := Metric.eventually_nhds_iff.mp ((open1 hT h1).and (open1 hS h2))
  let η := min (ρ/2) (min (δ/2) (1/4))
  have hη : 0 < η := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hη1 : η < ρ := (min_le_left _ _).trans_lt (by linarith)
  have hη2 : η < δ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hη3 : η ≤ 1/4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨h3,h4⟩ := hall (y := η) (by rw [Real.dist_eq,sub_zero,abs_of_pos hη]; exact hη1)
  have p0 : path η 0 = 1/2 + η := rfl
  have p1 : path η 1 = 1/2 - η := rfl
  refine ⟨path η,?_,?_,?_,?_,h3,h4⟩
  · intro i; fin_cases i
    · change 0 < 1/2 + η; linarith
    · change 0 < 1/2 - η; linarith
  · rw [p0,p1]; ring
  · rw [p0,p1]; intro h; linarith
  · intro i; fin_cases i
    · change |1/2 + η - 1/2| < δ
      rw [show 1/2 + η - 1/2 = η by ring,abs_of_pos hη]; exact hη2
    · change |1/2 - η - 1/2| < δ
      rw [show 1/2 - η - 1/2 = -η by ring,abs_neg,abs_of_pos hη]; exact hη2

theorem error_large (hk : 2 ≤ k) (K δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ w : Fin 2 → ℝ, (∀ i, 0 < w i) ∧ w 0 + w 1 = 1 ∧ w 0 ≠ w 1 ∧
      (∀ i, |w i - 1/2| < δ) ∧ K * baseW w k^n < |tailW w k n - leadW w k n| ∧
        K * baseW w k^n < |exactW w k n - leadW w k n| := by
  have hhalf := (FiniteMath.LawPairs.equal_pairs_probability k).eventually
    (lt_mem_nhds (by norm_num : (1/2 : ℝ) < 1))
  filter_upwards [hhalf,fair_next k,pairs_win hk K,eventually_ge_atTop (2*k)] with n h1 h2 h3 h4
  have hb : baseW (fun _ => 1/2) k = (1/2:ℝ)^k := by
    unfold baseW
    rw [show (1/2:ℝ)^(k+1) + (1/2)^(k+1) = (1/2)^k by rw [pow_succ]; ring,max_self]
  have hA : (0:ℝ) < ((1/2:ℝ)^k)^n := by positivity
  have hl : leadW (fun _ => 1/2) k n = (2 * (n.choose k : ℝ) + 2 * (n.choose (k+1) : ℝ)) * ((1/2:ℝ)^k)^n := by
    unfold leadW
    rw [show (1/2:ℝ)^(k+1) + (1/2)^(k+1) = (1/2)^k by rw [pow_succ]; ring,Nat.mul_comm n k,pow_mul]
    ring
  have hm : FiniteMath.LawPairs.mainTerm k n =
      (n.descFactorial (2*k) : ℝ) / (2^k * k !) * ((1/2:ℝ)^k)^n := by
    unfold FiniteMath.LawPairs.mainTerm
    rw [pow_mul]
  have hD : (0:ℝ) < n.descFactorial (2*k) := by
    exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne,Nat.descFactorial_eq_zero_iff_lt]; omega)
  have hmpos : 0 < FiniteMath.LawPairs.mainTerm k n := by rw [hm]; positivity
  rw [lt_div_iff₀ hmpos,hm] at h1
  have h5 := h1.trans_le (fair_lower k n)
  have h6 := mul_lt_mul_of_pos_right h3 hA
  have t1 : K * ((1/2:ℝ)^k)^n + ((1/2:ℝ)^k)^n < tailW (fun _ => 1/2) k n - leadW (fun _ => 1/2) k n := by
    rw [hl]
    linarith
  apply near_fair hδ (T := fun w => tailW w k n) (continuous_event _) (S := fun w => exactW w k n) (continuous_event _)
  · rw [hb]
    exact (by linarith : _ < _).trans_le (le_abs_self _)
  · rw [hb]
    rw [tail_split]
    exact (by linarith : _ < _).trans_le (le_abs_self _)

/-- For unequal weights only the identity preserves the law. -/
theorem group_unequal {w : Fin 2 → ℝ} (h : w 0 ≠ w 1) :
    {t : ℂ | t ≠ 0 ∧ ∃ σ : Fin 2 ≃ Fin 2, (∀ i, w (σ i) = w i) ∧
      ∀ i, (![0,1] : Fin 2 → ℂ) (σ i) = t * (![0,1] : Fin 2 → ℂ) i} = {1} := by
  ext t
  rw [Set.mem_ofPred_eq,Set.mem_singleton_iff]
  constructor
  · rintro ⟨_,σ,h1,h2⟩
    have h3 : σ 1 = 1 := by
      have := h1 1
      rcases (by omega : σ 1 = 0 ∨ σ 1 = 1) with e | e
      · rw [e] at this
        exact absurd this h
      · exact e
    have := h2 1
    rw [h3] at this
    simpa using this.symm
  · rintro rfl
    exact ⟨one_ne_zero,Equiv.refl _,fun _ => rfl,fun _ => (one_mul _).symm⟩

end JSS.Intro
