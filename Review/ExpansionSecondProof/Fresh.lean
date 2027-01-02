module

public import Review.ExpansionSecondProof.Numbers
public import Review.ExpansionSecondProof.Typical
public import Review.ExpansionSecondProof.Gain
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-! # The replacement laws for one witness -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Filter Topology
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight)

/-- The finite list of replacement laws. -/
def newLaw (m : ℕ) : Option (Fin 8) → (Fin m → Fin 5) → ℝ
  | none => weight fun _ => sparse (3/4 - 5/10^11)
  | some k => diffLaw (bits k) (1/10^4)

/-- The mass at zero of the dominating letter. -/
def newMass : Option (Fin 8) → ℝ
  | none => 3/4 - 5/10^11
  | some k => 1 - 2 * bits k * (1 - bits k)

variable {m q : ℕ} [NeZero q]

/-- The product of the moduli of the original transforms. -/
def origProd (ρ δ : ℝ) (v : Fin m → ZMod q) (h : ZMod q) : ℝ := ∏ i, ‖phi (orig ρ δ) (h * v i)‖

omit [NeZero q] in
theorem two_swap (h x : ZMod q) : 2 * (h * x) = h * (2 * x) := by ring

theorem orig_factor {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/10^11) (hδ : |δ| ≤ 1/10^11)
    (t : ZMod q) : ‖phi (orig ρ δ) t‖ ^ 2 ≤ 1 - (1 - 1/10^10) * sn (2 * t) := by
  refine (norm_phi_orig_sq_le hρ (hρ'.trans (by norm_num)) t).trans ?_
  have h₁ : δ ^ 2 ≤ (1/10^11) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hδ 2
  have h₂ : 1 - 2/10^11 ≤ (1-ρ) ^ 2 := by nlinarith
  have h₃ : (1 - 1/10^10 : ℝ) ≤ (1-ρ)^2 * (1 - 4*δ^2) := by
    have h₄ : 1 - 4/10^22 ≤ 1 - 4*δ^2 := by norm_num at h₁ ⊢; linarith
    calc (1 - 1/10^10 : ℝ) ≤ (1 - 2/10^11) * (1 - 4/10^22) := by norm_num
      _ ≤ _ := mul_le_mul h₂ h₄ (by norm_num) (sq_nonneg _)
  nlinarith [sn_nonneg (2 * t)]

theorem origProd_nonneg (ρ δ : ℝ) (v : Fin m → ZMod q) (h : ZMod q) : 0 ≤ origProd ρ δ v h :=
  prod_nonneg fun _ _ => norm_nonneg _

/-- The Gaussian bound with constant 0.499. -/
theorem origProd_le {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/10^11) (hδ : |δ| ≤ 1/10^11)
    (v : Fin m → ZMod q) (h : ZMod q) :
    origProd ρ δ v h ≤ Real.exp (-(0.499 * ball (fun i => 2 * v i) h)) := by
  have h₁ (i : Fin m) : ‖phi (orig ρ δ) (h * v i)‖ ≤ Real.exp (-(0.499 * sn (h * (2 * v i)))) := by
    apply le_of_sq_le_sq _ (Real.exp_pos _).le
    rw [← two_swap]
    refine (orig_factor hρ hρ' hδ _).trans ?_
    have h₂ := Real.add_one_le_exp (-(2 * (0.499 * sn (2 * (h * v i)))))
    have h₃ : Real.exp (-(0.499 * sn (2 * (h * v i)))) ^ 2 =
        Real.exp (-(2 * (0.499 * sn (2 * (h * v i))))) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [h₃]
    have := sn_nonneg (2 * (h * v i))
    norm_num at h₂ ⊢
    linarith
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h₁ i).trans_eq ?_
  rw [← Real.exp_sum, sum_neg_distrib, ← mul_sum]
  rfl

/-- At a large frequency the sparse product is exponentially larger. -/
theorem origProd_large {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/10^11) (hδ : |δ| ≤ 1/10^11)
    (hm : 0 < m) (v : Fin m → ZMod q) (h : ZMod q)
    (hB : 1/10^8 * m < ball (fun i => 2 * v i) h) :
    origProd ρ δ v h * Real.exp (4/10^18 * m) ≤
      ∏ i, (1 - (1/2 + 1/10^10) * sn (2 * (h * v i))) := by
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  set B := ball (fun i => 2 * v i) h with hBdef
  have hB' : B = ∑ i, sn (2 * (h * v i)) := by
    rw [hBdef]; unfold ball; exact sum_congr rfl fun i _ => by rw [two_swap]
  have h₁ : B ^ 2 ≤ m * ∑ i, sn (2 * (h * v i)) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin m)))
      (f := fun i => sn (2 * (h * v i)))
    rwa [card_univ, Fintype.card_fin, ← hB'] at this
  have h₂ : (4/10^18 * m : ℝ) ≤ ∑ i, (sn (2 * (h * v i)) ^ 2 / 8 - 8/10^10 * sn (2 * (h * v i))) := by
    rw [sum_sub_distrib, ← sum_div, ← mul_sum, ← hB']
    have h₃ : B ^ 2 / m ≤ ∑ i, sn (2 * (h * v i)) ^ 2 := by rwa [div_le_iff₀' hm₀]
    have h₄ : 1/10^8 * B ≤ B ^ 2 / m := by
      rw [le_div_iff₀ hm₀]
      have hBp : 0 < B := lt_of_le_of_lt (by positivity) hB
      nlinarith
    norm_num at hB h₄ ⊢
    linarith
  calc origProd ρ δ v h * Real.exp (4/10^18 * m)
      ≤ origProd ρ δ v h * Real.exp (∑ i, (sn (2 * (h * v i)) ^ 2 / 8 -
          8/10^10 * sn (2 * (h * v i)))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₂) (origProd_nonneg _ _ _ _)
    _ = ∏ i, (‖phi (orig ρ δ) (h * v i)‖ * Real.exp (sn (2 * (h * v i)) ^ 2 / 8 -
          8/10^10 * sn (2 * (h * v i)))) := by
        rw [Real.exp_sum, origProd, prod_mul_distrib]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
        fun i _ => sharp_term (sn_nonneg _) (sn_le_one _) (norm_nonneg _)
          (orig_factor hρ hρ' hδ _)

/-- The first case: large frequencies carry a fixed proportion of the sum. -/
theorem fresh_large {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/10^11) (hδ : |δ| ≤ 1/10^11)
    (hm : 0 < m) (v : Fin m → ZMod q) {P : ℝ}
    (hP : 0.001 * (q * P) ≤ ∑ h ∈ univ.filter (fun h => ¬ ball (fun i => 2 * v i) h ≤ 1/10^8 * m),
      origProd ρ δ v h) (hP₀ : 0 ≤ P) (he : 1400 ≤ Real.exp (4/10^18 * m)) :
    1.4 * P ≤ mass (newLaw m none) (fun y => test v y = 0) := by
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have h₁ := mass_test_eq (fun _ : Fin m => sparse (3/4 - 5/10^11)) v
    (fun _ t => 1 - 2 * (1 - (3/4 - 5/10^11)) * sn (2 * t)) (fun _ t => phi_sparse _ t)
  have h₂ : ∀ t : ZMod q, 1 - 2 * (1 - (3/4 - 5/10^11)) * sn (2 * t) =
      1 - (1/2 + 1/10^10) * sn (2 * t) := fun t => by ring
  simp only [h₂] at h₁
  have h₃ (h : ZMod q) : 0 ≤ ∏ i, (1 - (1/2 + 1/10^10) * sn (2 * (h * v i))) :=
    prod_nonneg fun i _ => by nlinarith [sn_nonneg (2 * (h * v i)), sn_le_one (2 * (h * v i))]
  have h₄ : 1400 * (0.001 * (q * P)) ≤ q * mass (newLaw m none) (fun y => test v y = 0) := by
    change _ ≤ q * mass (weight fun _ : Fin m => sparse (3/4 - 5/10^11)) _
    rw [h₁]
    calc 1400 * (0.001 * (q * P)) ≤ Real.exp (4/10^18 * m) *
          ∑ h ∈ univ.filter (fun h => ¬ ball (fun i => 2 * v i) h ≤ 1/10^8 * m),
            origProd ρ δ v h := mul_le_mul he hP (by positivity) (Real.exp_pos _).le
      _ ≤ ∑ h ∈ univ.filter (fun h => ¬ ball (fun i => 2 * v i) h ≤ 1/10^8 * m),
            ∏ i, (1 - (1/2 + 1/10^10) * sn (2 * (h * v i))) := by
          rw [mul_sum]
          refine sum_le_sum fun h hh => ?_
          rw [mul_comm]
          exact origProd_large hρ hρ' hδ hm v h (not_le.mp (mem_filter.mp hh).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun h _ _ => h₃ h
  have h₅ : q * (1.4 * P) ≤ q * mass (newLaw m none) (fun y => test v y = 0) := by
    refine le_trans (le_of_eq ?_) h₄; ring
  exact le_of_mul_le_mul_left h₅ hq₀

/-- The second case: the small frequencies carry almost the whole sum. -/
theorem fresh_small {p z lo hi α P M : ℝ} (hrow : Row p z lo hi) (hlo : lo ≤ α) (hα : 0 ≤ α)
    (v : Fin m → ZMod q) (hv : Wide ((m : ℝ)/2) (fun i => 2 * v i)) (hm : 0 < m)
    (hM : M = ballSum (fun i => 2 * v i) (1/10^8 * m) 0.499) (hMP : 0.999 * (q * P) ≤ M)
    (hP₀ : 0 ≤ P)
    (hZ : 0 < usualMass p (1/10^4) m)
    (hZ' : 4 * (1 - usualMass p (1/10^4) m) ≤ 1/10^5 * Real.exp (-(1/10^8 * m)))
    (h₁ : 2 * Real.exp (-(3*(0.499/4)*(1/10^8 * m/4))) ≤ 1/10^5) (h₂ : 1 ≤ 1/10^5 * M) :
    Real.exp (0.293 - α) * P ≤ mass (diffLaw p (1/10^4)) (fun y => test v y = 0) := by
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  have hp₁ := hrow.p_ge
  have hp₂ := hrow.p_le
  have hz₀ := hrow.z_pos
  have hz₁ := hrow.z_lt
  set w := fun i => 2 * v i
  have hR : (0:ℝ) ≤ 1/10^8 * m := by positivity
  have hgain := ballSum_gain (κ := 1/10^5) hv hR (by nlinarith) (by norm_num : (0:ℝ) ≤ 0.499)
    (by norm_num) h₁ (by rwa [← hM])
  have hmain := mass_diff_ge (m := m) (by linarith : 0 ≤ p) (by linarith : p < 1/2) hZ v
    (univ.filter fun h => ball w h ≤ 1/10^8 * m) hrow.exponent
  have h₃ : (1 - 1/10^5) * ballSum w (1/10^8 * m) (z * 0.499) ≤
      q * mass (diffLaw p (1/10^4)) (fun y => test v y = 0) := by
    refine le_trans ?_ hmain
    unfold ballSum
    rw [mul_sum]
    refine sum_le_sum fun h hh => ?_
    have hh := (mem_filter.mp hh).2
    have hb := ball_nonneg w h
    have h₄ : Real.exp (-(1/10^8 * m)) ≤ Real.exp (-(z * 0.499 * ball w h)) := by
      apply Real.exp_le_exp.mpr
      have h₅ : z * 0.499 ≤ 1 := by linarith
      nlinarith
    have h₆ : 1/10^5 * Real.exp (-(1/10^8 * m)) ≤ 1/10^5 * Real.exp (-(z * 0.499 * ball w h)) :=
      mul_le_mul_of_nonneg_left h₄ (by norm_num)
    have h₇ : (1 - 1/10^5) * Real.exp (-(z * 0.499 * ball w h)) =
      Real.exp (-(z * 0.499 * ball w h)) - 1/10^5 * Real.exp (-(z * 0.499 * ball w h)) := by ring
    rw [h₇]
    change _ ≤ Real.exp (-(z * 0.499 * ball w h)) - _
    linarith
  have hB₀ := ballSum_nonneg w (1/10^8 * m) (z * 0.499)
  have h₈ : Real.exp (0.293 - α) * (q * P) ≤
      (1 - 1/10^5) * ballSum w (1/10^8 * m) (z * 0.499) := by
    have hqP : 0 ≤ q * P := by positivity
    rcases hrow.gain with hz | hz
    · have h₉ := hgain.1 z hz
      rw [← hM] at h₉
      calc Real.exp (0.293 - α) * (q * P)
          ≤ (1 - 1/10^5) * (0.999 * (2 - 4/10^5)) * (q * P) :=
            mul_le_mul_of_nonneg_right (gain_first hα) hqP
        _ = (1 - 1/10^5) * ((2 - 4 * (1/10^5)) * (0.999 * (q * P))) := by ring
        _ ≤ (1 - 1/10^5) * ((2 - 4 * (1/10^5)) * M) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_left hMP (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_left h₉ (by norm_num)
    · have h₉ := hgain.2 z (by linarith)
      rw [← hM] at h₉
      have h₁₀ : M ≤ Real.exp (-((1-z)/3 * 0.693)) * ballSum w (1/10^8 * m) (z * 0.499) :=
        h₉.trans (mul_le_mul_of_nonneg_right (half_rpow_le (by linarith)) hB₀)
      have h₁₁ : Real.exp ((1-z)/3 * 0.693) * M ≤ ballSum w (1/10^8 * m) (z * 0.499) := by
        calc _ ≤ Real.exp ((1-z)/3 * 0.693) * (Real.exp (-((1-z)/3 * 0.693)) *
              ballSum w (1/10^8 * m) (z * 0.499)) :=
              mul_le_mul_of_nonneg_left h₁₀ (Real.exp_pos _).le
          _ = _ := by rw [← mul_assoc, ← Real.exp_add]; simp
      calc Real.exp (0.293 - α) * (q * P)
          ≤ (1 - 1/10^5) * (0.999 * Real.exp ((1-z)/3 * 0.693)) * (q * P) :=
            mul_le_mul_of_nonneg_right (gain_second hlo hz) hqP
        _ = (1 - 1/10^5) * (Real.exp ((1-z)/3 * 0.693) * (0.999 * (q * P))) := by ring
        _ ≤ (1 - 1/10^5) * (Real.exp ((1-z)/3 * 0.693) * M) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_left hMP (Real.exp_pos _).le
        _ ≤ _ := mul_le_mul_of_nonneg_left h₁₁ (by norm_num)
  apply le_of_mul_le_mul_left _ hq₀
  calc q * (Real.exp (0.293 - α) * P) = Real.exp (0.293 - α) * (q * P) := by ring
    _ ≤ _ := h₈.trans h₃

theorem bits_ge (k : Fin 8) : 0.03 ≤ bits k := (table k).p_ge
theorem bits_le (k : Fin 8) : bits k ≤ 0.09 := (table k).p_le

/-- The conditioning costs little: one bound for all lines of the table. -/
theorem usual_tail (k : Fin 8) (m : ℕ) :
    1 - 2 * Real.exp (-(2.5/10^8 * m)) ≤ usualMass (bits k) (1/10^4) m := by
  have h₁ := bits_ge k
  have h₂ := bits_le k
  refine le_trans ?_ (usualMass_ge (m := m) (by linarith : 0 < bits k) (by linarith)
    (by norm_num) (by norm_num; linarith))
  have h₃ : (2.5/10^8 : ℝ) ≤ (1/10^4)^2/(4 * bits k) := by
    rw [le_div_iff₀ (by linarith)]; norm_num; linarith
  have h₄ := mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α := ℝ) m)
  have := Real.exp_le_exp.mpr (neg_le_neg h₄)
  linarith

/-- For large m one of the finitely many laws hits a given witness more often by the
factor exp(0.293 − α), while no word has probability above u exp(−m/10¹¹). -/
theorem new_law : ∀ᶠ m : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ 1/10^11 → |δ| ≤ 1/10^11 →
    ∀ (q : ℕ) [NeZero q], Real.exp (0.31 * m) ≤ q → ∀ v : Fin m → ZMod q,
    Wide ((m : ℝ)/2) (fun i => 2 * v i) → ∀ α, 0 ≤ α → α ≤ cost →
    Real.exp (-(α * m)) ≤ mass (weight fun _ : Fin m => orig ρ δ) (fun y => test v y = 0) →
    ∃ k, Real.exp (0.293 - α) *
        mass (weight fun _ : Fin m => orig ρ δ) (fun y => test v y = 0) ≤
          mass (newLaw m k) (fun y => test v y = 0) ∧
      ∀ y, newLaw m k y ≤ Real.exp (-((α + 1/10^11) * m)) := by
  filter_upwards [eventually_gt_atTop 0, eventually_poly_le 1400 0 (show (0:ℝ) < 4/10^18 by norm_num),
    eventually_poly_le (2 * 10^5) 0 (show (0:ℝ) < 3*(0.499/4)*(1/10^8/4) by norm_num),
    eventually_poly_le (2 * 10^5) 0 (show (0:ℝ) < 0.0219 by norm_num),
    eventually_poly_le (8 * 10^5) 0 (show (0:ℝ) < 1.5/10^8 by norm_num),
    eventually_poly_le 2 0 (show (0:ℝ) < 0.0009 by norm_num)]
    with m hm e₁ e₂ e₃ e₄ e₅ ρ δ hρ hρ' hδ q _ hq v hv α hα hα' hP
  simp only [pow_zero, mul_one] at e₁ e₂ e₃ e₄ e₅
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  set P := mass (weight fun _ : Fin m => orig ρ δ) (fun y => test v y = 0)
  have hP₀ : 0 < P := (Real.exp_pos _).trans_le hP
  have hinv : q * P ≤ ∑ h : ZMod q, origProd ρ δ v h :=
    mass_test_le (fun _ : Fin m => orig ρ δ) v
  rw [← sum_filter_add_sum_filter_not univ
    (fun h => ball (fun i => 2 * v i) h ≤ 1/10^8 * m)] at hinv
  by_cases hcase : 0.001 * (q * P) ≤
      ∑ h ∈ univ.filter (fun h => ¬ ball (fun i => 2 * v i) h ≤ 1/10^8 * m), origProd ρ δ v h
  · refine ⟨none, ?_, fun y => ?_⟩
    · refine le_trans ?_ (fresh_large hρ hρ' hδ hm v hcase hP₀.le e₁)
      apply mul_le_mul_of_nonneg_right _ hP₀.le
      have h := exp_div_le (k := 1) (n := 3) (r := 1.4) (by norm_num) (by norm_num) (by norm_num)
      refine (Real.exp_le_exp.mpr (?_ : _ ≤ ((1:ℕ):ℝ)/((3:ℕ):ℝ))).trans h
      norm_num; linarith
    · refine le_trans ?_ (sparse_atom hα' m)
      calc weight (fun _ : Fin m => sparse (3/4 - 5/10^11)) y
          ≤ ∏ _i : Fin m, (3/4 - 5/10^11 : ℝ) := by
            refine prod_le_prod₀ (fun i _ => (law_sparse (by norm_num) (by norm_num)).nonneg _)
              fun i _ => ?_
            generalize y i = a
            fin_cases a <;> norm_num [sparse]
        _ = _ := by simp
  · obtain ⟨k, hlo, hhi⟩ := table_covers hα hα'
    have hrow := table k
    have hp₁ := hrow.p_ge
    have hp₂ := hrow.p_le
    set M := ballSum (fun i => 2 * v i) (1/10^8 * m) 0.499 with hM
    have hMP : 0.999 * (q * P) ≤ M := by
      have h₁ : ∑ h ∈ univ.filter (fun h => ball (fun i => 2 * v i) h ≤ 1/10^8 * m),
          origProd ρ δ v h ≤ M := sum_le_sum fun h _ => origProd_le hρ hρ' hδ v h
      have := not_le.mp hcase
      linarith
    have hqP : 2 * 10^5 ≤ q * P := by
      have hc := cost_lt
      calc (2 * 10^5 : ℝ) ≤ Real.exp (0.0219 * m) := e₃
        _ ≤ Real.exp (0.31 * m + -(α * m)) := Real.exp_le_exp.mpr (by nlinarith)
        _ = Real.exp (0.31 * m) * Real.exp (-(α * m)) := Real.exp_add _ _
        _ ≤ _ := mul_le_mul hq hP (Real.exp_pos _).le hq₀.le
    have htail := usual_tail k m
    have e₄' : 8 * Real.exp (-(2.5/10^8 * m)) ≤ 1/10^5 * Real.exp (-(1/10^8 * m)) := by
      have h₁ : Real.exp (-(1/10^8 * m)) = Real.exp (1.5/10^8 * m) * Real.exp (-(2.5/10^8 * m)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h₁]
      have := mul_le_mul_of_nonneg_right e₄ (Real.exp_pos (-(2.5/10^8 * m))).le
      linarith
    have h1 : Real.exp (-(1/10^8 * m)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : (0:ℝ) ≤ 1/10^8 * m := by positivity
      linarith)
    have hZ : 1/2 ≤ usualMass (bits k) (1/10^4) m := by linarith
    refine ⟨some k, ?_, fun y => ?_⟩
    · refine fresh_small hrow hlo hα v hv hm hM hMP hP₀.le (by linarith) (by linarith) ?_
        (by linarith)
      have h₁ : (3*(0.499/4)*(1/10^8/4) * m : ℝ) = 3*(0.499/4)*(1/10^8 * m/4) := by ring
      rw [h₁] at e₂
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith
    · refine diffLaw_atom (by linarith) (by linarith) (by linarith) (fun T =>
        (cond_le (by linarith) (by linarith) hZ T).trans ?_) y
      calc 2 * Real.exp ((bits k * Real.log (bits k) + (1-bits k) * Real.log (1-bits k) +
            1/10^4 * (Real.log (1-bits k) - Real.log (bits k))) * m)
          ≤ Real.exp (0.0009 * m) * Real.exp (-(highs k + 0.001) * m) := by
            apply mul_le_mul e₅ _ (Real.exp_pos _).le (Real.exp_pos _).le
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrow.entropy hm₀.le)
        _ = Real.exp (0.0009 * m + -(highs k + 0.001) * m) := (Real.exp_add _ _).symm
        _ ≤ _ := by
            apply Real.exp_le_exp.mpr
            have h₁ : α + 1/10^11 ≤ highs k + 0.001 - 0.0009 := by
              norm_num; linarith
            have := mul_le_mul_of_nonneg_right h₁ hm₀.le
            linarith

/-- Every law in the list is dominated by a product of admissible letters. -/
theorem newLaw_admissible : ∀ᶠ m : ℕ in atTop, ∀ k, Law (newLaw m k) ∧
    ∀ y, newLaw m k y ≤ Real.exp (1/((m:ℝ)+1)) * weight (fun _ : Fin m => sparse (newMass k)) y := by
  filter_upwards [eventually_poly_le 16 1 (show (0:ℝ) < 2.5/10^8 by norm_num)] with m e k
  have hm₀ : (0 : ℝ) < (m:ℝ) + 1 := by positivity
  have h1 : (1:ℝ) ≤ Real.exp (1/((m:ℝ)+1)) := Real.one_le_exp (by positivity)
  cases k with
  | none =>
    have hl := Law.weight (ι := Fin m) fun _ : Fin m =>
      law_sparse (p := 3/4 - 5/10^11) (by norm_num) (by norm_num)
    exact ⟨hl, fun y => le_mul_of_one_le_left (hl.nonneg y) h1⟩
  | some k =>
    have h₁ := bits_ge k
    have h₂ := bits_le k
    have htail := usual_tail k m
    have h₃ : Real.exp (-(2.5/10^8 * m)) ≤ 1/(16 * ((m:ℝ)+1)) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by simpa using e)
    set Z := usualMass (bits k) (1/10^4) m
    set x := 1/((m:ℝ)+1) with hx
    have hx₀ : 0 < x := by positivity
    have hx₁ : x ≤ 1 := by
      rw [hx, div_le_one hm₀]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have h₄ : 1/(16 * ((m:ℝ)+1)) = x/16 := by rw [hx]; field_simp
    have hZ : 1 - x/8 ≤ Z := by linarith
    have hZ₀ : 0 < Z := by linarith
    refine ⟨law_diff (by linarith) (by linarith) hZ₀, fun y =>
      (diffLaw_le (by linarith) (by linarith) hZ₀ y).trans ?_⟩
    apply mul_le_mul_of_nonneg_right
    · have h₅ : 1/Z ≤ 1 + x/4 := by
        rw [div_le_iff₀ hZ₀]; nlinarith
      calc (1/Z)^2 ≤ (1 + x/4)^2 := pow_le_pow_left₀ (by positivity) h₅ 2
        _ ≤ 1 + x := by nlinarith
        _ ≤ _ := by linarith [Real.add_one_le_exp x]
    · refine (Law.weight (ι := Fin m) fun _ : Fin m => law_sparse ?_ ?_).nonneg y
      · change 0 ≤ 1 - 2 * bits k * (1 - bits k); nlinarith
      · change 1 - 2 * bits k * (1 - bits k) ≤ 1; nlinarith

theorem newMass_ge (k : Option (Fin 8)) : 7/10 ≤ newMass k := by
  cases k with
  | none => norm_num [newMass]
  | some k => have := bits_ge k; have := bits_le k; simp only [newMass]; nlinarith

theorem newMass_le (k : Option (Fin 8)) : newMass k ≤ 19/20 := by
  cases k with
  | none => norm_num [newMass]
  | some k => have := bits_ge k; have := bits_le k; simp only [newMass]; nlinarith

end FiniteMath.SecondTerm
end
