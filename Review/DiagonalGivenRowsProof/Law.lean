module

public import Review.DiagonalGivenRowsProof.Glue
public import Review.DiagonalLogProof.Average
public import Review.MarginPairs.Solution
public import Review.MarginCost.Solution

@[expose] public section

/-! # The law with prescribed rows is close to the law without

Prescribing h rows costs a factor e^(O(n)), regularity a factor e^(O(n log n)). So both laws are coupled with o(n^2) expected mismatches. -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalGiven
open Finset DiagonalLog
open FiniteMath.Verification.DiagonalIdentities (Regular density)
open FiniteMath.Verification.MarginPairs (DenseEnumeration)
open scoped Classical

/-- The rows at the places ρ are the rows u. -/
def Given {m n h : ℕ} (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool) (H : Fin m → Fin n → Bool) : Prop := ∀ i, H (ρ i) = u i

theorem dens_mul {n d : ℕ} (hn : 1 ≤ n) : (d : ℝ) = density n d * n := by
  have : (n : ℝ) ≠ 0 := by positivity
  rw [density]; field_simp

theorem dens_mul' {m n d e : ℕ} (hn : 1 ≤ n) (h : m * d = n * e) : (e : ℝ) = density n d * m := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have h' : (m : ℝ) * d = n * e := by exact_mod_cast h
  rw [density]; field_simp; linarith

/-- The cost of h rows. -/
theorem given_prob (cgm : DenseEnumeration) (h : ℕ) {lam η : ℝ} (hl : 0 < lam) (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ m n : ℕ,
    n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ d e : ℕ, m * d = n * e → η ≤ density n d → density n d ≤ 1 - η →
      ∀ (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool), (∀ i, #{j | u i j = true} = d) →
        ∃ L : ℝ, FiniteMath.Verification.DiagonalIdentities.pr m n d e (Given ρ u) = Real.exp (-L) ∧ L ≤ C * n := by
  obtain ⟨n₀, hn₀⟩ := FiniteMath.Verification.MarginPairs.few_rows cgm h hl hη (δ := 1 / 2) (by norm_num)
  refine ⟨Real.log 2 + (h : ℝ) ^ 2 / (2 * lam * η ^ 2) + h * Real.log 2, by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity,
    max n₀ 1, le_max_right _ _, ?_⟩
  intro m n hn hm hmn d e hde h1 h2 ρ u hu
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have n0 : (0 : ℝ) < n := by linarith
  have m0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have hp := hn₀ m n ((le_max_left _ _).trans hn) hm hmn (density n d) h1 h2 d e (dens_mul hn1) (dens_mul' hn1 hde) ρ u hu
  set p := density n d with hpd
  change |(n.choose d : ℝ) ^ h * FiniteMath.Verification.DiagonalIdentities.pr m n d e (Given ρ u) / _ - 1| ≤ _ at hp
  set P := FiniteMath.Verification.DiagonalIdentities.pr m n d e (Given ρ u) with hP
  have hd : d ≤ n := by
    have : (d : ℝ) ≤ n := by rw [dens_mul hn1]; nlinarith
    exact_mod_cast this
  have b0 : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos hd
  have b1 : (n.choose d : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n d
  have pp : 0 < p * (1 - p) := mul_pos (by linarith) (by linarith)
  have pp2 : η ^ 2 ≤ p * (1 - p) := by rw [pow_two]; exact mul_le_mul h1 (by linarith) hη.le (by linarith)
  set X := ∑ j, ((#{i | u i j = true} : ℝ) - p * h) ^ 2 with hX
  have X1 : X ≤ n * (h : ℝ) ^ 2 := by
    have : ∀ j ∈ (univ : Finset (Fin n)), ((#{i | u i j = true} : ℝ) - p * h) ^ 2 ≤ (h : ℝ) ^ 2 := by
      intro j _
      have c1 : (#{i | u i j = true} : ℝ) ≤ h := by exact_mod_cast (card_le_univ _).trans (by simp)
      have c0 : (0 : ℝ) ≤ #{i | u i j = true} := Nat.cast_nonneg _
      have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
      have : p * h ≤ h := by nlinarith
      have : 0 ≤ p * h := by have : 0 < p := by linarith
                             positivity
      exact sq_le_sq.mpr (by rw [abs_le]; constructor <;> rw [abs_of_nonneg h0] <;> linarith)
    exact (sum_le_sum this).trans (by simp)
  have X0 : 0 ≤ X := by positivity
  set E := 1 / (2 * (m : ℝ)) * (n * h - (p * (1 - p))⁻¹ * X) with hE
  have E1 : -((h : ℝ) ^ 2 / (2 * lam * η ^ 2)) ≤ E := by
    have q : (p * (1 - p))⁻¹ * X ≤ (η ^ 2)⁻¹ * (n * (h : ℝ) ^ 2) := by gcongr
    have q2 : (1 / (2 * (m : ℝ))) ≤ 1 / (2 * (lam * n)) := by gcongr
    have q3 : 1 / (2 * (m : ℝ)) * ((η ^ 2)⁻¹ * (n * (h : ℝ) ^ 2)) ≤ 1 / (2 * (lam * n)) * ((η ^ 2)⁻¹ * (n * (h : ℝ) ^ 2)) := by gcongr
    have q4 : 1 / (2 * (lam * n)) * ((η ^ 2)⁻¹ * (n * (h : ℝ) ^ 2)) = (h : ℝ) ^ 2 / (2 * lam * η ^ 2) := by field_simp
    have q5 : 1 / (2 * (m : ℝ)) * (-((η ^ 2)⁻¹ * (n * (h : ℝ) ^ 2))) ≤ E := by
      rw [hE]; have : (0 : ℝ) ≤ n * h := by positivity
      gcongr; linarith
    linarith
  have g : 1 / 2 * Real.exp E ≤ (n.choose d : ℝ) ^ h * P := by
    have := (abs_le.mp hp).1
    have k : 1 / 2 ≤ (n.choose d : ℝ) ^ h * P / Real.exp E := by linarith
    rwa [le_div_iff₀ (Real.exp_pos _)] at k
  have P0 : 0 < P := by
    have : 0 < (n.choose d : ℝ) ^ h * P := lt_of_lt_of_le (by positivity) g
    exact (pos_iff_pos_of_mul_pos this).mp (by positivity)
  refine ⟨-Real.log P, by rw [neg_neg, Real.exp_log P0], ?_⟩
  have lg := Real.log_le_log (by positivity) g
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_mul (by positivity) P0.ne', Real.log_pow, one_div, Real.log_inv] at lg
  have lb : Real.log (n.choose d) ≤ n * Real.log 2 := by
    rw [← Real.log_pow]; exact Real.log_le_log b0 b1
  have l2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hh : (h : ℝ) * Real.log (n.choose d) ≤ h * (n * Real.log 2) := by gcongr
  have z : 0 ≤ (h : ℝ) ^ 2 / (2 * lam * η ^ 2) := by positivity
  nlinarith

/-- The probability of regularity under independent bits. -/
theorem regular_prob {lam η : ℝ} (hl : 0 < lam) (hη : 0 < η) : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ m n : ℕ,
    n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ d e : ℕ, m * d = n * e → η ≤ density n d → density n d ≤ 1 - η →
      ∃ c : ℝ, 0 < c ∧ (∀ H : Fin m → Fin n → Bool, Regular d e H → ∏ i, ∏ j, bw (density n d) (H i j) = c) ∧
        Real.exp (-(n * Real.log (2 * n) + n)) ≤ #(fam m n d e fun _ => True) * c := by
  by_cases hη' : η ≤ 1 / 2
  swap
  · exact ⟨1, le_rfl, fun m n _ _ _ d e _ h1 h2 => absurd (h1.trans h2) (by linarith)⟩
  obtain ⟨M₀, h0⟩ := FiniteMath.Verification.MarginCost.regular_cost hη hη' (ε := 1) one_pos
  obtain ⟨n₂, h3⟩ := exists_nat_ge ((M₀ : ℝ) / lam)
  refine ⟨max n₂ 1, le_max_right _ _, ?_⟩
  intro m n hn hm hmn d e hde h1 h2
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have n0 : (0 : ℝ) < n := by linarith
  have m0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have hM : M₀ ≤ m := by
    have a : (n₂ : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
    rw [div_le_iff₀ hl] at h3
    have : (M₀ : ℝ) ≤ m := by nlinarith
    exact_mod_cast this
  obtain ⟨hb, -⟩ := h0 m n hM hmn (density n d) h1 h2 d e (dens_mul hn1) (dens_mul' hn1 hde)
  set p := density n d with hp
  have p0 : 0 < p := by linarith
  have p1 : p < 1 := by linarith
  have ew : ∀ H : Fin m → Fin n → Bool, Regular d e H → ∏ i, ∏ j, bw p (H i j) = (p ^ d * (1 - p) ^ (n - d)) ^ m := by
    intro H hH
    have : ∀ i, ∏ j, bw p (H i j) = p ^ d * (1 - p) ^ (n - d) := by
      intro i
      unfold bw
      rw [prod_ite, prod_const, prod_const, hH.1 i]
      congr 2
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (p := fun j => H i j = true)
      rw [hH.1 i, card_univ, Fintype.card_fin] at this; omega
    simp only [this, prod_const, card_univ, Fintype.card_fin]
  refine ⟨_, by have : 0 < 1 - p := by linarith
                positivity, ew, ?_⟩
  set c := (p ^ d * (1 - p) ^ (n - d)) ^ m with hc
  have pe : FiniteMath.Verification.MarginCost.prob p (fun _ : Fin m => d) (fun _ : Fin n => e) = #(fam m n d e fun _ => True) * c := by
    unfold FiniteMath.Verification.MarginCost.prob
    rw [← sum_filter]
    have ee : (univ.filter fun Y : Fin m → Fin n → Bool => FiniteMath.Verification.MarginCost.HasSums Y (fun _ => d) fun _ => e) = fam m n d e fun _ => True := by
      ext H; rw [mem_fam, mem_filter]
      exact ⟨fun h => ⟨h.2, trivial⟩, fun h => ⟨mem_univ _, h.1⟩⟩
    rw [ee]
    refine (sum_congr rfl fun H hH => ew H (mem_fam.mp hH).1).trans ?_
    rw [sum_const, nsmul_eq_mul]
  rw [← pe]
  refine le_trans ?_ hb
  have v1 : 2 * Real.pi * (p * (1 - p)) ≤ 2 := by
    have : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have := Real.pi_lt_four; have := Real.pi_pos
    nlinarith [mul_pos p0 (by linarith : 0 < 1 - p)]
  have v0 : 0 < 2 * Real.pi * (p * (1 - p)) := by have := Real.pi_pos; have : 0 < 1 - p := by linarith
                                                  positivity
  have mn : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have r : ∀ (M y : ℝ), 0 < M → M ≤ n → 0 ≤ y → y ≤ n → Real.exp (-(n / 2 * Real.log (2 * n))) ≤ (2 * Real.pi * (p * (1 - p)) * M) ^ (-y / 2) := by
    intro M y M0 M1 y0 y1
    rw [Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.mpr
    have l1 : Real.log (2 * Real.pi * (p * (1 - p)) * M) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by gcongr)
    have l0 : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
    have : y / 2 * Real.log (2 * Real.pi * (p * (1 - p)) * M) ≤ n / 2 * Real.log (2 * n) :=
      (mul_le_mul_of_nonneg_left l1 (by positivity)).trans (by gcongr)
    linarith
  unfold FiniteMath.Verification.MarginCost.B
  calc _ = Real.exp (-(n / 2 * Real.log (2 * n))) * Real.exp (-(n / 2 * Real.log (2 * n))) * Real.exp (-(1 * n)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := by gcongr
                · exact r m n m0 mn n0.le le_rfl
                · exact r n m n0 le_rfl m0.le mn

/-- The coupling. -/
theorem transport (cgm : DenseEnumeration) (h : ℕ) {lam η θ : ℝ} (hl : 0 < lam) (hη : 0 < η) (hθ : 0 < θ) : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ m n : ℕ,
    n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ d e : ℕ, m * d = n * e → η ≤ density n d → density n d ≤ 1 - η →
      ∀ (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool), (∀ i, #{j | u i j = true} = d) →
        ∃ w : (Fin m → Fin n → Bool) → (Fin m → Fin n → Bool) → ℝ, (∀ x y, 0 ≤ w x y) ∧
          (∀ x, ∑ y, w x y = uni (fam m n d e (Given ρ u)) x) ∧ (∀ y, ∑ x, w x y = uni (fam m n d e fun _ => True) y) ∧
          ∑ x, ∑ y, w x y * mis x y ≤ θ * (n : ℝ) ^ 2 := by
  obtain ⟨C, C0, n₁, h11, hp⟩ := given_prob cgm h hl hη
  obtain ⟨n₂, h21, hr⟩ := regular_prob hl hη
  have lim : Filter.Tendsto (fun n : ℕ => Real.log (2 * n) / (2 * n) * 2 + (2 + C) / n) Filter.atTop (nhds (0 * 2 + 0)) := by
    have t2 : Filter.Tendsto (fun n : ℕ => 2 * (n : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    refine Filter.Tendsto.add (Filter.Tendsto.mul_const _ ?_) (tendsto_const_div_atTop_nhds_zero_nat _)
    have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp t2
    exact this
  rw [zero_mul, zero_add] at lim
  obtain ⟨n₃, h3⟩ := Filter.eventually_atTop.1 (lim.eventually (gt_mem_nhds (show 0 < θ ^ 2 / 16 by positivity)))
  refine ⟨max (max n₁ n₂) n₃, h11.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro m n hn hm hmn d e hde h1 h2 ρ u hu
  have hna : n₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hnb : n₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have g3 := h3 n ((le_max_right _ _).trans hn)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast h11.trans hna
  have n0 : (0 : ℝ) < n := by linarith
  obtain ⟨L, hL, L1⟩ := hp m n hna hm hmn d e hde h1 h2 ρ u hu
  obtain ⟨c, c0, hc, hb⟩ := hr m n hnb hm hmn d e hde h1 h2
  obtain ⟨f0, t0, -⟩ := fam_pos hL
  set S1 := fam m n d e (Given ρ u) with hS1
  set S2 := fam m n d e fun _ => True with hS2
  have e2 : S2 = univ.filter fun H : Fin m → Fin n → Bool => Regular d e H := by ext H; rw [hS2, mem_fam, mem_filter]; simp
  rw [← e2] at t0
  have n1' : S1.Nonempty := card_pos.mp (by exact_mod_cast f0)
  have n2' : S2.Nonempty := card_pos.mp (by exact_mod_cast t0)
  obtain ⟨w, a, b, c', cost⟩ := glue_tab (δ := density n d) (t := 4 / θ) (by linarith) (by linarith) (by positivity) c0 n1' n2'
    (fun H hH => hc H (mem_fam.mp hH).1) (fun H hH => hc H (mem_fam.mp hH).1)
  refine ⟨w, a, b, c', cost.trans ?_⟩
  have l2 : -Real.log (#S2 * c) ≤ n * Real.log (2 * n) + n := by
    have := Real.log_le_log (Real.exp_pos _) hb
    rw [Real.log_exp] at this; linarith
  have l1 : -Real.log (#S1 * c) ≤ n * Real.log (2 * n) + n + C * n := by
    have : (#S1 : ℝ) = Real.exp (-L) * #S2 := by
      rw [pr_eq, ← e2, div_eq_iff t0.ne'] at hL; exact hL
    rw [this, mul_assoc, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]; linarith
  have mn : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have k : 2 * (n * Real.log (2 * n)) + 2 * n + C * n ≤ θ ^ 2 / 16 * (2 * n ^ 2) := by
    have := mul_le_mul_of_nonneg_right g3.le (show 0 ≤ 2 * (n : ℝ) ^ 2 by positivity)
    refine le_trans ?_ this
    have e : (Real.log (2 * n) / (2 * n) * 2 + (2 + C) / n) * (2 * (n : ℝ) ^ 2) = 2 * (n * Real.log (2 * n)) + 2 * (2 * n + C * n) := by field_simp
    rw [e]; nlinarith
  calc _ ≤ 4 / θ * (θ ^ 2 / 16 * (2 * n ^ 2)) + 2 * ((n : ℝ) * n) / (4 / θ) := by
        gcongr; linarith
    _ = θ * n ^ 2 := by field_simp; ring

end DiagonalGiven
