module

public import Review.BallsSliceProof.Link

@[expose] public section

/-! # The conditional normal comparison in an environment -/

set_option linter.unusedSectionVars false
noncomputable section
namespace BallsSlice
open Finset MeasureTheory Filter Topology
open BallsNormal (lam res coef Nonaffine gauss)
open BallsGroup (Table env Same total Grouped rowsOf Alike W M Frequent places width log_top width_facts log_pow_small)
open BallsStrip (tables)
open scoped Classical

/-- Exponentials in the number of participating rows are smaller than every power of n. -/
lemma rows_small {η : ℝ} (η0 : 0 < η) (η1 : η ≤ 1 / 2) (h : ℕ) {s : ℝ} (s0 : 0 < s) :
    ∀ᶠ n : ℕ in atTop, (1 / η) ^ (2 * h * (width n + 1)) ≤ (n : ℝ) ^ s := by
  set c := Real.log (1 / η)
  have e1 : (1 : ℝ) ≤ 1 / η := by rw [le_div_iff₀ η0]; linarith
  have c0 : 0 ≤ c := Real.log_nonneg e1
  have t : Tendsto (fun L : ℝ => 2 * h * c * (L ^ (2 / 3 - 1 : ℝ) + 2 * L⁻¹)) atTop (𝓝 0) := by
    have a : Tendsto (fun L : ℝ => L ^ (2 / 3 - 1 : ℝ)) atTop (𝓝 0) := by
      have := tendsto_rpow_neg_atTop (y := 1 / 3) (by norm_num)
      convert this using 3; norm_num
    have b := tendsto_inv_atTop_zero (𝕜 := ℝ)
    simpa using (a.add (b.const_mul 2)).const_mul (2 * h * c)
  filter_upwards [(t.comp log_top).eventually_le_const s0, log_top.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hn l1 n1
  have nr : (0 : ℝ) < n := by exact_mod_cast n1
  set L := Real.log n
  have L0 : 0 < L := by linarith
  have w : (width n : ℝ) ≤ L ^ (2 / 3 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  rw [← Real.exp_log (show 0 < 1 / η by positivity), ← Real.exp_natCast_mul, Real.rpow_def_of_pos nr]
  refine Real.exp_le_exp.2 ?_
  have h1 : 2 * h * c * (L ^ (2 / 3 - 1 : ℝ) + 2 * L⁻¹) ≤ s := hn
  have h2 : 2 * h * c * (L ^ (2 / 3 - 1 : ℝ) + 2 * L⁻¹) * L = 2 * h * c * (L ^ (2 / 3 : ℝ) + 2) := by
    rw [Real.rpow_sub L0, Real.rpow_one]; field_simp
  push_cast
  calc 2 * (h : ℝ) * (width n + 1) * c ≤ 2 * h * (L ^ (2 / 3 : ℝ) + 1 + 1) * c := by gcongr
    _ = 2 * h * c * (L ^ (2 / 3 - 1 : ℝ) + 2 * L⁻¹) * L := by rw [h2]; ring
    _ ≤ s * L := by gcongr
    _ = L * s := mul_comm _ _

lemma width_top : Tendsto (fun n : ℕ => (width n : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_ceil _) ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp log_top)

/-- The three errors of the covariance. -/
lemma cov_small {η : ℝ} (η0 : 0 < η) (h : ℕ) (MM : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (δ p N : ℝ), 0 ≤ δ → δ ≤ (n : ℝ) ^ (-(1 / 16) : ℝ) → η ≤ p → p ≤ 1 - η → 0 ≤ N → N ≤ 2 * h * (width n + 1) →
      δ * (2 * MM * (2 * MM)) + (h : ℝ) ^ 4 / (width n * (width n - 1)) + N * (2 * MM * δ) ^ 2 * (4 * (width n + 2) / (p * (1 - p))) ≤ ε / Real.log n := by
  have t1 : Tendsto (fun n : ℕ => 4 * MM ^ 2 * (Real.log n ^ 1 / (n : ℝ) ^ (1 / 16 : ℝ))) atTop (𝓝 0) := by
    simpa using (log_pow_small 1 (s := 1 / 16) (by norm_num)).const_mul (4 * MM ^ 2)
  have t3 : Tendsto (fun n : ℕ => 384 * h * MM ^ 2 / η ^ 2 * (Real.log n ^ 3 / (n : ℝ) ^ (1 / 8 : ℝ))) atTop (𝓝 0) := by
    simpa using (log_pow_small 3 (s := 1 / 8) (by norm_num)).const_mul (384 * h * MM ^ 2 / η ^ 2)
  have t2 : Tendsto (fun n : ℕ => 2 * (h : ℝ) ^ 4 * Real.log n ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (y := 1 / 3) (by norm_num)).comp log_top).const_mul (2 * (h : ℝ) ^ 4)
  have e3 : 0 < ε / 3 := by positivity
  filter_upwards [t1.eventually_le_const e3, t2.eventually_le_const e3, t3.eventually_le_const e3, width_facts, width_top.eventually_ge_atTop 2, eventually_ge_atTop 1]
    with n a1 a2 a3 wf w2 n1 δ p N δ0 hδ p0 p1 N0 hN
  obtain ⟨l1, -, w3⟩ := wf
  have nr : (0 : ℝ) < n := by exact_mod_cast n1
  set L := Real.log n
  set K : ℝ := ((width n : ℕ) : ℝ)
  have L0 : 0 < L := by linarith
  have wL : L ^ (2 / 3 : ℝ) ≤ K := Nat.le_ceil _
  have inv16 : (n : ℝ) ^ (-(1 / 16) : ℝ) = 1 / (n : ℝ) ^ (1 / 16 : ℝ) := by
    rw [Real.rpow_neg nr.le]; exact (one_div _).symm
  have inv8 : ((n : ℝ) ^ (-(1 / 16) : ℝ)) ^ 2 = 1 / (n : ℝ) ^ (1 / 8 : ℝ) := by
    rw [inv16, div_pow, one_pow, ← Real.rpow_natCast, ← Real.rpow_mul nr.le]; norm_num
  have b1 : δ * (2 * MM * (2 * MM)) * L ≤ ε / 3 := by
    refine le_trans ?_ a1
    calc _ ≤ (n : ℝ) ^ (-(1 / 16) : ℝ) * (2 * MM * (2 * MM)) * L := by
          have : 0 ≤ 2 * MM * (2 * MM) := mul_self_nonneg _
          gcongr
      _ = _ := by rw [inv16]; ring
  have b2 : (h : ℝ) ^ 4 / (K * (K - 1)) * L ≤ ε / 3 := by
    refine le_trans ?_ a2
    have k1 : K / 2 ≤ K - 1 := by linarith
    have k2 : (L ^ (2 / 3 : ℝ)) ^ 2 / 2 ≤ K * (K - 1) := by
      calc _ ≤ K ^ 2 / 2 := by gcongr
        _ = K * (K / 2) := by ring
        _ ≤ _ := by gcongr
    have L3 : 0 < L ^ (2 / 3 : ℝ) := by positivity
    have e : (L ^ (2 / 3 : ℝ)) ^ 2 = L * L ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul L0.le]
      nth_rewrite 2 [← Real.rpow_one L]
      rw [← Real.rpow_add L0]; norm_num
    calc _ ≤ (h : ℝ) ^ 4 / ((L ^ (2 / 3 : ℝ)) ^ 2 / 2) * L := by gcongr
      _ = _ := by rw [e, Real.rpow_neg L0.le]; field_simp
  have b3 : N * (2 * MM * δ) ^ 2 * (4 * (K + 2) / (p * (1 - p))) * L ≤ ε / 3 := by
    refine le_trans ?_ a3
    have s1 : η ^ 2 ≤ p * (1 - p) := by nlinarith
    have k1 : K + 1 ≤ 3 * L := by linarith
    have k0 : 0 ≤ K := by linarith
    have s2 : 0 < p * (1 - p) := lt_of_lt_of_le (by positivity) s1
    have s3 : 0 ≤ 4 * (K + 2) / (p * (1 - p)) := div_nonneg (by positivity) s2.le
    have k2 : K + 2 ≤ 4 * L := by linarith
    calc _ ≤ (2 * h * (3 * L)) * (2 * MM * δ) ^ 2 * (4 * (4 * L) / η ^ 2) * L := by
          have : N ≤ 2 * h * (3 * L) := hN.trans (by gcongr)
          gcongr
      _ = 384 * h * MM ^ 2 / η ^ 2 * L ^ 3 * δ ^ 2 := by ring
      _ ≤ 384 * h * MM ^ 2 / η ^ 2 * L ^ 3 * ((n : ℝ) ^ (-(1 / 16) : ℝ)) ^ 2 := by gcongr
      _ = _ := by rw [inv8]; ring
  rw [le_div_iff₀ L0, add_mul, add_mul]; linarith

theorem conditional {η B : ℝ} (η0 : 0 < η) (B0 : 0 ≤ B) (h D : ℕ) {f : ℕ → ℝ} (hf : Nonaffine h f) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n → ∀ (G : Type) [Fintype G] (ρ : Fin n → Option G), Grouped (width n) ρ →
      ∀ X₀ ∈ tables n d, Frequent h (d / n) ρ X₀ → ∀ L : Fin 2 → Finset (Fin n), (∀ i, L i ∈ places ρ h) →
        ∃ (m : ℕ) (v : Fin 2 → Fin m → ℝ), (∀ i j, |∑ k, v i k * v j k - BallsGumbel.rho h (d / n) f #(L i ∩ L j)| ≤ ε / Real.log n) ∧
          ∀ (T : Type) [Fintype T] (c : T → Fin 2 → ℝ), (∀ a i, |c a i| ≤ B) → ∀ t : T → ℝ,
            (#{X ∈ env ρ d X₀ | ∀ a, t a ≤ ∑ i, c a i * ((W h (d / n) f X (L i) - M h (d / n) f ρ X₀ (L i)) / Real.sqrt n)} : ℝ) / #(env ρ d X₀) ≤
              (1 + ε) * (gauss (Fin m)).real {ξ | ∀ a, t a - (n : ℝ) ^ (-(1 / 2) + ε) < ∑ i, c a i * ∑ k, v i k * ξ k} + 1 / (n : ℝ) ^ D ∧
            (gauss (Fin m)).real {ξ | ∀ a, t a + (n : ℝ) ^ (-(1 / 2) + ε) < ∑ i, c a i * ∑ k, v i k * ξ k} ≤
              (1 + ε) * ((#{X ∈ env ρ d X₀ | ∀ a, t a < ∑ i, c a i * ((W h (d / n) f X (L i) - M h (d / n) f ρ X₀ (L i)) / Real.sqrt n)} : ℝ) / #(env ρ d X₀)) +
                1 / (n : ℝ) ^ D := by
  by_cases η1 : η ≤ 1 / 2
  swap
  · refine ⟨1, fun n d hn d1 d2 => ?_⟩
    have nr : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push Not at η1
    nlinarith
  obtain ⟨n₁, H⟩ := compare η0 η1 B0 2 h D hf hε
  set s : ℝ := min (1 / 200) (ε / 6) with hs
  have s0 : 0 < s := lt_min (by norm_num) (by positivity)
  have big : ∀ (C s : ℝ), 0 < s → ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) ^ s := fun C s hs =>
    ((tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C
  obtain ⟨n₂, h₂⟩ := eventually_atTop.1 ((((rows_small η0 η1 h s0).and (cov_small η0 h ((1 / η) ^ h) hε)).and
    ((big 2 (1 / 200) (by norm_num)).and (big 2 (1 / 16) (by norm_num)))).and
      ((big (104 * (1 + 2 * (B * (1 / η) ^ h)) ^ 2) (ε / 2) (by positivity)).and (width_top.eventually_ge_atTop 2)))
  refine ⟨max (max n₁ n₂) 1, fun n d hn d1 d2 G _ ρ hρ X₀ h₀ ft L hL => ?_⟩
  obtain ⟨⟨⟨x1, cs⟩, g1, g2⟩, g3, w2⟩ := h₂ n (by omega)
  have n0 : 0 < n := by omega
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have nr1 : (1 : ℝ) ≤ n := by exact_mod_cast n0
  have p0 : η ≤ d / n := by rw [le_div_iff₀ nr]; exact d1
  have p1 : (d / n : ℝ) ≤ 1 - η := by rw [div_le_iff₀ nr]; exact d2
  -- the participating groups
  let F : Finset G := univ.biUnion fun i => (L i).biUnion fun k => univ.filter fun g => ρ k = some g
  have cF : #F ≤ 2 * h := by
    refine card_biUnion_le.trans ?_
    calc _ ≤ ∑ _i : Fin 2, h := by
          refine sum_le_sum fun i _ => card_biUnion_le.trans ?_
          calc _ ≤ ∑ _k ∈ L i, 1 := sum_le_sum fun k _ => card_le_one.2 fun a ha b hb =>
                Option.some.inj ((mem_filter.1 ha).2.symm.trans (mem_filter.1 hb).2)
            _ = h := by rw [sum_const, smul_eq_mul, mul_one]; exact (mem_filter.1 (hL i)).2.1
      _ = _ := by simp
  have sub : ∀ i, L i ⊆ rowsOf ρ F := fun i k hk => by
    obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 ((mem_filter.1 (hL i)).2.2 k hk)
    exact mem_rows.2 ⟨g, mem_biUnion.2 ⟨i, mem_univ _, mem_biUnion.2 ⟨k, hk, mem_filter.2 ⟨mem_univ _, hg⟩⟩⟩, hg⟩
  choose I hI using fun i => up_of (ρ := ρ) (F := F) (sub i)
  have cI : ∀ i, #(I i) = h := fun i => by rw [← (mem_filter.1 (hL i)).2.1, ← hI i]; exact (card_map _).symm
  have cS : Fintype.card (Row ρ F) ≤ 2 * h * (width n + 1) := by
    have : Fintype.card (Row ρ F) = #(rowsOf ρ F) := by
      have := count_row (ρ := ρ) (F := F) (P := fun k => k ∈ rowsOf ρ F) (Q := fun _ => True) (fun k => by simp [row_mem k]) fun _ h => h
      simp only [filter_true, card_univ, filter_mem_eq_inter, univ_inter] at this; exact this
    rw [this]; exact (BallsGroup.rowsOf_card hρ F).trans (Nat.mul_le_mul_right _ cF)
  have e1 : (1 : ℝ) ≤ 1 / η := by rw [le_div_iff₀ η0]; linarith
  set x : ℝ := (1 / η) ^ Fintype.card (Row ρ F) with hx
  have x0 : 0 < x := by positivity
  have xs : x ≤ (n : ℝ) ^ s := (pow_le_pow_right₀ e1 cS).trans x1
  have xa : x ≤ (n : ℝ) ^ (1 / 200 : ℝ) := xs.trans (Real.rpow_le_rpow_of_exponent_le nr1 (min_le_left _ _))
  have xb : x ≤ (n : ℝ) ^ (ε / 6) := xs.trans (Real.rpow_le_rpow_of_exponent_le nr1 (min_le_right _ _))
  have δx : (n : ℝ) ^ (-(1 / 8) : ℝ) / η ^ Fintype.card (Row ρ F) = (n : ℝ) ^ (-(1 / 8) : ℝ) * x := by
    rw [hx, one_div_pow, div_eq_mul_one_div]
  have δ1 : (n : ℝ) ^ (-(1 / 8) : ℝ) / η ^ Fintype.card (Row ρ F) ≤ (n : ℝ) ^ (-(1 / 16) : ℝ) := by
    rw [δx]
    calc _ ≤ (n : ℝ) ^ (-(1 / 8) : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) := by
          gcongr; exact xa.trans (Real.rpow_le_rpow_of_exponent_le nr1 (by norm_num))
      _ = _ := by rw [← Real.rpow_add nr]; norm_num
  have δ2 : (n : ℝ) ^ (-(1 / 16) : ℝ) ≤ 1 / 2 := by rw [Real.rpow_neg nr.le, ← one_div]; gcongr
  have Pn : 2 * x ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by
    calc _ ≤ (n : ℝ) ^ (1 / 200 : ℝ) * (n : ℝ) ^ (1 / 200 : ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_add nr]; norm_num
  have sz : ∀ k : Row ρ F, width n ≤ size (grp ρ F) k ∧ size (grp ρ F) k ≤ width n + 1 := fun k => by
    obtain ⟨g, _, _, e⟩ := grp_size k
    rw [e]; rcases hρ g with q | q <;> omega
  obtain ⟨m, v, cov, tails⟩ := H n d (by omega) n0 (d / n) ((n : ℝ) ^ (-(1 / 8) : ℝ)) p0 p1 (Row ρ F) (Lab G) (grp ρ F) (read ρ F X₀) (width n)
    (fun k => by simp only [mem_read]; exact (mem_filter.1 h₀).2.1 (row k)) (by exact_mod_cast w2) sz (freq_read cF ft) (δ1.trans δ2) Pn I cI
  refine ⟨m, v, fun i j => ?_, fun T _ c hc t => ?_⟩
  · have := cov i j
    have ci : #(I i ∩ I j) = #(L i ∩ L j) := by rw [← hI i, ← hI j]; unfold up; rw [← map_inter, card_map]
    rw [ci] at this
    refine this.trans (cs _ _ _ (by positivity) δ1 p0 p1 (Nat.cast_nonneg _) ?_)
    exact_mod_cast cS
  · obtain ⟨t1, t2⟩ := tails T c hc t
    have sh : 13 * (1 + ((2 : ℕ) : ℝ) * (B * (1 / η) ^ h)) ^ 2 * (2 * x) ^ 3 / Real.sqrt n ≤ (n : ℝ) ^ (-(1 / 2) + ε) := by
      have x3 : x ^ 3 ≤ (n : ℝ) ^ (ε / 2) := by
        calc _ ≤ ((n : ℝ) ^ (ε / 6)) ^ 3 := by gcongr
          _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul nr.le]; congr 1; push_cast; ring
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg nr.le, add_comm (-(1 / 2) : ℝ), Real.rpow_add nr]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      push_cast
      calc _ = 104 * (1 + 2 * (B * (1 / η) ^ h)) ^ 2 * x ^ 3 := by ring
        _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by gcongr
        _ = _ := by rw [← Real.rpow_add nr]; congr 1; ring
    have Wr : ∀ X i, W h (d / n) f X (L i) = ∑ j, cell h (d / n) f (I i) (read ρ F X j) := fun X i => by rw [← hI i]; exact W_read X (I i)
    have Mr : ∀ i, M h (d / n) f ρ X₀ (L i) = ∑ j, psi h (d / n) f (grp ρ F) (I i) (read ρ F X₀ j) := fun i => by rw [← hI i]; exact M_read X₀ (I i)
    have r1 := env_ratio (ρ := ρ) (F := F) h₀ fun y => ∀ a, t a ≤ ∑ i, c a i * ((∑ j, cell h (d / n) f (I i) (y j) - ∑ j, psi h (d / n) f (grp ρ F) (I i) (read ρ F X₀ j)) / Real.sqrt n)
    have r2 := env_ratio (ρ := ρ) (F := F) h₀ fun y => ∀ a, t a < ∑ i, c a i * ((∑ j, cell h (d / n) f (I i) (y j) - ∑ j, psi h (d / n) f (grp ρ F) (I i) (read ρ F X₀ j)) / Real.sqrt n)
    simp only [Wr, Mr]
    constructor
    · refine le_trans (le_of_eq ?_) (t1.trans ?_)
      · convert r1
      refine add_le_add (mul_le_mul_of_nonneg_left (measureReal_mono fun ξ hξ a => ?_) (by positivity)) le_rfl
      exact lt_of_le_of_lt (sub_le_sub_left sh _) (hξ a)
    · refine le_trans (measureReal_mono ?_) (t2.trans (le_of_eq ?_))
      · intro ξ hξ a
        exact lt_of_le_of_lt (by have := sh; linarith) (hξ a)
      · congr 2; convert r2.symm

end BallsSlice
