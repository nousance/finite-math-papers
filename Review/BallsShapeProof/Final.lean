module

public import Review.BallsShapeProof.Pairs

@[expose] public section

/-! The choice of constants and the theorem. -/

noncomputable section
namespace BallsShape
open Finset Module
open scoped Classical
open BallsFill BallsEnt

variable {n r : ℕ}

def ball (r d : ℕ) (X : Table n) : Finset (Table n) := (tables n d).filter fun Y => (difference Y X).rank ≤ r

lemma low_step {η p : ℝ} (hη : 0 < η) (h0 : η ≤ p) (h1 : p ≤ 1 - η) (hr : 1 ≤ r) : mean r p ≤ mean (r + 1) p - η ^ (r + 1) * Real.log 2 := by
  have p0 : 0 < p := by linarith
  have p1 : p < 1 := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : η ^ (r + 1) * Real.log 2 ≤ mean 2 p := by
    rw [mean_two]
    have : η ^ (r + 1) ≤ η ^ 2 := pow_le_pow_of_le_one hη.le (by linarith) (by omega)
    have h3 : η ^ 2 ≤ 2 * (p * (1 - p)) := by nlinarith
    exact mul_le_mul_of_nonneg_right (this.trans h3) hl2.le
  have h4 := incr_mono p0 p1 hr
  rw [mean_one] at h4
  norm_num at h4
  linarith

lemma fiber_sub {d : ℕ} {X : Table n} (hX : Regular X d) : (idx r n).biUnion (fib d X) ⊆ ball r d X := by
  intro Y hY
  obtain ⟨⟨a, I⟩, hs, hY⟩ := mem_biUnion.1 hY
  have hI := (mem_powersetCard.1 (mem_product.1 hs).2).2
  cases a
  · have h := mem_rowFiber.1 (show Y ∈ rowFiber d I X from hY)
    exact mem_filter.2 ⟨mem_tables.2 h.1, row_rank hX h.1 I hI h.2⟩
  · have h := mem_fib_col.1 (show Y ∈ colFiber d I X from hY)
    exact mem_filter.2 ⟨mem_tables.2 h.1, col_rank hX h.1 I hI h.2⟩

/-- Members of the ball outside every fiber. -/
def outside (r d : ℕ) (X : Table n) : Finset (Table n) := (ball r d X).filter fun Y =>
  ∀ I : Finset (Fin n), #I = r + 1 → Y ∉ rowFiber d I X ∧ Y ∉ colFiber d I X

lemma ball_split {d : ℕ} {X : Table n} (hX : Regular X d) : #(ball r d X) = #((idx r n).biUnion (fib d X)) + #(outside r d X) := by
  have h1 : (ball r d X).filter (fun Y => ¬ ∀ I : Finset (Fin n), #I = r + 1 → Y ∉ rowFiber d I X ∧ Y ∉ colFiber d I X) = (idx r n).biUnion (fib d X) := by
    ext Y
    simp only [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨_, h⟩
      push Not at h
      obtain ⟨I, hI, h⟩ := h
      by_cases h2 : Y ∈ rowFiber d I X
      · exact ⟨(false, I), mem_product.2 ⟨mem_univ _, mem_powersetCard.2 ⟨subset_univ _, hI⟩⟩, h2⟩
      · exact ⟨(true, I), mem_product.2 ⟨mem_univ _, mem_powersetCard.2 ⟨subset_univ _, hI⟩⟩, h h2⟩
    · rintro ⟨⟨a, I⟩, hs, hY⟩
      refine ⟨fiber_sub hX (mem_biUnion.2 ⟨(a, I), hs, hY⟩), fun h => ?_⟩
      have hI := (mem_powersetCard.1 (mem_product.1 hs).2).2
      cases a
      · exact (h I hI).1 hY
      · exact (h I hI).2 hY
  rw [← h1, add_comm]
  exact (Finset.card_filter_add_card_filter_not _).symm

lemma idx_sum {d : ℕ} (X : Table n) : ∑ s ∈ idx r n, (#(fib d X s) : ℝ) =
    ∑ I ∈ powersetCard (r + 1) (univ : Finset (Fin n)), ((#(rowFiber d I X) : ℝ) + #(colFiber d I X)) := by
  unfold idx
  rw [Finset.sum_product, Fintype.sum_bool, Finset.sum_add_distrib, add_comm]; rfl

theorem constants (r : ℕ) (hr : 1 ≤ r) {η : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2) : ∃ (k : ℕ) (γ : ℝ) (N : ℕ), 0 < γ ∧ 1 ≤ N ∧
    ∀ n : ℕ, N ≤ n → ∀ (d : ℕ) (X : Table n), η ≤ (d : ℝ) / n → (d : ℝ) / n ≤ 1 - η → Regular X d →
      Pat k γ (d / n) X → Pat k γ (d / n) (transpose X) →
      (#(outside r d X) : ℝ) ≤ Real.exp ((mean (r + 1) (d / n) - η ^ (r + 1) * Real.log 2 / 2) * n) ∧
      ∑ s ∈ idx r n, (#(fib d X s) : ℝ) - #((idx r n).biUnion (fib d X)) ≤ Real.exp ((mean (r + 1) (d / n) - η ^ (r + 1) * Real.log 2 / 2) * n) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = η ^ (r + 1) * Real.log 2 := ⟨_, rfl⟩
  have hΔ0 : 0 < Δ := by rw [hΔ]; positivity
  obtain ⟨l, hl⟩ : ∃ l, l = 32 / Δ := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; positivity
  have hel : Real.exp (-l) ≤ Δ / 32 := by
    rw [Real.exp_neg, show Δ / 32 = l⁻¹ by rw [hl, inv_div]]
    exact inv_anti₀ hl0 (by have := Real.add_one_le_exp l; linarith)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 * l + (r + 3 ^ r) * Real.log 3 := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Δ / 32 / E := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδE : δ * E = Δ / 32 := by rw [hδ]; field_simp
  have h3r : (0 : ℝ) < 3 ^ r := by positivity
  obtain ⟨K0, hK0⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (4 * 3 ^ r) by positivity) (show 1 - η < 1 by linarith)
  obtain ⟨K, hK⟩ : ∃ K, K = K0 + 1 := ⟨_, rfl⟩
  have hK1 : 3 ^ r * (1 - η) ^ K ≤ δ / 4 := by
    have h2 : (1 - η) ^ K ≤ (1 - η) ^ K0 := by rw [hK]; exact pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
    have h3 := mul_le_mul_of_nonneg_left (h2.trans hK0.le) h3r.le
    refine h3.trans (le_of_eq ?_); field_simp
  obtain ⟨k, hk⟩ : ∃ k, k = r * K := ⟨_, rfl⟩
  have hkr : r ≤ k := by rw [hk, hK]; exact Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 2 ^ k * (k * Real.log 2) + 1 := ⟨_, rfl⟩
  have hG0 : 0 < G := by rw [hG]; positivity
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = min (δ / (4 * 3 ^ r)) (Δ / 32 / G) := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγ]; exact lt_min (by positivity) (by positivity)
  have hγ1 : 3 ^ r * γ ≤ δ / 4 := by
    have := mul_le_mul_of_nonneg_left (hγ ▸ min_le_left _ _ : γ ≤ δ / (4 * 3 ^ r)) h3r.le
    refine this.trans (le_of_eq ?_); field_simp
  have hγ2 : 2 ^ k * γ * (k * Real.log 2) ≤ Δ / 32 := by
    have h2 := mul_le_mul_of_nonneg_right (hγ ▸ min_le_right _ _ : γ ≤ Δ / 32 / G) hG0.le
    rw [div_mul_cancel₀ _ hG0.ne'] at h2
    rw [hG] at h2; nlinarith
  obtain ⟨N1, _, hN1⟩ := poly_exp (3 * (3 ^ (r * K)) ^ 2) (r * K * 2) (show 0 < Δ / 4 by positivity)
  obtain ⟨N2, _, hN2⟩ := poly_exp (4 * 2 ^ ((r + 1) * (r + 1))) ((r + 1) * 2) (show 0 < Δ / 4 by positivity)
  obtain ⟨N3, hN3⟩ := exists_nat_ge (2 * (r * K) / δ)
  refine ⟨k, γ, N1 + N2 + N3 + 1, hγ0, by omega, fun n hn d X h0 h1 hX hXr hXc => ?_⟩
  rw [← hΔ]
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = d / n := ⟨_, rfl⟩
  rw [← hp] at h0 h1 hXr hXc ⊢
  have p0 : 0 < p := by linarith
  have p1 : p < 1 := by linarith
  have hm : 3 ^ r * (n * ((1 - η) ^ K + γ)) + r * K ≤ δ * n := by
    have h2 : (2 * (r * K) / δ : ℝ) ≤ n := hN3.trans (by exact_mod_cast (by omega : N3 ≤ n))
    rw [div_le_iff₀ hδ0] at h2
    have h3 := mul_le_mul_of_nonneg_right (add_le_add hK1 hγ1) hnpos.le
    nlinarith
  constructor
  · have hout := outside_count (r := r) (K := K) (k := k) (d := d) (γ := γ) (l := l) (m := δ * n) hr hn1 hη h0 h1 hγ0.le (by omega) hk.ge hl0.le hXr hXc hX hm
      (outside r d X) (fun Y hY => by
        obtain ⟨h2, h3⟩ := mem_filter.1 hY
        obtain ⟨h4, h5⟩ := mem_filter.1 h2
        have h4 := mem_tables.1 h4
        exact ⟨h4, h5, fun A hA h => (h3 A hA).1 (mem_rowFiber.2 ⟨h4, h⟩), fun A hA h => (h3 A hA).2 (mem_fib_col.2 ⟨h4, h⟩)⟩)
    rw [← hΔ] at hout
    refine hout.trans ?_
    have e1 : 3 * ((3 * n : ℝ) ^ (r * K)) ^ 2 = 3 * (3 ^ (r * K)) ^ 2 * (n : ℝ) ^ (r * K * 2) := by
      rw [mul_pow, mul_pow, ← pow_mul (n : ℝ)]; ring
    rw [e1, ← Real.exp_nat_mul]
    have h2 := hN1 n (by omega)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have a1 := mul_le_mul_of_nonneg_right hδE.le hnpos.le
    rw [hE] at a1
    have a2 := mul_le_mul_of_nonneg_right hel hnpos.le
    have a3 := mul_le_mul_of_nonneg_right hγ2 hnpos.le
    have a4 : 0 < Δ * n := by positivity
    push_cast
    nlinarith
  · have hpairs := pair_bound (r := r) p0 p1 hγ0.le hkr hXr hXc hX
    have hov := overcount (idx r n) (fib d X) (by positivity) hpairs
    have h2 := idx_card r n
    have h3 : (#(idx r n) : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ ((r + 1) * 2) := by
      calc (#(idx r n) : ℝ) ^ 2 ≤ (2 * (n : ℝ) ^ (r + 1)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
        _ = _ := by rw [mul_pow, ← pow_mul]; norm_num
    have h4 := low_step hη h0 h1 hr
    rw [← hΔ] at h4
    have h5 := hN2 n (by omega)
    have h6 : (#(idx r n) : ℝ) ^ 2 * (2 ^ ((r + 1) * (r + 1)) * Real.exp (n * (mean r p + 2 ^ k * γ * (k * Real.log 2)))) ≤
        Real.exp ((mean (r + 1) p - Δ / 2) * n) := by
      calc _ ≤ 4 * (n : ℝ) ^ ((r + 1) * 2) * (2 ^ ((r + 1) * (r + 1)) * Real.exp (n * (mean r p + 2 ^ k * γ * (k * Real.log 2)))) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = 4 * 2 ^ ((r + 1) * (r + 1)) * (n : ℝ) ^ ((r + 1) * 2) * Real.exp (n * (mean r p + 2 ^ k * γ * (k * Real.log 2))) := by ring
        _ ≤ Real.exp (Δ / 4 * n) * Real.exp (n * (mean r p + 2 ^ k * γ * (k * Real.log 2))) := mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
        _ ≤ _ := by
          rw [← Real.exp_add, Real.exp_le_exp]
          have a1 := mul_le_mul_of_nonneg_right h4 hnpos.le
          have a3 := mul_le_mul_of_nonneg_right hγ2 hnpos.le
          have a4 : 0 < Δ * n := by positivity
          nlinarith
    linarith

theorem shape (r : ℕ) (hr : 1 ≤ r) (η : ℝ) (hη : 0 < η) : ∃ (k : ℕ) (γ c C : ℝ) (N : ℕ), 0 < γ ∧ 0 < c ∧
    ∀ n : ℕ, N ≤ n → ∀ (d : ℕ) (X : Table n), η ≤ (d : ℝ) / n → (d : ℝ) / n ≤ 1 - η → Regular X d →
      Pat k γ (d / n) X → Pat k γ (d / n) (transpose X) →
      |(#(ball r d X) : ℝ) - ∑ I ∈ powersetCard (r + 1) (univ : Finset (Fin n)), ((#(rowFiber d I X) : ℝ) + #(colFiber d I X))| ≤
          Real.exp ((mean (r + 1) (d / n) - c) * n) ∧
      (#(outside r d X) : ℝ) ≤ Real.exp ((mean (r + 1) (d / n) - c) * n) ∧
      ∀ M, IsGreatest {s | ∃ I : Finset (Fin n), #I = r + 1 ∧ (s = score I X ∨ s = score I (transpose X))} M →
        |Real.log #(ball r d X) - M| ≤ C * Real.log n := by
  by_cases hη2 : η ≤ 1 / 2
  swap
  · refine ⟨0, 1, 1, 0, 0, one_pos, one_pos, fun n _ d X h0 h1 => ?_⟩
    exfalso; push Not at hη2; linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k, γ, N, hγ, hN1, hmain⟩ := constants r hr hη hη2
  obtain ⟨c0, hc0, hfill⟩ := filling_size (r + 1) (by omega)
  obtain ⟨Ca, hCa, havg⟩ := average (r + 1)
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = η ^ (r + 1) * Real.log 2 := ⟨_, rfl⟩
  have hΔ0 : 0 < Δ := by rw [hΔ]; positivity
  rw [← hΔ] at hmain
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = Real.log (2 + Real.exp Ca) / Real.log 2 + (r + 1) := ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ C2 : ℝ, C2 = |Real.log c0| / Real.log 2 + r / 2 := ⟨_, rfl⟩
  refine ⟨k, γ, Δ / 2, max C1 C2, N + r + 2, hγ, by positivity, fun n hn d X h0 h1 hX hXr hXc => ?_⟩
  obtain ⟨hout, hover⟩ := hmain n (by omega) d X h0 h1 hX hXr hXc
  have hsplit := ball_split (r := r) hX
  have hsum := idx_sum (r := r) (d := d) X
  have hunion : (#((idx r n).biUnion (fib d X)) : ℝ) ≤ ∑ s ∈ idx r n, (#(fib d X s) : ℝ) := by exact_mod_cast card_biUnion_le
  have hsplit' : (#(ball r d X) : ℝ) = #((idx r n).biUnion (fib d X)) + #(outside r d X) := by exact_mod_cast hsplit
  have hon : (0 : ℝ) ≤ #(outside r d X) := Nat.cast_nonneg _
  refine ⟨?_, hout, fun M hM => ?_⟩
  · rw [← hsum, abs_le]; constructor <;> linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hlog : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
  have hlogn : 0 < Real.log n := hl2.trans_le hlog
  -- the average is at most the maximum
  have hMavg : n * mean (r + 1) (d / n) - Ca ≤ M := by
    have h2 := (abs_le.1 (havg n d X (by omega) (by omega) hX)).1
    have hch : (0 : ℝ) < n.choose (r + 1) := by exact_mod_cast Nat.choose_pos (by omega)
    have h3 : ∑ I ∈ powersetCard (r + 1) (univ : Finset (Fin n)), score I X ≤ n.choose (r + 1) * M := by
      refine (Finset.sum_le_card_nsmul _ _ M fun I hI => hM.2 ⟨I, (mem_powersetCard.1 hI).2, Or.inl rfl⟩).trans (le_of_eq ?_)
      rw [nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
    have h4 : (∑ I ∈ powersetCard (r + 1) (univ : Finset (Fin n)), score I X) / (n.choose (r + 1) : ℝ) ≤ M := by
      rw [div_le_iff₀ hch]; linarith
    linarith
  have hfib : ∀ s ∈ idx r n, (#(fib d X s) : ℝ) ≤ Real.exp M := by
    rintro ⟨a, I⟩ hs
    have hI := (mem_powersetCard.1 (mem_product.1 hs).2).2
    have h2 := hfill n d X hX I hI
    cases a
    · exact h2.1.2.trans (Real.exp_le_exp.2 (hM.2 ⟨I, hI, Or.inl rfl⟩))
    · exact h2.2.2.trans (Real.exp_le_exp.2 (hM.2 ⟨I, hI, Or.inr rfl⟩))
  have hup : (#(ball r d X) : ℝ) ≤ (2 + Real.exp Ca) * (n : ℝ) ^ (r + 1) * Real.exp M := by
    have h2 : ∑ s ∈ idx r n, (#(fib d X s) : ℝ) ≤ 2 * (n : ℝ) ^ (r + 1) * Real.exp M := by
      refine (Finset.sum_le_card_nsmul _ _ _ hfib).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (idx_card r n) (Real.exp_pos _).le
    have h3 : (#(outside r d X) : ℝ) ≤ Real.exp Ca * Real.exp M := by
      refine hout.trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      have : 0 < Δ * n := by positivity
      linarith
    have h4 : (1 : ℝ) ≤ (n : ℝ) ^ (r + 1) := one_le_pow₀ (by linarith)
    have h5 : Real.exp Ca * Real.exp M ≤ Real.exp Ca * (n : ℝ) ^ (r + 1) * Real.exp M :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Real.exp_pos _).le h4) (Real.exp_pos _).le
    linarith
  have hlow : c0 * (n : ℝ) ^ (-((((r + 1 : ℕ) : ℝ) - 1) / 2)) * Real.exp M ≤ #(ball r d X) := by
    obtain ⟨I, hI, hMI⟩ := hM.1
    have h2 := hfill n d X hX I hI
    have h3 : ∀ s ∈ idx r n, (#(fib d X s) : ℝ) ≤ #(ball r d X) := fun s hs => by
      exact_mod_cast Finset.card_le_card ((subset_biUnion_of_mem (fib d X) hs).trans (fiber_sub hX))
    have hIm : I ∈ powersetCard (r + 1) (univ : Finset (Fin n)) := mem_powersetCard.2 ⟨subset_univ _, hI⟩
    rcases hMI with h | h
    · rw [h]; exact h2.1.1.trans (h3 (false, I) (mem_product.2 ⟨mem_univ _, hIm⟩))
    · rw [h]; exact h2.2.1.trans (h3 (true, I) (mem_product.2 ⟨mem_univ _, hIm⟩))
  have hpw : 0 < (n : ℝ) ^ (-((((r + 1 : ℕ) : ℝ) - 1) / 2)) := Real.rpow_pos_of_pos hnpos _
  have hbpos : (0 : ℝ) < #(ball r d X) := lt_of_lt_of_le (by positivity) hlow
  have l1 := Real.log_le_log hbpos hup
  have l2 := Real.log_le_log (by positivity) hlow
  have hep := Real.exp_pos Ca
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow] at l1
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) hpw.ne', Real.log_exp, Real.log_rpow hnpos] at l2
  push_cast at l1 l2
  have scale : ∀ x : ℝ, 0 ≤ x → x ≤ x / Real.log 2 * Real.log n := by
    intro x hx
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]; exact mul_le_mul_of_nonneg_left hlog hx
  have s1 := scale (Real.log (2 + Real.exp Ca)) (Real.log_nonneg (by linarith))
  have s2 := scale |Real.log c0| (abs_nonneg _)
  have m1 := mul_le_mul_of_nonneg_right (le_max_left C1 C2) hlogn.le
  have m2 := mul_le_mul_of_nonneg_right (le_max_right C1 C2) hlogn.le
  rw [abs_le]
  constructor
  · have := neg_abs_le (Real.log c0)
    rw [hC2] at m2
    rw [hC2]; linarith
  · rw [hC1] at m1
    rw [hC1]; linarith

end BallsShape
