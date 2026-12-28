module

public import Review.SymmBlockRankProof.Final

@[expose] public section

/-! # Conditional failure probability of the large block -/

noncomputable section
namespace FiniteMath.SymmText
open Finset Matrix FiniteMath.SymmCount FiniteMath.SymmBlockRank
open scoped Classical

/-- The members without a principal block of order `n - ⌊t/2⌋` and rank at most `r`. -/
def lacking (n t : ℕ) (hollow exactRank : Bool) (r : ℝ) : Finset (Board n) :=
  (family n t hollow exactRank).filter fun X => ¬ HasBlock X (n - t/2) r

theorem lacking_mono {n t : ℕ} {hollow ex : Bool} {r r' : ℝ} (h : r ≤ r') :
    lacking n t hollow ex r' ⊆ lacking n t hollow ex r := by
  intro X hX
  obtain ⟨h1, h2⟩ := mem_filter.1 hX
  exact mem_filter.2 ⟨h1, fun ⟨S, s1, s2⟩ => h2 ⟨S, s1, s2.trans h⟩⟩

theorem family_ne {n t : ℕ} (ht : 2 ≤ t) (hn : t ≤ n) (hollow ex : Bool) : (0:ℝ) < (family n t hollow ex).card :=
  lt_of_lt_of_le (by positivity) (lower_count n t hollow ex ht hn)

theorem conditional (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) {κ₀ κ₁ : ℝ}
    (h₀ : 0 < κ₀) (h₁ : κ₁ < 4/5) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ (n t : ℕ) (hollow ex : Bool) (u : ℝ), n₀ ≤ n →
      κ₀*n ≤ t → (t:ℝ) ≤ κ₁*n → omega t ≤ u → u ≤ c →
      1 ≤ n ∧ 2 ≤ t ∧ t ≤ n ∧ ((lacking n t hollow ex (C*Real.sqrt u*n)).card : ℝ) ≤
        (2:ℝ)^(-(u*(n:ℝ)^2) + 2*n) * (family n t hollow ex).card := by
  obtain ⟨c, C, c0, C0, n₀, h⟩ := block_rank_theorem p Cf hFR h₀ h₁
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (2/κ₀)
  refine ⟨c, C, c0, C0, max n₀ (max n₁ 1), fun n t hollow ex u hn h1 h2 h3 h4 => ?_⟩
  have g1 := (le_max_left _ _).trans hn
  have g2 := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have g3 := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have t2 : 2 ≤ t := by
    have : 2/κ₀ ≤ n := hn₁.trans (by exact_mod_cast g2)
    rw [div_le_iff₀' h₀] at this
    exact_mod_cast this.trans h1
  have tn : t ≤ n := by
    have : (t:ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  refine ⟨g3, t2, tn, (h n t hollow ex u g1 h1 h2 h3 h4 _ (filter_subset _ _) fun X hX => (mem_filter.1 hX).2).le.trans ?_⟩
  calc (2:ℝ)^(lead n t - u*(n:ℝ)^2) = (2:ℝ)^(-(u*(n:ℝ)^2) + 2*n) * (2:ℝ)^(lead n t - 2*n) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
    _ ≤ _ := by gcongr; exact lower_count n t hollow ex t2 tn

/-- At `u = ω_t` the failure probability tends to zero. -/
theorem likely (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) {κ₀ κ₁ : ℝ}
    (h₀ : 0 < κ₀) (h₁ : κ₁ < 4/5) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (n t : ℕ) (hollow ex : Bool), n₀ ≤ n →
      κ₀*n ≤ t → (t:ℝ) ≤ κ₁*n →
      ((lacking n t hollow ex (C*(n*Real.sqrt (omega t)))).card : ℝ) ≤ ε * (family n t hollow ex).card := by
  obtain ⟨c, C, c0, C0, n₀, h⟩ := conditional p Cf hFR h₀ h₁
  refine ⟨C, C0, fun ε ε0 => ?_⟩
  obtain ⟨s₀, -, hs⟩ := omega_small c c0
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (s₀/κ₀)
  obtain ⟨n₂, -, hn₂⟩ := eventually_scale (1:ℝ) 1 one_pos
  obtain ⟨n₃, hn₃⟩ := exists_nat_ge (Real.logb 2 (1/ε))
  refine ⟨max n₀ (max n₁ (max n₂ (max n₃ 8))), fun n t hollow ex hn h1 h2 => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨g0, g1, g2, g3, g4⟩ := hn
  have ts : s₀ ≤ t := by
    have : s₀/κ₀ ≤ n := hn₁.trans (by exact_mod_cast g1)
    rw [div_le_iff₀' h₀] at this
    exact_mod_cast this.trans h1
  obtain ⟨n1, t2, tn, key⟩ := h n t hollow ex (omega t) g0 h1 h2 le_rfl (hs t ts)
  have e : C*(n*Real.sqrt (omega t)) = C*Real.sqrt (omega t)*n := by ring
  rw [e]
  refine key.trans ?_
  gcongr
  have tn' : (t:ℝ) ≤ n := by exact_mod_cast tn
  have n0 : (0:ℝ) < n := by exact_mod_cast n1
  have T1 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) t)
  have hω := inv_le_omega (Nat.cast_nonneg (α := ℝ) t)
  have ω1 : 1 ≤ omega t * scaleT t := by rwa [div_le_iff₀ (by linarith)] at hω
  have ω0 : 0 ≤ omega t := Real.sqrt_nonneg _
  have Tn : scaleT t ≤ scaleT n := Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
  have Tsq := (hn₂ n g2).2
  rw [Real.rpow_one] at Tsq
  change scaleT n^2 ≤ _ at Tsq
  have T3 : 3 ≤ scaleT n := by
    unfold scaleT
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
    have : (8:ℝ) ≤ n := by exact_mod_cast g4
    norm_num; linarith
  have big : 3*(n:ℝ) ≤ omega t*(n:ℝ)^2 := by
    calc 3*(n:ℝ) ≤ scaleT n * n * 1 := by nlinarith
      _ ≤ scaleT n * n * (omega t * scaleT t) := by gcongr
      _ ≤ scaleT n * n * (omega t * scaleT n) := by gcongr
      _ = omega t * n * scaleT n^2 := by ring
      _ ≤ omega t * n * n := by gcongr
      _ = _ := by ring
  calc (2:ℝ)^(-(omega t*(n:ℝ)^2) + 2*n) ≤ (2:ℝ)^(-(n:ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    _ ≤ (2:ℝ)^(-Real.logb 2 (1/ε)) := by
      refine Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (hn₃.trans (by exact_mod_cast g3)))
    _ = ε := by
      rw [one_div, Real.logb_inv, neg_neg, Real.rpow_logb two_pos (by norm_num) ε0]

/-- At a fixed rank tolerance the failure probability is exponentially small in `n²`. -/
theorem tolerance (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) {κ₀ κ₁ : ℝ}
    (h₀ : 0 < κ₀) (h₁ : κ₁ < 4/5) (ε : ℝ) (ε0 : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (n t : ℕ) (hollow ex : Bool), n₀ ≤ n → κ₀*n ≤ t → (t:ℝ) ≤ κ₁*n →
      2 ≤ t ∧ t ≤ n ∧ ((lacking n t hollow ex (ε*n)).card : ℝ) ≤ (2:ℝ)^(-(c*(n:ℝ)^2)) * (family n t hollow ex).card := by
  obtain ⟨c, C, c0, C0, n₀, h⟩ := conditional p Cf hFR h₀ h₁
  set u := min c ((ε/C)^2) with hu
  have u0 : 0 < u := lt_min c0 (by positivity)
  obtain ⟨s₀, -, hs⟩ := omega_small u u0
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (s₀/κ₀)
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (4/u)
  refine ⟨u/2, by positivity, max n₀ (max n₁ n₂), fun n t hollow ex hn h1 h2 => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨g0, g1, g2⟩ := hn
  have ts : s₀ ≤ t := by
    have : s₀/κ₀ ≤ n := hn₁.trans (by exact_mod_cast g1)
    rw [div_le_iff₀' h₀] at this
    exact_mod_cast this.trans h1
  obtain ⟨n1, t2, tn, key⟩ := h n t hollow ex u g0 h1 h2 (hs t ts) (min_le_left _ _)
  refine ⟨t2, tn, ?_⟩
  have le : C*Real.sqrt u*n ≤ ε*n := by
    gcongr
    have : Real.sqrt u ≤ ε/C := by
      rw [Real.sqrt_le_left (by positivity)]; exact min_le_right _ _
    rwa [le_div_iff₀' C0] at this
  refine (Nat.cast_le.2 (card_le_card (lacking_mono le))).trans (key.trans ?_)
  gcongr
  · exact one_le_two
  · have : 4/u ≤ n := hn₂.trans (by exact_mod_cast g2)
    rw [div_le_iff₀' u0] at this
    nlinarith

end FiniteMath.SymmText
