module

public import Review.MarginGainProof.Classify

@[expose] public section

/-! # Lemma 14.2 for the rows

Part 1, and for squares everything except tables all of whose relations have both parities often. -/

noncomputable section
namespace MarginGain
open Finset MarginCost MarginLowRank MarginGood Filter
open scoped Classical Topology

/-- The bound for the supports of short relations. -/
def scaleW (k m : ℕ) : ℕ := ⌊(m : ℝ) ^ (1 / 4 : ℝ)⌋₊ + k

lemma scaleW_ok {C α : ℝ} (hC : 0 < C) (hα : 0 < α) (k : ℕ) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    C * Real.log m ≤ scaleW k m ∧ (scaleW k m : ℝ) ≤ α * m / Real.log m ∧ ((k * scaleW k m + 1 : ℕ) : ℝ) ^ 2 ≤ α * m := by
  have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h2 := h1.bound (show 0 < 1 / (C + 1) by positivity)
  have h3 : Tendsto (fun m : ℕ => (m : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (k + 1) ^ 2 := ⟨_, rfl⟩
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have D1 : 1 ≤ D := by rw [hD]; nlinarith
  obtain ⟨m₀, h⟩ := eventually_atTop.1 ((h2.and (h3.eventually_ge_atTop (1 + 4 * D ^ 2 / α))).and (eventually_ge_atTop 3))
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨⟨g1, g2⟩, g3⟩ := h m hm
  have m3 : (3 : ℝ) ≤ m := by exact_mod_cast g3
  have m0 : (0 : ℝ) < m := by linarith
  obtain ⟨y, hy⟩ : ∃ y, y = (m : ℝ) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have ym : y ^ 4 = m := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul m0.le]; norm_num
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have lg1 : 1 ≤ Real.log m := by
    rw [Real.le_log_iff_exp_le m0]; linarith [Real.exp_one_lt_d9]
  simp only [Function.comp, Real.norm_eq_abs] at g1
  rw [← hy, abs_of_nonneg (by linarith), abs_of_nonneg y0] at g1
  rw [← hy] at g2
  have g1' : (C + 1) * Real.log m ≤ y := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at g1; linarith
  have lC : 0 ≤ C * Real.log m := by positivity
  have ly : Real.log m ≤ y := by linarith
  have q0 : 0 < 4 * D ^ 2 / α := by positivity
  have y1 : 1 ≤ y := by linarith
  have yD : 4 * D ^ 2 ≤ α * y := by
    have : 4 * D ^ 2 / α ≤ y := by linarith
    rw [div_le_iff₀ hα] at this; linarith
  have W1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le y0
  have W2 : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
  have hW : (scaleW k m : ℝ) = ⌊y⌋₊ + k := by unfold scaleW; rw [← hy]; push_cast; rfl
  have W3 : (scaleW k m : ℝ) ≤ (k + 1) * y := by
    rw [hW]; have : (k : ℝ) * 1 ≤ k * y := by gcongr
    linarith
  have Dk : (k : ℝ) + 1 ≤ D := by rw [hD]; nlinarith
  have y4 : 4 * D ^ 2 * y ^ 2 ≤ α * y ^ 4 := by
    calc _ ≤ α * y * y ^ 2 := by gcongr
      _ = α * y ^ 3 := by ring
      _ ≤ α * y ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ y1 (by norm_num)) hα.le
  refine ⟨?_, ?_, ?_⟩
  · rw [hW]; linarith
  · rw [le_div_iff₀ (by linarith)]
    refine le_trans ?_ (y4.trans (by rw [ym]))
    calc _ ≤ (k + 1) * y * y := by gcongr
      _ ≤ D * y * y := by gcongr
      _ = D * 1 * y ^ 2 := by ring
      _ ≤ D * D * y ^ 2 := by gcongr
      _ ≤ _ := by have : 0 ≤ D * D * y ^ 2 := by positivity
                  linarith
  · push_cast
    refine le_trans ?_ (y4.trans (by rw [ym]))
    have : (k : ℝ) * scaleW k m + 1 ≤ 2 * D * y := by
      have x1 : (k : ℝ) * scaleW k m ≤ k * ((k + 1) * y) := by gcongr
      have x2 : (k : ℝ) * ((k + 1) * y) ≤ D * y := by
        rw [← mul_assoc]; gcongr; rw [hD]; nlinarith
      have x3 : (1 : ℝ) ≤ D * y := by nlinarith
      linarith
    calc _ ≤ (2 * D * y) ^ 2 := by gcongr
      _ = _ := by ring

theorem rows_gain {η lam : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hl : 0 < lam) {k : ℕ} (k1 : 1 ≤ k) :
    ∃ c₀ > (0 : ℝ), ∃ m₀ : ℕ, ∀ m n : ℕ, m₀ ≤ m → m ≤ n → lam * n ≤ m →
      ∀ p, η ≤ p → p ≤ 1 - η → ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
        (#{X : Table m n | Reg a c X ∧ k ≤ m - (tab ℝ X).rank ∧ ¬ Forest p k X ∧ ¬ (m = n ∧ LongRel k (scaleW k m) X)} : ℝ) ≤
          (#{X : Table m n | Reg a c X} : ℝ) * Real.exp (-(k * n * Real.binEntropy p) - c₀ * n) := by
  obtain ⟨c₁, c10, C, C0, α₁, α10, m₁, H1⟩ := trichotomy hη hη1 hl k1
  obtain ⟨c₂, c20, α₂, α20, m₂, H2⟩ := shortage hη hη1 hl k1
  obtain ⟨c₃, c30, α₃, α30, m₃, H3⟩ := classify hη k1
  obtain ⟨m₄, SW⟩ := scaleW_ok C0 (show 0 < min α₁ (min α₂ α₃) by positivity) k
  obtain ⟨c, hc'⟩ : ∃ x, x = min c₁ (min c₂ c₃) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc']; positivity
  refine ⟨c / 2, by positivity, max (max m₁ m₂) (max m₃ (max m₄ (max 3 ⌈4 / c⌉₊))), ?_⟩
  intro m n hm mn lm p p1 p2 a b ha hb
  have m1 : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
  have nr : (m : ℝ) ≤ n := by exact_mod_cast mn
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have lg0 : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  obtain ⟨s1, s2, s3⟩ := SW m (by omega)
  obtain ⟨W, hW⟩ : ∃ x, x = scaleW k m := ⟨_, rfl⟩
  have s4 : ⌊(m : ℝ) ^ (1 / 4 : ℝ)⌋₊ ≤ W := by rw [hW]; unfold scaleW; omega
  rw [← hW] at s1 s2 s3 ⊢
  have i1 : min α₁ (min α₂ α₃) ≤ α₁ := min_le_left _ _
  have i2 : min α₁ (min α₂ α₃) ≤ α₂ := (min_le_right _ _).trans (min_le_left _ _)
  have i3 : min α₁ (min α₂ α₃) ≤ α₃ := (min_le_right _ _).trans (min_le_right _ _)
  have b1 := H1 m n W (by omega) mn lm p p1 p2 a b ha hb s1 (s2.trans (by gcongr))
  have b2 := H2 m n W (by omega) mn lm p p1 p2 a b ha hb s4 (s2.trans (by gcongr))
  have b3 := H3 m n W (by omega) mn p p1 p2 a b ha hb (s3.trans (by gcongr)) (s2.trans (by gcongr))
  obtain ⟨Tt, hT⟩ : ∃ x, x = (#{X : Table m n | Reg a b X} : ℝ) := ⟨_, rfl⟩
  have Tt0 : 0 ≤ Tt := by rw [hT]; positivity
  rw [← hT] at b1 b2 b3 ⊢
  have sub : ({X : Table m n | Reg a b X ∧ k ≤ m - (tab ℝ X).rank ∧ ¬ Forest p k X ∧ ¬ (m = n ∧ LongRel k W X)} : Finset _) ⊆
      (univ.filter fun X : Table m n => Reg a b X ∧ k ≤ m - (tab ℝ X).rank ∧ ¬ ShortRel k W X ∧ ¬ (m = n ∧ LongRel k W X)) ∪
      ((univ.filter fun X : Table m n => Reg a b X ∧ k ≤ m - (tab ℝ X).rank ∧ ShortRel k W X ∧ ¬ LocalRel k W X) ∪
      (univ.filter fun X : Table m n => Reg a b X ∧ LocalRel k W X ∧ ¬ Forest p k X)) := by
    intro X hX
    obtain ⟨-, r, d, f, l⟩ := mem_filter.1 hX
    by_cases sr : ShortRel k W X
    · by_cases lr : LocalRel k W X
      · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, r, lr, f⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, r, d, sr, lr⟩))
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, r, d, sr, l⟩)
  have cu := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have cu' := (Nat.cast_le (α := ℝ)).2 cu
  push_cast at cu'
  obtain ⟨K, hK⟩ : ∃ x, x = -(k * n * Real.binEntropy p) := ⟨_, rfl⟩
  rw [← hK] at b1 b2 b3 ⊢
  have w : ∀ c', c ≤ c' → Tt * Real.exp (K - c' * n) ≤ Tt * Real.exp (K - c * n) := by
    intro c' h; gcongr
  have w1 := w c₁ (by rw [hc']; exact min_le_left _ _)
  have w2 := w c₂ (by rw [hc']; exact (min_le_right _ _).trans (min_le_left _ _))
  have w3 := w c₃ (by rw [hc']; exact (min_le_right _ _).trans (min_le_right _ _))
  have three : (3 : ℝ) ≤ Real.exp (c / 2 * n) := by
    have : (⌈4 / c⌉₊ : ℝ) ≤ m := by exact_mod_cast (by omega : ⌈4 / c⌉₊ ≤ m)
    have := (Nat.le_ceil (4 / c)).trans this
    rw [div_le_iff₀ c0] at this
    have : (m : ℝ) * c ≤ n * c := by gcongr
    linarith [Real.add_one_le_exp (c / 2 * n)]
  calc _ ≤ 3 * (Tt * Real.exp (K - c * n)) := by linarith
    _ ≤ Real.exp (c / 2 * n) * (Tt * Real.exp (K - c * n)) := by gcongr
    _ = _ := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

end MarginGain
