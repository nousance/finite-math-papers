module

public import Review.BallsBothProof.Tilts
public import Review.BallsGumbelProof.Fields
public import Review.BallsBothProof.UpperBoth

@[expose] public section

/-! The hypothesis on one score in one environment, the mean number of active indices, and the conditions for the weight in a good environment. -/

noncomputable section
namespace BallsRows
open Finset Filter Topology MeasureTheory
open scoped Classical

/-- The tail of one score in an environment that passes the frequency test, the case of one variable
of Lemma 7.2 at thresholds of order sqrt(log n), with relative error o(1). -/
def LocalTail : Prop := ∀ {η : ℝ}, 0 < η → ∀ {h : ℕ} {f : ℕ → ℝ}, BallsNormal.Nonaffine h f → ∀ (C : ℝ) {ε : ℝ}, 0 < ε →
  ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → d ≤ (1 - η) * n → ∀ (G : Type) [Fintype G] (ρ : Fin n → Option G),
    BallsGroup.Grouped (BallsGroup.width n) ρ → ∀ X₀ ∈ tables n d, BallsGroup.Frequent h (d / n) ρ X₀ → ∀ I ∈ BallsGroup.places ρ h, ∀ t : ℝ, 1 / 2 * √(Real.log n) ≤ t → t ≤ C * √(Real.log n) →
      |prEnv ρ d X₀ (fun X => BallsGroup.M h (d / n) f ρ X₀ I + √n * t < BallsGroup.W h (d / n) f X I) - BallsGumbel.Q t| ≤ ε * BallsGumbel.Q t

theorem mean_count {η : ℝ} (hη : 0 < η) {h : ℕ} {f : ℕ → ℝ} (hf : BallsNormal.Nonaffine h f) (x₁ : ℝ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, η * n ≤ d → d ≤ (1 - η) * n → (tables n d).Nonempty → ∀ x, |x| ≤ x₁ →
      ∑ I : Idx n h, BallsNormal.prob n d (fun X => √n * level h n x - ramp n < BallsGroup.W h (d / n) f X I) ≤ (1 + 6 * ε) * rate h n x := by
  have hh : 1 ≤ h := by have := BallsNormal.nonaffine_two hf; omega
  obtain ⟨C, C0, H⟩ := BallsNormal.normal (B := 1) hη zero_le_one h 1 1 hf
  obtain ⟨K, H⟩ := H h
  obtain ⟨n₀, H⟩ := H ε hε
  obtain ⟨δ, d0, N⟩ := rate_near hh (x₁ + 1) hε
  filter_upwards [N, eventually_ge_atTop n₀, raise hh C C0 (δ := min δ 1) (by positivity), small_tail hh x₁ hε |K|, eventually_ge_atTop 1] with n N hn hr ht n1 d d1 d2 ne x hx
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have s0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 n0
  obtain ⟨s, sn, s1, hs⟩ := hr
  have hs := hs (x - s)
  rw [sub_add_cancel] at hs
  have x' : |x - s| ≤ x₁ + 1 := by
    obtain ⟨a, b⟩ := abs_le.1 hx
    rw [abs_le]; constructor <;> linarith [min_le_right δ 1]
  have near := N (x - s) x x' (by linarith [min_le_left δ 1]) (hx.trans (by linarith))
  have p0 : 0 < (d : ℝ) / n := div_pos (by nlinarith) n0
  have p1 : (d : ℝ) / n < 1 := by rw [div_lt_one n0]; nlinarith
  have one : ∀ I : Idx n h, BallsNormal.prob n d (fun X => √n * level h n x - ramp n < BallsGroup.W h (d / n) f X I) ≤ (1 + ε) * BallsGumbel.Q (level h n (x - s)) + K / (n : ℝ) ^ h := by
    intro I
    have h1 := (H n d hn d1 d2 ne (fun _ => (true, I.1)) (fun _ => I.2) (fun _ _ => 1) (fun _ _ => by simp) (fun _ => level h n x - ramp n / √n)).1
    have h2 := BallsGumbel.disjoint_tail (k := 1) p0 p1 hf (fun _ => ((true, I.1) : Bool × Finset (Fin n))) (fun _ => I.2) (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => level h n (x - s))
    have e : level h n x - ramp n / √n - C / √n = level h n (x - s) := by
      have : level h n x = level h n (x - s) + C / √n + ramp n / √n := by
        field_simp; linarith
      linarith
    simp only [Fin.forall_fin_one, univ_unique, Fin.default_eq_zero, sum_singleton, one_mul, prod_singleton] at h1 h2
    rw [e, h2] at h1
    refine le_trans (prob_mono fun X _ hX => ?_) h1
    rw [lt_div_iff₀ s0, sub_mul, div_mul_cancel₀ _ s0.ne', mul_comm]; exact hX
  have Λ0 := rate_nonneg h n x
  have cI : Fintype.card (Idx n h) = n.choose h := by rw [Fintype.card_finset_len, Fintype.card_fin]
  have c1 : (n.choose h : ℝ) * (K / (n : ℝ) ^ h) ≤ ε * rate h n x := by
    refine le_trans ?_ (ht x hx).1
    have : (n.choose h : ℝ) ≤ (n : ℝ) ^ h := by exact_mod_cast Nat.choose_le_pow n h
    calc _ ≤ (n.choose h : ℝ) * (|K| / (n : ℝ) ^ h) := by gcongr; exact le_abs_self K
      _ ≤ (n : ℝ) ^ h * (|K| / (n : ℝ) ^ h) := by gcongr
      _ = |K| := by field_simp
  calc _ ≤ ∑ _I : Idx n h, ((1 + ε) * BallsGumbel.Q (level h n (x - s)) + K / (n : ℝ) ^ h) := sum_le_sum fun I _ => one I
    _ = (1 + ε) * rate h n (x - s) + n.choose h * (K / (n : ℝ) ^ h) := by rw [sum_const, card_univ, cI, nsmul_eq_mul]; unfold rate; ring
    _ ≤ _ := by
      have r1 : rate h n (x - s) ≤ (1 + 2 * ε) * rate h n x := by
        have a := mul_le_mul_of_nonneg_left near (show 0 ≤ 1 + 2 * ε by linarith)
        have b : rate h n (x - s) ≤ (1 + 2 * ε) * ((1 - ε) * rate h n (x - s)) := by
          have r0 := rate_nonneg h n (x - s)
          have : 1 ≤ (1 + 2 * ε) * (1 - ε) := by nlinarith
          nlinarith
        exact b.trans a
      have r2 := mul_le_mul_of_nonneg_left r1 (show 0 ≤ 1 + ε by linarith)
      have r3 : (1 + ε) * (1 + 2 * ε) ≤ 1 + 5 * ε := by nlinarith
      have r4 := mul_le_mul_of_nonneg_right r3 Λ0
      nlinarith

end BallsRows
