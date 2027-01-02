module

public import Review.BallsNormalProof.Field

@[expose] public section

/-! # One strip against independent normal variables, uniformly in the lines -/

noncomputable section
namespace BallsNormal
open Finset MeasureTheory
open scoped Classical ENNReal

lemma step_mono {s m : ℕ} (h : s ≤ m) {η : ℝ} (η0 : 0 < η) (η1 : η ≤ 1) : step s η ≤ step m η := by
  have h1 : 1 ≤ 1 / η := by rw [one_le_div η0]; exact η1
  have h2 : (s : ℝ) ≤ m := by exact_mod_cast h
  have h3 : (2 : ℝ) ^ s ≤ 2 ^ m := pow_le_pow_right₀ one_le_two h
  have h4 : (1 / η) ^ s ≤ (1 / η) ^ m := pow_le_pow_right₀ h1 h
  unfold step
  gcongr

theorem side {η Bα : ℝ} (η0 : 0 < η) (η1 : η ≤ 1) (Bα0 : 0 ≤ Bα) (m D : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ ε : ℝ, 0 < ε →
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → 1 ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → (d : ℝ) = n * p → m ≤ d →
      ∀ (S K : Type) [Fintype S] [Fintype K], Fintype.card S ≤ m → Fintype.card K ≤ n → n ≤ Fintype.card K + m →
        d ≤ Fintype.card K →
        ∀ w : S → ℕ, (∀ i, d ≤ w i + m ∧ w i ≤ d) → (linesF K w).Nonempty →
          ∀ (T : ℕ) (α : Fin T → Free S → ℝ), (∀ a A, |α a A| ≤ Bα) → ∀ t : Fin T → ℝ,
            avg (linesF K w) (vec p) (half α t) ≤ (1 + ε) * (gauss (Free S)).real
              (half α fun a => t a - 2 ^ m * (Bα * (4 * step m η)) / Real.sqrt n) + M / (n : ℝ) ^ D ∧
            (gauss (Free S)).real (half α t) ≤ (1 + ε) * avg (linesF K w) (vec p)
              (half α fun a => t a - 2 ^ m * (Bα * (4 * step m η)) / Real.sqrt n) + M / (n : ℝ) ^ D := by
  have hl := fun s : ℕ => law s (η := η) (m := m) η0 (Nat.cast_nonneg m) D
  choose M M0 hM using hl
  refine ⟨(∑ s ∈ range (m + 1), M s) * 2 ^ D, mul_nonneg (sum_nonneg fun s _ => M0 s) (by positivity), fun ε hε => ?_⟩
  choose k₀ k1 hk using fun s => hM s ε hε
  refine ⟨2 * (∑ s ∈ range (m + 1), k₀ s) + 2 * m, fun n d hn n1 p p0 p1 hd hmd S K _ _ hS hK hK' hdK w hw hne T α hα t => ?_⟩
  set s := Fintype.card S with hs
  have sm : s ∈ range (m + 1) := mem_range.2 (by omega)
  have ks : k₀ s ≤ ∑ s ∈ range (m + 1), k₀ s := single_le_sum (fun _ _ => Nat.zero_le _) sm
  have Ms : M s ≤ ∑ s ∈ range (m + 1), M s := single_le_sum (fun s _ => M0 s) sm
  set k := Fintype.card K with hkd
  have half2 : n ≤ 2 * k := by omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have h2 : (n : ℝ) ≤ 2 * k := by exact_mod_cast half2
  have k0 : (0 : ℝ) < k := by linarith
  have hw' : ∀ i, |(w i : ℝ) - k * p| ≤ m := by
    intro i
    obtain ⟨a1, a2⟩ := hw i
    have b1 : (d : ℝ) ≤ w i + m := by exact_mod_cast a1
    have b2 : (w i : ℝ) ≤ d := by exact_mod_cast a2
    have b3 : (n : ℝ) ≤ k + m := by exact_mod_cast hK'
    have b4 : (k : ℝ) ≤ n := by exact_mod_cast hK
    have pp : 0 < p := by linarith
    have pp1 : p ≤ 1 := by linarith
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have c1 : (k : ℝ) * p ≤ d := by rw [hd]; gcongr
    have c2 : (d : ℝ) ≤ k * p + m := by
      rw [hd]
      calc (n : ℝ) * p ≤ (k + m) * p := by gcongr
        _ = k * p + m * p := by ring
        _ ≤ _ := by gcongr; exact mul_le_of_le_one_right m0 pp1
    rw [abs_le]; constructor <;> linarith
  have L := hk s S hs.symm K (by omega) p p0 p1 w hw' (fun i => (hw i).2.trans hdK) hne
  rw [← hkd] at L
  have err : M s / (k : ℝ) ^ D ≤ (∑ s ∈ range (m + 1), M s) * 2 ^ D / (n : ℝ) ^ D := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc M s * (n : ℝ) ^ D ≤ (∑ s ∈ range (m + 1), M s) * (2 * k) ^ D := by
          gcongr; exact sum_nonneg fun s _ => M0 s
      _ = _ := by rw [mul_pow]; ring
  have cF : (Fintype.card (Free S) : ℝ) ≤ 2 ^ m := by
    have h1 := Fintype.card_subtype_le (fun A : Finset S => 2 ≤ #A)
    rw [Fintype.card_finset] at h1
    exact_mod_cast h1.trans (Nat.pow_le_pow_right (by norm_num) hS)
  have st0 : 0 ≤ step s η := by unfold step; positivity
  have shift : ∀ t : Fin T → ℝ, Metric.thickening (2 * step s η / Real.sqrt k) (half α t) ⊆
      half α fun a => t a - 2 ^ m * (Bα * (4 * step m η)) / Real.sqrt n := by
    intro t x hx a
    refine lt_of_le_of_lt ?_ (half_thick α hα t hx a)
    have rn : 0 < Real.sqrt n := Real.sqrt_pos.2 n0
    have rk : 0 < Real.sqrt k := Real.sqrt_pos.2 k0
    have r2 : Real.sqrt n ≤ 2 * Real.sqrt k := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm,
        ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have r3 : 2 * step s η / Real.sqrt k ≤ 4 * step m η / Real.sqrt n := by
      rw [div_le_div_iff₀ rk rn]
      calc 2 * step s η * Real.sqrt n ≤ 2 * step m η * (2 * Real.sqrt k) :=
            mul_le_mul (by linarith [step_mono hS η0 η1]) r2 rn.le (by linarith [step_mono hS η0 η1])
        _ = _ := by ring
    have r4 : (Fintype.card (Free S) : ℝ) * (Bα * (2 * step s η / Real.sqrt k)) ≤
        2 ^ m * (Bα * (4 * step m η / Real.sqrt n)) := by gcongr
    have r5 : 2 ^ m * (Bα * (4 * step m η)) / Real.sqrt n = 2 ^ m * (Bα * (4 * step m η / Real.sqrt n)) := by ring
    rw [r5]; linarith
  have e0 : (0 : ℝ) ≤ 1 + ε := by linarith
  obtain ⟨u, v⟩ := L (half α t) (half_meas α t)
  constructor
  · refine u.trans (add_le_add (mul_le_mul_of_nonneg_left (measureReal_mono (shift t) (measure_ne_top _ _)) e0) err)
  · refine v.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ e0) err)
    unfold frac avg
    gcongr
    exact fun x hx => shift t hx

end BallsNormal
