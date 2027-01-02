module

public import Review.BallsBothProof.Side
public import Review.BallsBothProof.Upper

@[expose] public section

/-! Step 3 of the lower bound for both orientations: averaging the estimates of one environment and using both sides. -/

noncomputable section
namespace BallsRows
open Finset Filter Topology
open scoped Classical

variable {n d : ℕ} {G : Type} [Fintype G] {ρ : Fin n → Option G}

lemma sum_flip (F : Table n → ℝ) : ∑ X ∈ tables n d, F (flip X) = ∑ X ∈ tables n d, F X := by
  have t : ∀ X : Table n, X ∈ tables n d → flip X ∈ tables n d := fun X hX => by
    have := (mem_filter.1 hX).2
    exact mem_filter.2 ⟨mem_univ _, this.2, this.1⟩
  exact sum_bij' (fun X _ => flip X) (fun X _ => flip X) t t (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

/-- Both estimates for one side, averaged over the environments of that side. The functions g and j depend only on the environment. -/
theorem one_side {F g j q : Table n → ℝ} {Vi : Table n → Prop} (good freq : Table n → Prop) {θ e : ℝ} (e0 : 0 ≤ e) (hθ : 0 ≤ θ)
    (F0 : ∀ X, 0 < F X) (F1 : ∀ X, F X ≤ 1) (g0 : ∀ X, 0 ≤ g X) (g1 : ∀ X, g X ≤ 1) (j0 : ∀ X, 0 ≤ j X) (j1 : ∀ X, j X ≤ 1) (q0 : ∀ X, 0 ≤ q X) (q1 : ∀ X, q X ≤ 1)
    (gE : ∀ X₀ ∈ tables n d, ∀ X ∈ env ρ d X₀, g X = g X₀) (jE : ∀ X₀ ∈ tables n d, ∀ X ∈ env ρ d X₀, j X = j X₀)
    (bad : ∀ X₀ ∈ tables n d, freq X₀ → ¬ good X₀ → g X₀ ≤ e)
    (h1 : ∀ X₀ ∈ tables n d, freq X₀ → good X₀ → j X₀ * ∑ X ∈ env ρ d X₀, F X ≤ ∑ X ∈ env ρ d X₀, F X * q X)
    (h2 : ∀ X₀ ∈ tables n d, freq X₀ → good X₀ → ∑ X ∈ env ρ d X₀, F X * (if Vi X then q X else 0) ≤ θ * ∑ X ∈ env ρ d X₀, F X * q X + e * ∑ X ∈ env ρ d X₀, F X) :
    ∑ X ∈ tables n d, F X * (g X * j X) ≤ ∑ X ∈ tables n d, F X * (g X * q X) + (e * #(tables n d) + cnt (tables n d) fun X => ¬ freq X) ∧
      ∑ X ∈ tables n d, F X * (g X * if Vi X then q X else 0) ≤ θ * ∑ X ∈ tables n d, F X * (g X * q X) + (e * #(tables n d) + cnt (tables n d) fun X => ¬ freq X) := by
  have key : ∀ (A B : Table n → ℝ) (c : ℝ), 0 ≤ c → (∀ X, A X ≤ 1) → (∀ X, 0 ≤ A X) → (∀ X, 0 ≤ B X) →
      (∀ X₀ ∈ tables n d, freq X₀ → good X₀ → ∑ X ∈ env ρ d X₀, F X * A X ≤ c * ∑ X ∈ env ρ d X₀, F X * B X + e * ∑ X ∈ env ρ d X₀, F X) →
      ∑ X ∈ tables n d, F X * (g X * A X) ≤ c * ∑ X ∈ tables n d, F X * (g X * B X) + (e * #(tables n d) + cnt (tables n d) fun X => ¬ freq X) := by
    intro A B c c0 A1 A0 B0 hAB
    have Bn : ∀ X, 0 ≤ F X * (g X * B X) := fun X => mul_nonneg (F0 X).le (mul_nonneg (g0 X) (B0 X))
    rw [← average ρ fun X => F X * (g X * A X), ← average ρ fun X => F X * (g X * B X), ← sum_ind, mul_sum, mul_comm e, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun X₀ h₀ => ?_
    have p : (0 : ℝ) < #(env ρ d X₀) := by exact_mod_cast card_pos.2 ⟨X₀, env_self h₀⟩
    have FE : ∑ X ∈ env ρ d X₀, F X ≤ #(env ρ d X₀) := by
      calc _ ≤ ∑ X ∈ env ρ d X₀, (1 : ℝ) := sum_le_sum fun X _ => F1 X
        _ = _ := by simp
    have pull : ∀ H : Table n → ℝ, ∑ X ∈ env ρ d X₀, F X * (g X * H X) = g X₀ * ∑ X ∈ env ρ d X₀, F X * H X := fun H => by
      rw [mul_sum]; exact sum_congr rfl fun X hX => by rw [gE X₀ h₀ X hX]; ring
    have rB : 0 ≤ c * ((∑ X ∈ env ρ d X₀, F X * (g X * B X)) / #(env ρ d X₀)) := mul_nonneg c0 (div_nonneg (sum_nonneg fun X _ => Bn X) p.le)
    have FA : ∑ X ∈ env ρ d X₀, F X * A X ≤ #(env ρ d X₀) := by
      refine le_trans (sum_le_sum fun X _ => ?_) FE
      exact mul_le_of_le_one_right (F0 X).le (A1 X)
    have FA0 : 0 ≤ ∑ X ∈ env ρ d X₀, F X * A X := sum_nonneg fun X _ => mul_nonneg (F0 X).le (A0 X)
    by_cases fr : freq X₀
    · rw [ite_eq_right (not_not.2 fr), add_zero, div_le_iff₀ p, add_mul]
      by_cases gd : good X₀
      · rw [← mul_div_assoc, div_mul_cancel₀ _ p.ne', pull, pull]
        have a1 := mul_le_mul_of_nonneg_left (hAB X₀ h₀ fr gd) (g0 X₀)
        have a2 : g X₀ * (e * ∑ X ∈ env ρ d X₀, F X) ≤ 1 * (e * #(env ρ d X₀)) :=
          mul_le_mul (g1 X₀) (mul_le_mul_of_nonneg_left FE e0) (mul_nonneg e0 (sum_nonneg fun X _ => (F0 X).le)) zero_le_one
        linarith
      · rw [pull]
        have a1 : g X₀ * ∑ X ∈ env ρ d X₀, F X * A X ≤ e * #(env ρ d X₀) := mul_le_mul (bad X₀ h₀ fr gd) FA FA0 e0
        have := mul_nonneg rB p.le
        linarith
    · rw [ite_eq_left fr]
      have a1 : (∑ X ∈ env ρ d X₀, F X * (g X * A X)) / #(env ρ d X₀) ≤ 1 := by
        rw [div_le_one p, pull]
        exact (mul_le_mul (g1 X₀) FA FA0 zero_le_one).trans (one_mul _).le
      linarith
  constructor
  · have := key j q 1 zero_le_one j1 j0 q0 fun X₀ h₀ fr gd => by
      have a := h1 X₀ h₀ fr gd
      have b : ∑ X ∈ env ρ d X₀, F X * j X = j X₀ * ∑ X ∈ env ρ d X₀, F X := by
        rw [mul_sum]; exact sum_congr rfl fun X hX => by rw [jE X₀ h₀ X hX]; ring
      rw [b, one_mul]
      have := mul_nonneg e0 (sum_nonneg fun X (_ : X ∈ env ρ d X₀) => (F0 X).le)
      linarith
    rwa [one_mul] at this
  · exact key (fun X => if Vi X then q X else 0) q θ hθ (fun X => by split_ifs; exacts [q1 X, zero_le_one]) (fun X => by split_ifs; exacts [q0 X, le_rfl]) q0 h2

/-- Using the estimates on both sides. F(X) = g q or g j of the transposed table. -/
theorem two_sides {g j q : Table n → ℝ} {Vi : Table n → Prop} {θ E : ℝ} (hθ : θ ≤ 1 / 2)
    (g0 : ∀ X, 0 ≤ g X) (g1 : ∀ X, g X ≤ 1) (q0 : ∀ X, 0 ≤ q X) (q1 : ∀ X, q X ≤ 1)
    (b1 : ∑ X ∈ tables n d, (g (flip X) * q (flip X)) * (g X * j X) ≤ ∑ X ∈ tables n d, (g (flip X) * q (flip X)) * (g X * q X) + E)
    (c1 : ∑ X ∈ tables n d, (g (flip X) * j (flip X)) * (g X * j X) ≤ ∑ X ∈ tables n d, (g (flip X) * j (flip X)) * (g X * q X) + E)
    (b2 : ∑ X ∈ tables n d, (g (flip X) * q (flip X)) * (g X * if Vi X then q X else 0) ≤ θ * ∑ X ∈ tables n d, (g (flip X) * q (flip X)) * (g X * q X) + E) :
    (1 - 2 * θ) * (∑ X ∈ tables n d, (g (flip X) * j (flip X)) * (g X * j X) - 2 * E) - 2 * E ≤ cnt (tables n d) fun X => ¬ Vi X ∧ ¬ Vi (flip X) := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ X ∈ tables n d, (g (flip X) * q (flip X)) * (g X * q X) := ⟨_, rfl⟩
  have s1 : ∑ X ∈ tables n d, (g (flip X) * q (flip X)) * (g X * j X) = ∑ X ∈ tables n d, (g (flip X) * j (flip X)) * (g X * q X) := by
    rw [← sum_flip]; exact sum_congr rfl fun X _ => mul_comm _ _
  have z1 : ∑ X ∈ tables n d, (g (flip X) * j (flip X)) * (g X * j X) - 2 * E ≤ Z := by rw [s1] at b1; rw [hZ]; linarith
  have b3 : ∑ X ∈ tables n d, (g X * q X) * (g (flip X) * if Vi (flip X) then q (flip X) else 0) ≤ θ * Z + E := by
    rw [hZ]; refine le_trans (le_of_eq ?_) b2
    rw [← sum_flip]; rfl
  rw [← hZ] at b2
  have main : Z - (θ * Z + E) - (θ * Z + E) ≤ cnt (tables n d) fun X => ¬ Vi X ∧ ¬ Vi (flip X) := by
    refine le_trans (sub_le_sub (sub_le_sub_left b2 Z) b3) ?_
    rw [hZ, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_ind]
    refine sum_le_sum fun X _ => ?_
    obtain ⟨u, hu⟩ : ∃ u, u = g X * q X := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = g (flip X) * q (flip X) := ⟨_, rfl⟩
    have u0 : 0 ≤ u := by rw [hu]; exact mul_nonneg (g0 _) (q0 _)
    have v0 : 0 ≤ v := by rw [hv]; exact mul_nonneg (g0 _) (q0 _)
    have u1 : u ≤ 1 := by rw [hu]; exact mul_le_one₀ (g1 _) (q0 _) (q1 _)
    have v1 : v ≤ 1 := by rw [hv]; exact mul_le_one₀ (g1 _) (q0 _) (q1 _)
    have uv := mul_nonneg v0 u0
    have uv1 : v * u ≤ 1 := mul_le_one₀ v1 u0 u1
    by_cases x1 : Vi X <;> by_cases x2 : Vi (flip X) <;> simp only [x1, x2, ite_true, ite_false, not_true, not_false_iff, and_true, true_and, and_false, false_and, mul_zero, ← hu, ← hv, sub_zero] <;> nlinarith
  have : (1 - 2 * θ) * (∑ X ∈ tables n d, (g (flip X) * j (flip X)) * (g X * j X) - 2 * E) ≤ (1 - 2 * θ) * Z := mul_le_mul_of_nonneg_left z1 (by linarith)
  linarith

/-- Jensen's inequality on a set of tables. -/
theorem jensen {A : Finset (Table n)} (hA : A.Nonempty) (Y : Table n → ℝ) : #A * Real.exp (-((∑ X ∈ A, Y X) / #A)) ≤ ∑ X ∈ A, Real.exp (-Y X) := by
  have p : (0 : ℝ) < #A := by exact_mod_cast card_pos.2 hA
  have := convexOn_exp.map_sum_le (t := A) (w := fun _ => (#A : ℝ)⁻¹) (p := fun X => -Y X) (fun _ _ => by positivity) (by simp [p.ne']) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ← mul_sum, sum_neg_distrib] at this
  rw [← le_inv_mul_iff₀ p]
  refine le_trans (le_of_eq ?_) this
  congr 1; rw [mul_neg, inv_mul_eq_div]

end BallsRows
