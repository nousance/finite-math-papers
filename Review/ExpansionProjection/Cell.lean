module

public import Review.ExpansionProjection.Net

@[expose] public section

namespace RareZero.Projection

open Tikhomirov Tikhomirov.Compressible Tikhomirov.TheoremA Finset

noncomputable section

/-!
# Tensorization of a translated cell

The representative of a nonempty cell is fixed before considering
the random matrix. This avoids requiring a shifted estimate for the
integer point produced by randomized rounding.
-/

/-- Tensorization with a different centre in each row. -/
theorem varying_centers {m n : ℕ} {Ω : Type} [Fintype Ω]
    {μ : Ω → ℝ} (hμ : IsLaw μ) (ξ : Fin m → Ω → ℝ) {B κ : ℝ}
    (hn : 1 ≤ n) (hnm : n ≤ 4 * m) (hB : 1 ≤ B) (hκ : 0 < κ)
    (hsmall : ∀ t : ℝ, Real.sqrt n ≤ t → ∀ i,
      prob μ (fun a => |ξ i a| ≤ t) ≤ κ * t) :
    prob (piW (fun _ : Fin m => μ))
      (fun ω => l2norm (fun i => ξ i (ω i)) ≤ B * n)
      ≤ (6 * Real.exp 1 * B * κ * Real.sqrt n) ^ m := by
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hB0 : 0 ≤ B := by linarith
  have hε : Real.sqrt (n : ℝ) ≤ 2 * B * Real.sqrt n := by
    nlinarith [hs.le]
  have ht := FiniteMath.RareZero.tensorization_three_exp m (fun _ => Ω) (fun _ => μ)
    (fun _ => hμ) ξ (Real.sqrt n) κ hs hκ
    hsmall (2 * B * Real.sqrt n) hε
  have hroot : Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt m := by
    have hcast : (n : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hnm
    calc Real.sqrt (n : ℝ) ≤ Real.sqrt (4 * (m : ℝ)) := Real.sqrt_le_sqrt hcast
      _ = 2 * Real.sqrt m := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by norm_num)]
  have hbound : B * (n : ℝ) ≤ 2 * B * Real.sqrt n * Real.sqrt m := by
    calc B * (n : ℝ) = B * (Real.sqrt n * Real.sqrt n) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
      _ ≤ B * (Real.sqrt n * (2 * Real.sqrt m)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hroot hs.le) hB0
      _ = 2 * B * Real.sqrt n * Real.sqrt m := by ring
  have hm : prob (piW (fun _ : Fin m => μ))
      (fun ω => l2norm (fun i => ξ i (ω i)) ≤ B * n) ≤
      prob (piW (fun _ : Fin m => μ))
      (fun ω => l2norm (fun i => ξ i (ω i)) ≤ 2 * B * Real.sqrt n * Real.sqrt m) :=
    prob_mono (IsLaw.pi (fun _ : Fin m => hμ)).nonneg (fun ω hω => hω.trans hbound)
  have hc : 3 * Real.exp 1 * κ * (2 * B * Real.sqrt (n : ℝ)) =
      6 * Real.exp 1 * B * κ * Real.sqrt n := by ring
  rw [hc] at ht
  exact hm.trans ht


variable {m n : ℕ}

def Bounded (K : ℝ) (A : Fin m → Fin n → Option Bool) : Prop :=
  ∀ x, l2norm ((ternaryRealMat A).mulVec x) ≤ K * Real.sqrt n * l2norm x

def Cell (ρ κ K : ℝ) (v : Fin n → ℝ) (z : EuclideanSpace ℝ (Fin m))
    (A : Fin m → Fin n → Option Bool) : Prop :=
  Bounded K A ∧ ∃ u, (AllSmall ρ κ u ∧ l2norm (u - v) ≤ Real.sqrt n) ∧
    l2norm ((ternaryRealMat A).mulVec u - WithLp.ofLp z) ≤ 4 * K * n

theorem prob_cell_le {ρ L T K : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hn : 1 ≤ n) (hn4 : n ≤ 4 * m)
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 0 < T)
    (v : Fin n → ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    prob (ternaryMat ρ m n) (Cell ρ (L * T / Real.sqrt n) K v z) ≤
      (tensorBase K * L * T) ^ m := by
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hκ : 0 < L * T / Real.sqrt n := by positivity
  have he : 6 * Real.exp 1 * (20 * K) * (L * T / Real.sqrt n) * Real.sqrt n =
      tensorBase K * L * T := by unfold tensorBase; field_simp; ring
  by_cases hex : ∃ u₀, AllSmall ρ (L * T / Real.sqrt n) u₀ ∧
      l2norm (u₀ - v) ≤ Real.sqrt n
  · obtain ⟨u₀, hsmall, hclose⟩ := hex
    have ht := varying_centers (isLaw_ternaryVec hρ0 hρ1 (Fin n))
      (fun (i : Fin m) x => ternarySum u₀ x - WithLp.ofLp z i) hn hn4
      (show 1 ≤ 20 * K by linarith only [hK]) hκ
      (fun t ht i => hsmall t ht (WithLp.ofLp z i))
    rw [he] at ht
    refine le_trans ?_ ht
    refine prob_mono (isLaw_ternaryMat hρ0 hρ1 m n).nonneg ?_
    intro A hA
    obtain ⟨hbound, u, ⟨_, hclose'⟩, hu⟩ := hA
    change l2norm ((ternaryRealMat A).mulVec u₀ - WithLp.ofLp z) ≤ 20 * K * n
    have hδ : l2norm (u₀ - u) ≤ 2 * Real.sqrt n := by
      have h := l2norm_triangle u₀ v u
      rw [l2norm_sub_comm v u] at h
      linarith only [h, hclose, hclose']
    have him : l2norm ((ternaryRealMat A).mulVec u₀ - (ternaryRealMat A).mulVec u)
        ≤ 2 * K * n := by
      rw [← Matrix.mulVec_sub]
      refine (hbound _).trans ((mul_le_mul_of_nonneg_left hδ (by positivity :
        0 ≤ K * Real.sqrt n)).trans (le_of_eq ?_))
      rw [show K * Real.sqrt n * (2 * Real.sqrt n) = 2 * K * (Real.sqrt n * Real.sqrt n)
        by ring, Real.mul_self_sqrt (Nat.cast_nonneg n)]
    exact (l2norm_triangle _ _ _).trans ((add_le_add him hu).trans
      (by linarith only [show 0 ≤ K * n by positivity]))
  · have hfalse : ∀ A : Fin m → Fin n → Option Bool,
        ¬ Cell ρ (L * T / Real.sqrt n) K v z A := by
      rintro A ⟨_, u, hm, _⟩
      exact hex ⟨u, hm⟩
    rw [Tikhomirov.Rounding.prob_eq_zero _ hfalse]
    unfold tensorBase
    positivity

end

end RareZero.Projection
