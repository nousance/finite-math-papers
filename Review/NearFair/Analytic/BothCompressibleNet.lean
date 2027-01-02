module

public import Review.NearFair.Analytic.BothCompressibleGeometry

@[expose] public section

/-!
# Finite nets for sparse frames

Every net point is supported in the prescribed coordinate set, has rows
of norm at most one, and retains a uniform lower singular-value bound.
This lets the actual multivariate small-ball theorem apply to every point.
-/

namespace FiniteMath.NearFair.Analytic

open Tikhomirov Tikhomirov.Nets Matrix Finset
open _root_.NearFair

noncomputable section

theorem exists_coord_ball_net {n : ℕ} {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (J : Finset (Fin n)) :
    ∃ N : Finset (Fin n → ℝ), (N.card : ℝ) ≤ (3 / ν) ^ J.card ∧
      (∀ y ∈ N, l2norm y ≤ 1 ∧ ∀ j, j ∉ J → y j = 0) ∧
      ∀ x : Fin n → ℝ, l2norm x ≤ 1 → (∀ j, j ∉ J → x j = 0) →
        ∃ y ∈ N, l2norm (x - y) ≤ ν := by
  classical
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | ‖x‖ ≤ 1 ∧ ∀ j, j ∉ J → x j = 0}
  obtain ⟨N, hN, hcard, _, hnet⟩ := exists_net_of_mem (coordSubspace J) hν
    (by norm_num : (0 : ℝ) ≤ 1) S (fun x hx => hx.2) (fun x hx => hx.1)
  have hbase : (1 : ℝ) ≤ 1 + 2 / ν := by
    have h : (0 : ℝ) ≤ 2 / ν := by positivity
    linarith only [h]
  have hbound : (N.card : ℝ) ≤ (3 / ν) ^ J.card := by
    calc (N.card : ℝ) ≤ (1 + 2 / ν) ^ Module.finrank ℝ (coordSubspace J) := by
          simpa only [mul_one] using hcard
      _ ≤ (1 + 2 / ν) ^ J.card := pow_le_pow_right₀ hbase (finrank_coordSubspace_le J)
      _ ≤ (3 / ν) ^ J.card := pow_le_pow_left₀ (by positivity) (one_add_two_div_le hν hν1) _
  refine ⟨N.image (fun y => (WithLp.ofLp y : Fin n → ℝ)),
    (Nat.cast_le.mpr card_image_le).trans hbound, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    have hs := hN (mem_coe.mpr hz)
    exact ⟨by simpa only [Tikhomirov.Compressible.l2norm_eq_norm] using hs.1, hs.2⟩
  · intro x hx hxJ
    obtain ⟨y, hy, hxy⟩ := hnet (WithLp.toLp 2 x)
      ⟨by simpa only [← Tikhomirov.Compressible.l2norm_eq_norm] using hx, hxJ⟩
    refine ⟨WithLp.ofLp y, mem_image_of_mem _ hy, ?_⟩
    rw [Tikhomirov.Compressible.l2norm_eq_norm]
    exact hxy.le

/-- A frame net on one support. The lower bound is part of the filter,
and the covering proof shows that filtering loses none of the admissible
frames. -/
theorem exists_frame_net {d n : ℕ} {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hsmall : (d : ℝ) * ν ≤ 1 / 4) (J : Finset (Fin n)) :
    ∃ N : Finset (Matrix (Fin d) (Fin n) ℝ),
      (N.card : ℝ) ≤ (3 / ν) ^ (d * J.card) ∧
      (∀ V ∈ N, (∀ l, l2norm (V l) ≤ 1) ∧
        (∀ l j, j ∉ J → V l j = 0) ∧ Multivariate.LowerBound V (1 / 2)) ∧
      ∀ U : Matrix (Fin d) (Fin n) ℝ,
        (∀ l, l2norm (U l) ≤ 1) → (∀ l j, j ∉ J → U l j = 0) →
        Multivariate.LowerBound U (3 / 4) →
        ∃ V ∈ N, ∀ l, l2norm (U l - V l) ≤ ν := by
  classical
  obtain ⟨N₀, hc, hN, hnet⟩ := exists_coord_ball_net hν hν1 J
  let N := (Fintype.piFinset (fun _ : Fin d => N₀)).filter
    (fun V => Multivariate.LowerBound V (1 / 2))
  refine ⟨N, ?_, ?_, ?_⟩
  · calc (N.card : ℝ) ≤ ((Fintype.piFinset (fun _ : Fin d => N₀)).card : ℝ) :=
           Nat.cast_le.mpr (card_filter_le _ _)
         _ = (N₀.card : ℝ) ^ d := by
           rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]
         _ ≤ ((3 / ν) ^ J.card) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hc d
         _ = _ := by rw [← pow_mul, Nat.mul_comm]
  · intro V hV
    obtain ⟨hVp, hVl⟩ := mem_filter.mp hV
    have hrows := Fintype.mem_piFinset.mp hVp
    exact ⟨fun l => (hN _ (hrows l)).1,
      fun l j hj => (hN _ (hrows l)).2 j hj, hVl⟩
  · intro U hUn hUs hUl
    choose V hV hclose using fun l => hnet (U l) (hUn l) (hUs l)
    have hVl : Multivariate.LowerBound V (1 / 2) :=
      lowerBound_mono (lowerBound_perturb hν.le U V hUl hclose) (by linarith only [hsmall])
    exact ⟨V, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hV, hVl⟩, hclose⟩

structure IsFrameNet {d n : ℕ} (J : Finset (Fin n)) (ν : ℝ)
    (N : Finset (Matrix (Fin d) (Fin n) ℝ)) : Prop where
  card_le : (N.card : ℝ) ≤ (3 / ν) ^ (d * J.card)
  sound : ∀ V ∈ N, (∀ l, l2norm (V l) ≤ 1) ∧
    (∀ l j, j ∉ J → V l j = 0) ∧ Multivariate.LowerBound V (1 / 2)
  covers : ∀ U : Matrix (Fin d) (Fin n) ℝ,
    (∀ l, l2norm (U l) ≤ 1) → (∀ l j, j ∉ J → U l j = 0) →
    Multivariate.LowerBound U (3 / 4) → ∃ V ∈ N, ∀ l, l2norm (U l - V l) ≤ ν

theorem exists_frame_nets {d n : ℕ} {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hsmall : (d : ℝ) * ν ≤ 1 / 4) :
    ∃ N : Finset (Fin n) → Finset (Matrix (Fin d) (Fin n) ℝ),
      ∀ J, IsFrameNet J ν (N J) := by
  choose N hc hs hn using fun J : Finset (Fin n) => exists_frame_net hν hν1 hsmall J
  exact ⟨N, fun J => ⟨hc J, hs J, hn J⟩⟩

end

end FiniteMath.NearFair.Analytic
