module

public import Review.NearFair.Analytic.BothCompressibleNet
public import Review.NearFair.Analytic.BlockIndependence
public import Review.NearFair.Multivariate.Main
public import Review.NearFair.Compressible.KernelNet

@[expose] public section

/-!
# Tensorization of the frame equations

Rows are independent after restricting to any prescribed set. The scalar
variable used in tensorization is the Euclidean norm of the frame residual.
Its small-ball probability is bounded by the proved multivariate theorem.
-/

namespace FiniteMath.NearFair.Analytic

open Tikhomirov Matrix Finset
open _root_.NearFair

noncomputable section

def subsetEmbedding {n : ℕ} (S : Finset (Fin n)) : Fin S.card ↪ Fin n :=
  S.equivFin.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩

theorem subsetEmbedding_mem {n : ℕ} (S : Finset (Fin n)) (i : Fin S.card) :
    subsetEmbedding S i ∈ S := (S.equivFin.symm i).property

theorem sum_subsetEmbedding {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℝ) :
    ∑ i : Fin S.card, f (subsetEmbedding S i) = ∑ i ∈ S, f i := by
  have h := S.equivFin.symm.sum_comp (fun j : S => f j)
  exact h.trans (sum_coe_sort S f)

theorem l2norm_subsetEmbedding_le {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℝ) :
    l2norm (fun i => f (subsetEmbedding S i)) ≤ l2norm f := by
  apply Real.sqrt_le_sqrt
  change (∑ i : Fin S.card, (f (subsetEmbedding S i)) ^ 2) ≤ ∑ i, f i ^ 2
  rw [sum_subsetEmbedding S (fun i => f i ^ 2)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => sq_nonneg (f i))

theorem l2norm_sq_sum {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    l2norm x ^ 2 = ∑ i, x i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem frobenius_from_columns {r d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (E : Matrix (Fin r) (Fin d) ℝ) (hE : ∀ l, l2norm (fun i => E i l) ≤ R) :
    l2norm (fun i => l2norm (E i)) ≤ Real.sqrt d * R := by
  have hsq (l : Fin d) : (∑ i, E i l ^ 2) ≤ R ^ 2 := by
    have h := (sq_le_sq₀ (Tikhomirov.Compressible.l2norm_nonneg _) hR).mpr (hE l)
    simpa only [l2norm_sq_sum] using h
  have hsum : (∑ i, l2norm (E i) ^ 2) ≤ (d : ℝ) * R ^ 2 := by
    calc (∑ i, l2norm (E i) ^ 2) = ∑ l, ∑ i, E i l ^ 2 := by
           simp only [l2norm_sq_sum]
           exact sum_comm
         _ ≤ ∑ _l : Fin d, R ^ 2 := sum_le_sum fun l _ => hsq l
         _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) hR, ?_⟩
  simpa only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)] using hsum

def frameError {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) (z : Fin d → ℝ)
    (v : Fin n → Bool) : ℝ := l2norm (fun l => TailSmallBall.signSum (V l) v - z l)

def FrameApproxOn {d n : ℕ} (S : Finset (Fin n)) (R : ℝ)
    (V : Matrix (Fin d) (Fin n) ℝ) (z : Fin d → ℝ)
    (A : Fin n → Fin n → Bool) : Prop :=
  ∀ l, l2norm (fun i : Fin S.card => TailSmallBall.signSum (V l) (A (subsetEmbedding S i)) - z l) ≤ R

def frameTensorBase (θ q : ℝ) : ℝ :=
  (Real.exp 1 / θ) ^ θ * q ^ (1 - θ)

theorem frameTensorBase_nonneg {θ q : ℝ} (hθ : 0 < θ) (hq : 0 ≤ q) :
    0 ≤ frameTensorBase θ q := by unfold frameTensorBase; positivity

/-- Tensorization for a prescribed frame and selected rows. -/
theorem frameApproxOn_prob_le {d n : ℕ} {p τ θ q R : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hτ : 0 < τ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hq : 0 < q) (hR : 0 ≤ R) (S : Finset (Fin n))
    (V : Matrix (Fin d) (Fin n) ℝ) (z : Fin d → ℝ)
    (hsmall : prob (bernVec p (Fin n)) (Multivariate.BoxEvent V z τ) ≤ q)
    (hscale : Real.sqrt d * R ≤ τ * Real.sqrt (θ * S.card)) :
    prob (bernMat p (Fin n) (Fin n)) (FrameApproxOn S R V z) ≤
      frameTensorBase θ q ^ S.card := by
  have hpoint : prob (bernVec p (Fin n)) (fun v => |frameError V z v| ≤ τ) ≤ q := by
    have hm := prob_mono (isLaw_bernVec hp0 hp1 (Fin n)).nonneg
      (fun v (hv : |frameError V z v| ≤ τ) l =>
        (Compressible.abs_coord_le_l2norm (fun l => TailSmallBall.signSum (V l) v - z l) l).trans
          ((le_abs_self (frameError V z v)).trans hv))
    exact hm.trans hsmall
  have ht := tensorization_two_holds S.card (fun _ => Fin n → Bool) (fun _ => bernVec p (Fin n))
    (fun _ => isLaw_bernVec hp0 hp1 _) (fun _ v => frameError V z v) τ q hτ hq
    (fun _ => hpoint) θ hθ hθ1
  have hexp : (S.card : ℝ) - θ * S.card = (1 - θ) * S.card := by ring
  rw [hexp, Real.rpow_mul_natCast (by positivity), Real.rpow_mul_natCast hq.le, ← mul_pow] at ht
  have hm : prob (bernMat p (Fin S.card) (Fin n))
      (fun W => ∀ l, l2norm (fun i => TailSmallBall.signSum (V l) (W i) - z l) ≤ R) ≤
      prob (bernMat p (Fin S.card) (Fin n))
        (fun W => l2norm (fun i => frameError V z (W i)) ≤ τ * Real.sqrt (θ * S.card)) := by
    apply prob_mono (isLaw_bernMat hp0 hp1 (Fin S.card) (Fin n)).nonneg
    intro W hW
    exact (frobenius_from_columns hR (fun i l => TailSmallBall.signSum (V l) (W i) - z l) hW).trans hscale
  have he := prob_bernMat_row_embedding p (subsetEmbedding S)
    (fun W => ∀ l, l2norm (fun i => TailSmallBall.signSum (V l) (W i) - z l) ≤ R)
  change prob (bernMat p (Fin n) (Fin n)) (FrameApproxOn S R V z) = _ at he
  rw [he]
  exact hm.trans ht

/-- The radius for the actual frame estimate is supplied by the proved
Lemma 9.1, before all dimensions, supports, biases and centers. -/
theorem exists_frame_radius (d : ℕ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ n : ℕ, ∀ S : Finset (Fin n),
      ∀ V : Matrix (Fin d) (Fin n) ℝ, (∀ l, l2norm (V l) ≤ 1) →
        Multivariate.LowerBound V (1 / 2) →
        ∀ p : ℝ, 1 / 4 ≤ p → p ≤ 3 / 4 → ∀ z : Fin d → ℝ,
        ∀ θ R : ℝ, 0 < θ → θ ≤ 1 → 0 ≤ R →
          Real.sqrt d * R ≤ τ * Real.sqrt (θ * S.card) →
          prob (bernMat p (Fin n) (Fin n)) (FrameApproxOn S R V z) ≤
            frameTensorBase θ ((max p (1 - p)) ^ d) ^ S.card := by
  obtain ⟨τ, hτ, hτall⟩ := Multivariate.multivariate_small_ball d (1 / 2) (by norm_num)
  refine ⟨τ, hτ, ?_⟩
  intro n S V hV hVl p hp0 hp1 z θ R hθ hθ1 hR hscale
  have hq : 0 < (max p (1 - p)) ^ d := by
    apply pow_pos
    exact lt_of_lt_of_le (by linarith only [hp0] : 0 < p) (le_max_left _ _)
  exact frameApproxOn_prob_le (by linarith only [hp0]) (by linarith only [hp1])
    hτ hθ hθ1 hq hR S V z (hτall n V hV hVl p hp0 hp1 z) hscale

end

end FiniteMath.NearFair.Analytic
