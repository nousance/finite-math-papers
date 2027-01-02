module

public import Review.NearFair.CircuitDeletion
public import Review.NearFair.Analytic.ThetaSpacePattern

@[expose] public section

namespace NearFair.General
open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic
noncomputable section

def thetaFirstPivot {m : ℕ} (l : ThetaLabel (m + 2)) : Fin (m + 2) := thetaEmbedding l 2

def thetaSecondPivot {m : ℕ} (l : ThetaLabel (m + 2)) : Fin (m + 1) :=
  (finSuccAboveEquiv (thetaFirstPivot l)).symm
    ⟨thetaEmbedding l 4, (thetaEmbedding l).injective.ne (by decide)⟩

theorem thetaSecondPivot_spec {m : ℕ} (l : ThetaLabel (m + 2)) :
    (thetaFirstPivot l).succAbove (thetaSecondPivot l) = thetaEmbedding l 4 := by
  exact congrArg Subtype.val ((finSuccAboveEquiv (thetaFirstPivot l)).apply_symm_apply _)

def thetaDrop {m n : ℕ} (l : ThetaLabel (m + 2)) (W : Fin (m + 2) → Fin n → Bool) :
    Fin m → Fin n → Bool := dropRow (thetaSecondPivot l) (dropRow (thetaFirstPivot l) W)

def thetaRetainedEmbedding {m : ℕ} (l : ThetaLabel (m + 2)) : Fin m ↪ Fin (m + 2) :=
  (⟨(thetaSecondPivot l).succAbove, Fin.succAbove_right_injective⟩ : Fin m ↪ Fin (m + 1)).trans
    ⟨(thetaFirstPivot l).succAbove, Fin.succAbove_right_injective⟩

theorem thetaRetainedEmbedding_ne_first {m : ℕ} (l : ThetaLabel (m + 2)) (i : Fin m) :
    thetaRetainedEmbedding l i ≠ thetaEmbedding l 2 :=
  Fin.succAbove_ne _ _

theorem thetaRetainedEmbedding_ne_second {m : ℕ} (l : ThetaLabel (m + 2)) (i : Fin m) :
    thetaRetainedEmbedding l i ≠ thetaEmbedding l 4 := by
  rw [← thetaSecondPivot_spec l]
  exact Fin.succAbove_right_injective.ne (Fin.succAbove_ne _ _)

theorem relation_dropRow_of_zero_pivot {m n : ℕ} (W : Fin (m + 1) → Fin n → Bool)
    (v : Fin (m + 1) → ℝ) (i : Fin (m + 1))
    (hv : v ᵥ* signMatrixRect W = 0) (hvi : v i = 0) :
    (fun t => v (i.succAbove t)) ᵥ* signMatrixRect (dropRow i W) = 0 := by
  funext j
  have hj := congrFun hv j
  change (∑ t, v t * (if W t j then (1 : ℝ) else -1)) = 0 at hj
  rw [Fin.sum_univ_succAbove _ i, hvi, zero_mul, zero_add] at hj
  exact hj

theorem theta_column_relations {m n : ℕ} (l : ThetaLabel m) (W : Fin m → Fin n → Bool)
    (hW : columnEvent (thetaLabelPattern l) W) :
    thetaU l ᵥ* signMatrixRect W = 0 ∧ thetaV l ᵥ* signMatrixRect W = 0 := by
  constructor
  · funext j
    exact thetaPattern_relations l _ (hW j) 0
  · funext j
    exact thetaPattern_relations l _ (hW j) 1

theorem theta_pivot_coefficients {m : ℕ} (l : ThetaLabel (m + 2)) :
    thetaU l (thetaFirstPivot l) ≠ 0 ∧ thetaV l (thetaFirstPivot l) = 0 ∧
      thetaV l ((thetaFirstPivot l).succAbove (thetaSecondPivot l)) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [thetaFirstPivot, thetaU_apply]
    exact neg_ne_zero.mpr (copySign_ne_zero _)
  · rw [thetaFirstPivot, thetaV_apply]
    rfl
  · rw [thetaSecondPivot_spec, thetaV_apply]
    exact neg_ne_zero.mpr (copySign_ne_zero _)

theorem thetaDrop_rank {m n : ℕ} (l : ThetaLabel (m + 2))
    (W : Fin (m + 2) → Fin n → Bool) (hW : columnEvent (thetaLabelPattern l) W) :
    (signMatrixRect (thetaDrop l W)).rank = (signMatrixRect W).rank := by
  obtain ⟨hu, hv⟩ := theta_column_relations l W hW
  obtain ⟨hui, hvi, hvj⟩ := theta_pivot_coefficients l
  have hv' := relation_dropRow_of_zero_pivot W (thetaV l) (thetaFirstPivot l) hv hvi
  have h1 := dropRow_kernel_iff W (thetaU l) hu hui
  have h2 := dropRow_kernel_iff (dropRow (thetaFirstPivot l) W)
    (fun t => thetaV l ((thetaFirstPivot l).succAbove t)) hv' hvj
  apply UniformCorank.rank_eq_of_ker_mulVecLin_eq (signMatrixRect W)
    (signMatrixRect (thetaDrop l W))
  ext x
  exact (h2 x).trans (h1 x)

theorem prob_thetaDrop_and_le {m n : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (l : ThetaLabel (m + 2)) (H : (Fin m → Fin n → Bool) → Prop) :
    prob (bernMat p (Fin (m + 2)) (Fin n))
      (fun W => H (thetaDrop l W) ∧ columnEvent (thetaLabelPattern l) W) ≤
        (h ^ 2) ^ n * prob (bernMat p (Fin m) (Fin n)) H := by
  let i := thetaFirstPivot l
  let j := thetaSecondPivot l
  let v := fun t => thetaV l (i.succAbove t)
  let G := fun W : Fin (m + 1) → Fin n → Bool => H (dropRow j W) ∧ v ᵥ* signMatrixRect W = 0
  obtain ⟨hui, hvi, hvj⟩ := theta_pivot_coefficients l
  have hlaw := isLaw_bernMat hp0 hp1 (Fin (m + 2)) (Fin n)
  have hc : ∀ W, H (thetaDrop l W) ∧ columnEvent (thetaLabelPattern l) W →
      G (dropRow i W) ∧ thetaU l ᵥ* signMatrixRect W = 0 := by
    intro W hW
    obtain ⟨hu, hv⟩ := theta_column_relations l W hW.2
    exact ⟨⟨hW.1, relation_dropRow_of_zero_pivot W (thetaV l) i hv hvi⟩, hu⟩
  have h1 := prob_relation_dropRow_and_le hp0 hp1 hh hp hpc (thetaU l) i hui G
  have h2 := prob_relation_dropRow_and_le hp0 hp1 hh hp hpc v j hvj H
  calc _ ≤ h ^ n * prob (bernMat p (Fin (m + 1)) (Fin n)) G :=
         (prob_mono hlaw.nonneg hc).trans h1
       _ ≤ h ^ n * (h ^ n * prob (bernMat p (Fin m) (Fin n)) H) :=
         mul_le_mul_of_nonneg_left h2 (pow_nonneg hh n)
       _ = _ := by rw [pow_two, mul_pow]; ring

theorem thetaSpace_vanishing_pivots {m : ℕ} (l : ThetaLabel m) (z : Fin m → ℝ)
    (hz : z ∈ thetaSpace l) (h2 : z (thetaEmbedding l 2) = 0)
    (h4 : z (thetaEmbedding l 4) = 0) : z = 0 := by
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hz
  have ha : a = 0 := by
    have h := congrFun hab (thetaEmbedding l 2)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, thetaU_apply, thetaV_apply, h2] at h
    change a * (-copySign (thetaSigns l 2)) + b * 0 = 0 at h
    rw [mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (neg_ne_zero.mpr (copySign_ne_zero _))
  have hb : b = 0 := by
    have h := congrFun hab (thetaEmbedding l 4)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, thetaU_apply, thetaV_apply, h4] at h
    change a * 0 + b * (-copySign (thetaSigns l 4)) = 0 at h
    rw [mul_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right (neg_ne_zero.mpr (copySign_ne_zero _))
  rw [← hab, ha, hb]
  simp

theorem thetaDrop_circuit_independent {m r : ℕ} (hr : 0 < r)
    (l : ThetaLabel (m + 2)) (b : Fin r ↪ Fin m) (τ : Fin r → Bool) :
    embeddedRelation (b.trans (thetaRetainedEmbedding l)) (fun i => copySign (τ i)) ∉ thetaSpace l := by
  intro hm
  let z := embeddedRelation (b.trans (thetaRetainedEmbedding l)) (fun i => copySign (τ i))
  have h2 : z (thetaEmbedding l 2) = 0 :=
    embeddedRelation_apply_off _ _ _ (fun i => thetaRetainedEmbedding_ne_first l (b i))
  have h4 : z (thetaEmbedding l 4) = 0 :=
    embeddedRelation_apply_off _ _ _ (fun i => thetaRetainedEmbedding_ne_second l (b i))
  have hz := thetaSpace_vanishing_pivots l z hm h2 h4
  let t : Fin r := ⟨0, hr⟩
  have ht := congrFun hz ((b.trans (thetaRetainedEmbedding l)) t)
  change embeddedRelation _ _ _ = 0 at ht
  rw [embeddedRelation_apply] at ht
  exact copySign_ne_zero _ ht

end
end NearFair.General
