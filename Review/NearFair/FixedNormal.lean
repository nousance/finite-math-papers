module

public import Review.NearFair.Conditioning
public import Review.NearFair.Relations
public import Review.UniformCorank.NearFair
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Choosing a normal after imposing fixed orthogonality constraints

There is still a nonzero normal when the number of random retained rows plus
the number of fixed constraints is smaller than the ambient dimension.  The
selection depends only on those retained rows and the fixed vectors.
-/

namespace NearFair

open Tikhomirov Matrix

noncomputable section

theorem exists_fixed_normal {m n i : ℕ} (hsize : m + i < n)
    (W : Matrix (Fin m) (Fin n) ℝ) (g : Fin i → Fin n → ℝ) :
    ∃ x ∈ sphere n, W *ᵥ x = 0 ∧ ∀ l, g l ⬝ᵥ x = 0 := by
  let A : Matrix (Fin m ⊕ Fin i) (Fin n) ℝ := Sum.elim W g
  have hdim : Module.finrank ℝ ((Fin m ⊕ Fin i) → ℝ) <
      Module.finrank ℝ (Fin n → ℝ) := by simpa using hsize
  have hk : LinearMap.ker A.mulVecLin ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hdim
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hAv : A *ᵥ v = 0 := hv
  refine ⟨fun j => v j / l2norm v, Reduction.normalize_mem_sphere hv0, ?_, ?_⟩
  · funext r
    have h := congrFun hAv (Sum.inl r)
    change ∑ j, W r j * v j = 0 at h
    change ∑ j, W r j * (v j / l2norm v) = 0
    rw [Reduction.sum_mul_div, h, zero_div]
  · intro l
    have h := congrFun hAv (Sum.inr l)
    change ∑ j, g l j * v j = 0 at h
    change ∑ j, g l j * (v j / l2norm v) = 0
    rw [Reduction.sum_mul_div, h, zero_div]

def fixedNormal {m n i : ℕ} (hsize : m + i < n)
    (W : Fin m → Fin n → Bool) (g : Fin i → Fin n → ℝ) : Fin n → ℝ :=
  Classical.choose (exists_fixed_normal hsize (signMatrixRect W) g)

theorem fixedNormal_mem_sphere {m n i : ℕ} (hsize : m + i < n)
    (W : Fin m → Fin n → Bool) (g : Fin i → Fin n → ℝ) :
    fixedNormal hsize W g ∈ sphere n :=
  (Classical.choose_spec (exists_fixed_normal hsize (signMatrixRect W) g)).1

theorem fixedNormal_kernel {m n i : ℕ} (hsize : m + i < n)
    (W : Fin m → Fin n → Bool) (g : Fin i → Fin n → ℝ) :
    signMatrixRect W *ᵥ fixedNormal hsize W g = 0 :=
  (Classical.choose_spec (exists_fixed_normal hsize (signMatrixRect W) g)).2.1

theorem fixedNormal_orth {m n i : ℕ} (hsize : m + i < n)
    (W : Fin m → Fin n → Bool) (g : Fin i → Fin n → ℝ) (l : Fin i) :
    g l ⬝ᵥ fixedNormal hsize W g = 0 :=
  (Classical.choose_spec (exists_fixed_normal hsize (signMatrixRect W) g)).2.2 l

/-- An augmented row relation, which includes the event that the two row
spans have a nonzero intersection.  Allowing a relation among the random
rows themselves makes this a stronger event to bound. -/
def AugmentedRelation {m n i : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (g : Fin i → Fin n → ℝ) : Prop :=
  ∃ z : Fin m → ℝ, ∃ c : Fin i → ℝ,
    z ᵥ* W = ∑ l, c l • g l ∧ (z ≠ 0 ∨ c ≠ 0)

theorem augmentedRelation_selected_orth {m n i : ℕ} (hsize : m + i < n)
    (W : Fin (m + 1) → Fin n → Bool) (g : Fin i → Fin n → ℝ)
    (hg : LinearIndependent ℝ g)
    (hrel : AugmentedRelation (signMatrixRect W) g) :
    ∃ k : Fin (m + 1),
      TailSmallBall.signSum (fixedNormal hsize (dropRow k W) g) (W k) = 0 := by
  obtain ⟨z, c, hz, hzc⟩ := hrel
  obtain ⟨k, hk⟩ := UniformCorank.row_space_covering (signMatrixRect W) g hg z c hz hzc
  refine ⟨k, ?_⟩
  have hx := fixedNormal_kernel hsize (dropRow k W) g
  have hx' : ((signMatrixRect W).submatrix
      (Subtype.val : {j : Fin (m + 1) // j ≠ k} → Fin (m + 1)) id) *ᵥ
        fixedNormal hsize (dropRow k W) g = 0 := by
    funext r
    obtain ⟨j, hj⟩ := (finSuccAboveEquiv k).surjective r
    have he : k.succAbove j = r.val := congrArg Subtype.val hj
    have hh := congrFun hx j
    change ∑ t, (if W (k.succAbove j) t then (1 : ℝ) else -1) *
      fixedNormal hsize (dropRow k W) g t = 0 at hh
    change ∑ t, (if W r.val t then (1 : ℝ) else -1) *
      fixedNormal hsize (dropRow k W) g t = 0
    simpa only [he] using hh
  have h := hk (fixedNormal hsize (dropRow k W) g) hx' (fixedNormal_orth hsize _ g)
  unfold TailSmallBall.signSum
  change ∑ j, (if W k j then (1 : ℝ) else -1) * fixedNormal hsize (dropRow k W) g j = 0 at h
  simpa only [mul_comm] using h

end

end NearFair
