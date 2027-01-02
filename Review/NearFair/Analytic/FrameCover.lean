module

public import Review.NearFair.Analytic.FrameBlocks

@[expose] public section

/-! # Covering both compressible kernels by independent finite block events -/

namespace FiniteMath.NearFair.Analytic

open Tikhomirov Matrix Finset
open _root_.NearFair

noncomputable section

def frameRadius (K ν : ℝ) (n : ℕ) : ℝ :=
  22 * K * ν * Real.sqrt ((1 / 50 : ℝ) * n)

theorem compressibleFrame_block_cover {d n k : ℕ} {p K δ ν : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hK : 1 ≤ K) (hν : 0 < ν)
    (hsmall : (d : ℝ) * ν ≤ 1 / 4) (hk : k ≤ n) (hfloor : ⌊(d : ℝ) * δ * n⌋₊ ≤ k)
    (N : Finset (Fin n) → Finset (Matrix (Fin d) (Fin n) ℝ))
    (hN : ∀ J, IsFrameNet J ν (N J)) (A : Fin n → Fin n → Bool)
    (hframe : HasCompressibleFrame d δ ν (signMatrixRect A))
    (hnorm : Compressible.CenteredNormEvent p K A) :
    ∃ J : Finset (Fin n), J.card = k ∧
      ∀ I : Finset (Fin n), FrameBlock I (N J) ν (frameRadius K ν n) A := by
  obtain ⟨X, hX, hcomp, hker⟩ := hframe
  obtain ⟨J, hJ, hclose, hrows, hlow⟩ :=
    exists_joint_support_exact hν.le hsmall hk hfloor X hX hcomp
  have hsupp : ∀ l j, j ∉ J → projectRows J X l j = 0 := by
    intro l j hj
    simp only [projectRows, Compressible.restrictTo, ite_eq_right hj]
  obtain ⟨V, hV, hUV⟩ := (hN J).covers (projectRows J X) hrows hsupp hlow
  have hXV : ∀ l, l2norm (X l - V l) ≤ 2 * ν := by
    intro l
    have h := (Tikhomirov.Compressible.l2norm_triangle (X l) (projectRows J X l) (V l)).trans
      (add_le_add (hclose l) (hUV l))
    simpa only [two_mul] using h
  have happrox : ∀ l : Fin d, ∃ a ∈ Compressible.shiftGrid n,
      Compressible.ApproxEvent K ν (V l) ((a : ℝ) * ν) A := fun l =>
    Compressible.kernel_near_approx hp0 hp1 hK hν A hnorm (X l) (V l) (hker l) (hXV l)
  choose a ha happ using happrox
  refine ⟨J, hJ, fun I => ⟨V, hV, a, Fintype.mem_piFinset.mpr ha, ?_⟩⟩
  intro l
  exact (l2norm_subsetEmbedding_le Iᶜ
    (fun i => TailSmallBall.signSum (V l) (A i) - (a l : ℝ) * ν)).trans (happ l)

theorem bothFrames_block_cover {d n k : ℕ} {p K δ ν : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hK : 1 ≤ K) (hν : 0 < ν)
    (hsmall : (d : ℝ) * ν ≤ 1 / 4) (hk : k ≤ n) (hfloor : ⌊(d : ℝ) * δ * n⌋₊ ≤ k)
    (N : Finset (Fin n) → Finset (Matrix (Fin d) (Fin n) ℝ))
    (hN : ∀ J, IsFrameNet J ν (N J)) (A : Fin n → Fin n → Bool)
    (hframe : HasBothCompressibleFrames d δ ν A)
    (hnorm : Compressible.CenteredNormEvent p K A)
    (hnormT : Compressible.CenteredNormEvent p K (transposeEquiv (Fin n) (Fin n) A)) :
    ∃ I J : Finset (Fin n), I.card = k ∧ J.card = k ∧
      FrameBlock I (N J) ν (frameRadius K ν n) A ∧
        FrameBlock J (N I) ν (frameRadius K ν n) (transposeEquiv (Fin n) (Fin n) A) := by
  obtain ⟨J, hJ, hright⟩ :=
    compressibleFrame_block_cover hp0 hp1 hK hν hsmall hk hfloor N hN A hframe.1 hnorm
  obtain ⟨I, hI, hleft⟩ :=
    compressibleFrame_block_cover hp0 hp1 hK hν hsmall hk hfloor N hN
      (transposeEquiv (Fin n) (Fin n) A) hframe.2 hnormT
  exact ⟨I, J, hI, hJ, hright I, hleft J⟩

theorem bothFrames_prob_le_of_blocks {d n k : ℕ} {p K δ ν B : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hK : 1 ≤ K) (hν : 0 < ν)
    (hsmall : (d : ℝ) * ν ≤ 1 / 4) (hk : k ≤ n) (hfloor : ⌊(d : ℝ) * δ * n⌋₊ ≤ k)
    (N : Finset (Fin n) → Finset (Matrix (Fin d) (Fin n) ℝ))
    (hN : ∀ J, IsFrameNet J ν (N J)) (hB : 0 ≤ B)
    (hblock : ∀ I J : Finset (Fin n), I.card = k → J.card = k →
      prob (bernMat p (Fin n) (Fin n)) (FrameBlock I (N J) ν (frameRadius K ν n)) ≤ B) :
    prob (bernMat p (Fin n) (Fin n)) (HasBothCompressibleFrames d δ ν) ≤
      2 * prob (bernMat p (Fin n) (Fin n)) (fun A => ¬Compressible.CenteredNormEvent p K A) +
        (n.choose k : ℝ) ^ 2 * B ^ 2 := by
  let S := powersetCard k (univ : Finset (Fin n))
  let E : (Finset (Fin n) × Finset (Fin n)) → (Fin n → Fin n → Bool) → Prop :=
    fun IJ A => FrameBlock IJ.1 (N IJ.2) ν (frameRadius K ν n) A ∧
      FrameBlock IJ.2 (N IJ.1) ν (frameRadius K ν n) (transposeEquiv (Fin n) (Fin n) A)
  let P : (Fin n → Fin n → Bool) → Prop := fun A => ∃ IJ ∈ S ×ˢ S, E IJ A
  let G : (Fin n → Fin n → Bool) → Prop := Compressible.CenteredNormEvent p K
  have hlaw := isLaw_bernMat hp0 hp1 (Fin n) (Fin n)
  have hpoint (IJ : Finset (Fin n) × Finset (Fin n)) (hIJ : IJ ∈ S ×ˢ S) :
      prob (bernMat p (Fin n) (Fin n)) (E IJ) ≤ B ^ 2 := by
    have hI := (mem_powersetCard.mp (mem_product.mp hIJ).1).2
    have hJ := (mem_powersetCard.mp (mem_product.mp hIJ).2).2
    have hind := frameBlocks_independent p ν (frameRadius K ν n) IJ.1 IJ.2
      (N IJ.2) (N IJ.1) (fun V hV => ((hN IJ.1).sound V hV).2.1)
    change prob (bernMat p (Fin n) (Fin n)) (E IJ) = _ at hind
    rw [hind, pow_two]
    exact mul_le_mul (hblock IJ.1 IJ.2 hI hJ) (hblock IJ.2 IJ.1 hJ hI)
      (hlaw.prob_nonneg _) hB
  have hu := (prob_exists_le hlaw.nonneg (S ×ˢ S) E).trans
    (sum_le_sum fun IJ hIJ => hpoint IJ hIJ)
  have hP : prob (bernMat p (Fin n) (Fin n)) P ≤ (n.choose k : ℝ) ^ 2 * B ^ 2 := by
    simpa only [P, S, sum_const, nsmul_eq_mul, card_product, card_powersetCard,
      card_univ, Fintype.card_fin, Nat.cast_mul, pow_two] using hu
  have hcover : ∀ A, HasBothCompressibleFrames d δ ν A →
      ¬G A ∨ ¬G (transposeEquiv (Fin n) (Fin n) A) ∨ P A := by
    intro A hA
    by_cases hG : G A
    · by_cases hGT : G (transposeEquiv (Fin n) (Fin n) A)
      · obtain ⟨I, J, hI, hJ, hr, hc⟩ :=
          bothFrames_block_cover hp0 hp1 hK hν hsmall hk hfloor N hN A hA hG hGT
        exact Or.inr (Or.inr ⟨(I, J), mem_product.mpr
          ⟨mem_powersetCard.mpr ⟨subset_univ I, hI⟩,
            mem_powersetCard.mpr ⟨subset_univ J, hJ⟩⟩, hr, hc⟩)
      · exact Or.inr (Or.inl hGT)
    · exact Or.inl hG
  have htrans := Reduction.prob_comp_equiv (transposeEquiv (Fin n) (Fin n))
    (bernMat_transpose p) (fun A => ¬G A)
  have h1 := (prob_mono hlaw.nonneg hcover).trans
    (prob_or_le hlaw.nonneg (fun A => ¬G A)
      (fun A => ¬G (transposeEquiv (Fin n) (Fin n) A) ∨ P A))
  have h2 := prob_or_le hlaw.nonneg
    (fun A => ¬G (transposeEquiv (Fin n) (Fin n) A)) P
  rw [htrans] at h2
  change prob (bernMat p (Fin n) (Fin n)) (HasBothCompressibleFrames d δ ν) ≤
    2 * prob (bernMat p (Fin n) (Fin n)) (fun A => ¬G A) + (n.choose k : ℝ) ^ 2 * B ^ 2
  linarith only [h1, h2, hP]

end

end FiniteMath.NearFair.Analytic
