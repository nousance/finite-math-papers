module

public import Review.NearFair.Analytic.BothCompressibleFinite

@[expose] public section

namespace FiniteMath.NearFair.Analytic

open Tikhomirov Matrix Finset
open _root_.NearFair

noncomputable section

def FrameApproxAll {d m n : ℕ} (R : ℝ) (V : Matrix (Fin d) (Fin n) ℝ)
    (z : Fin d → ℝ) (W : Fin m → Fin n → Bool) : Prop :=
  ∀ l, l2norm (fun i => TailSmallBall.signSum (V l) (W i) - z l) ≤ R

theorem frameApproxAll_prob_le {d m n : ℕ} {p τ θ q R : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hτ : 0 < τ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hq : 0 < q) (hR : 0 ≤ R)
    (V : Matrix (Fin d) (Fin n) ℝ) (z : Fin d → ℝ)
    (hsmall : prob (bernVec p (Fin n)) (Multivariate.BoxEvent V z τ) ≤ q)
    (hscale : Real.sqrt d * R ≤ τ * Real.sqrt (θ * m)) :
    prob (bernMat p (Fin m) (Fin n)) (FrameApproxAll R V z) ≤
      frameTensorBase θ q ^ m := by
  have hpoint : prob (bernVec p (Fin n)) (fun v => |frameError V z v| ≤ τ) ≤ q := by
    have hm := prob_mono (isLaw_bernVec hp0 hp1 (Fin n)).nonneg
      (fun v (hv : |frameError V z v| ≤ τ) l =>
        (Compressible.abs_coord_le_l2norm (fun l => TailSmallBall.signSum (V l) v - z l) l).trans
          ((le_abs_self (frameError V z v)).trans hv))
    exact hm.trans hsmall
  have ht := tensorization_two_holds m (fun _ => Fin n → Bool) (fun _ => bernVec p (Fin n))
    (fun _ => isLaw_bernVec hp0 hp1 _) (fun _ v => frameError V z v) τ q hτ hq
    (fun _ => hpoint) θ hθ hθ1
  have hexp : (m : ℝ) - θ * m = (1 - θ) * m := by ring
  rw [hexp, Real.rpow_mul_natCast (by positivity), Real.rpow_mul_natCast hq.le, ← mul_pow] at ht
  have hm := prob_mono (isLaw_bernMat hp0 hp1 (Fin m) (Fin n)).nonneg
    (fun W (hW : FrameApproxAll R V z W) =>
      (frobenius_from_columns hR (fun i l => TailSmallBall.signSum (V l) (W i) - z l) hW).trans hscale)
  exact hm.trans ht

theorem centeredNorm_rectangular_exp {p K : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hK : 0 ≤ K) (m n : ℕ) (hshape : n ≤ 2 * m) :
    prob (bernMat p (Fin m) (Fin n)) (fun W => ¬Compressible.CenteredNormEvent p K W) ≤
      (729 * Real.exp (-K ^ 2 / 64)) ^ m := by
  have hs := Tikhomirov.Compressible.spectral_event hp0 hp1 m n
    (K := (K / 4) * Real.sqrt m) (by positivity)
  have hlaw := isLaw_bernMat hp0 hp1 (Fin m) (Fin n)
  have hmono : prob (bernMat p (Fin m) (Fin n)) (fun W =>
      ∀ x : EuclideanSpace ℝ (Fin n),
        ‖Matrix.toEuclideanLin (shiftMat (-p) W) x‖ ≤
          2 * ((K / 4) * Real.sqrt m) * ‖x‖) ≤
      prob (bernMat p (Fin m) (Fin n)) (Compressible.CenteredNormEvent p K) := by
    refine prob_mono hlaw.nonneg fun W hW x => ?_
    have hx := hW (WithLp.toLp 2 x)
    rw [Compressible.centeredAction_eq_shift, Tikhomirov.Compressible.l2norm_smul]
    rw [Tikhomirov.Compressible.l2norm_mulVec_eq, Tikhomirov.Compressible.l2norm_eq_norm]
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    change 2 * ‖Matrix.toEuclideanLin (shiftMat (-p) W) (WithLp.toLp 2 x)‖ ≤
      K * Real.sqrt m * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖
    nlinarith only [hx]
  have hn : (9 : ℝ) ^ n ≤ (9 ^ 2) ^ m := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hshape
  have he : (((K / 4) * Real.sqrt (m : ℝ)) ^ 2 / 4) = (m : ℝ) * (K ^ 2 / 64) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    ring
  have hexp : Real.exp (-((m : ℝ) * (K ^ 2 / 64))) = Real.exp (-K ^ 2 / 64) ^ m := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  have hnum : (9 : ℝ) ^ n * 9 ^ m * Real.exp (-(((K / 4) * Real.sqrt (m : ℝ)) ^ 2 / 4)) ≤
      (729 * Real.exp (-K ^ 2 / 64)) ^ m := by
    rw [he, hexp]
    calc _ ≤ (9 ^ 2) ^ m * 9 ^ m * Real.exp (-K ^ 2 / 64) ^ m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by positivity)) (by positivity)
      _ = _ := by rw [← mul_pow, ← mul_pow]; norm_num
  rw [hlaw.prob_not]
  linarith only [hs, hmono, hnum]

def FrameAllBlock {d m n : ℕ} (N : Finset (Matrix (Fin d) (Fin n) ℝ))
    (ν R : ℝ) (W : Fin m → Fin n → Bool) : Prop :=
  ∃ V ∈ N, ∃ a ∈ frameGrid d n, FrameApproxAll R V (frameShift ν a) W

theorem frameAllBlock_prob_le {d m n : ℕ} {p ν R B : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (N : Finset (Matrix (Fin d) (Fin n) ℝ))
    (hpoint : ∀ V ∈ N, ∀ a ∈ frameGrid d n,
      prob (bernMat p (Fin m) (Fin n)) (FrameApproxAll R V (frameShift ν a)) ≤ B) :
    prob (bernMat p (Fin m) (Fin n)) (FrameAllBlock N ν R) ≤
      (N.card : ℝ) * (4 * (n : ℝ) + 3) ^ d * B := by
  have hlaw := isLaw_bernMat hp0 hp1 (Fin m) (Fin n)
  have hinner (V : Matrix (Fin d) (Fin n) ℝ) (hV : V ∈ N) :
      prob (bernMat p (Fin m) (Fin n))
        (fun W => ∃ a ∈ frameGrid d n, FrameApproxAll R V (frameShift ν a) W) ≤
      (4 * (n : ℝ) + 3) ^ d * B := by
    have h := (prob_exists_le hlaw.nonneg (frameGrid d n)
      (fun a => FrameApproxAll R V (frameShift ν a))).trans
        (sum_le_sum fun a ha => hpoint V hV a ha)
    simpa only [sum_const, nsmul_eq_mul, frameGrid_card] using h
  have h := (prob_exists_le hlaw.nonneg N
    (fun V W => ∃ a ∈ frameGrid d n, FrameApproxAll R V (frameShift ν a) W)).trans
      (sum_le_sum fun V hV => hinner V hV)
  change prob (bernMat p (Fin m) (Fin n))
    (fun W => ∃ V ∈ N, ∃ a ∈ frameGrid d n, FrameApproxAll R V (frameShift ν a) W) ≤ _
  simpa only [sum_const, nsmul_eq_mul, mul_assoc] using h

theorem compressibleFrame_all_cover {d m n k : ℕ} {p K δ ν : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hK : 1 ≤ K) (hν : 0 < ν)
    (hsmall : (d : ℝ) * ν ≤ 1 / 4) (hk : k ≤ n) (hfloor : ⌊(d : ℝ) * δ * n⌋₊ ≤ k)
    (N : Finset (Fin n) → Finset (Matrix (Fin d) (Fin n) ℝ))
    (hN : ∀ J, IsFrameNet J ν (N J)) (W : Fin m → Fin n → Bool)
    (hframe : HasCompressibleFrame d δ ν (signMatrixRect W))
    (hnorm : Compressible.CenteredNormEvent p K W) :
    ∃ J : Finset (Fin n), J.card = k ∧
      FrameAllBlock (N J) ν (frameRadius K ν m) W := by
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
      Compressible.ApproxEvent K ν (V l) ((a : ℝ) * ν) W := fun l =>
    Compressible.kernel_near_approx hp0 hp1 hK hν W hnorm (X l) (V l) (hker l) (hXV l)
  choose a ha happ using happrox
  exact ⟨J, hJ, V, hV, a, Fintype.mem_piFinset.mpr ha, happ⟩

/-- Exact finite rectangular one-frame estimate. All net, grid and norm
costs are explicit, and the multivariate radius is chosen first. -/
theorem oneFrame_finite (d : ℕ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ m n k : ℕ, ∀ p K δ ν θ : ℝ,
      1 / 4 ≤ p → p ≤ 3 / 4 → 1 ≤ K →
      0 < ν → ν ≤ 1 → (d : ℝ) * ν ≤ 1 / 4 →
      0 < θ → θ ≤ 1 → n ≤ 2 * m → k ≤ n → ⌊(d : ℝ) * δ * n⌋₊ ≤ k →
      (d : ℝ) * (22 * K * ν) ^ 2 ≤ 25 * τ ^ 2 * θ →
      prob (bernMat p (Fin m) (Fin n))
        (fun W => HasCompressibleFrame d δ ν (signMatrixRect W)) ≤
        (729 * Real.exp (-K ^ 2 / 64)) ^ m +
          (n.choose k : ℝ) * (3 / ν) ^ (d * k) * (4 * (n : ℝ) + 3) ^ d *
            frameTensorBase θ ((max p (1 - p)) ^ d) ^ m := by
  obtain ⟨τ, hτ, hτall⟩ := Multivariate.multivariate_small_ball d (1 / 2) (by norm_num)
  refine ⟨τ, hτ, ?_⟩
  intro m n k p K δ ν θ hpquarter hpthreequarter hK hν hν1 hsmall hθ hθ1 hshape hk hfloor hscale
  have hp0 : 0 ≤ p := by linarith only [hpquarter]
  have hp1 : p ≤ 1 := by linarith only [hpthreequarter]
  have hK0 : 0 ≤ K := by linarith only [hK]
  have hlaw := isLaw_bernMat hp0 hp1 (Fin m) (Fin n)
  obtain ⟨N, hN⟩ := exists_frame_nets (d := d) (n := n) hν hν1 hsmall
  let b := frameTensorBase θ ((max p (1 - p)) ^ d)
  let B := (3 / ν) ^ (d * k) * (4 * (n : ℝ) + 3) ^ d * b ^ m
  have hb : 0 ≤ b := frameTensorBase_nonneg hθ (pow_nonneg (hp0.trans (le_max_left _ _)) d)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hR : 0 ≤ frameRadius K ν m := by unfold frameRadius; positivity
  have hsc : Real.sqrt d * frameRadius K ν m ≤ τ * Real.sqrt (θ * m) := by
    simpa only [Nat.sub_zero] using
      frameRadius_scale (n := m) (k := 0) hK0 hν.le hτ.le hθ.le (by omega) hscale
  have hblock (J : Finset (Fin n)) (hJ : J.card = k) :
      prob (bernMat p (Fin m) (Fin n)) (FrameAllBlock (N J) ν (frameRadius K ν m)) ≤ B := by
    have hpnt : ∀ V ∈ N J, ∀ a ∈ frameGrid d n,
        prob (bernMat p (Fin m) (Fin n))
          (FrameApproxAll (frameRadius K ν m) V (frameShift ν a)) ≤ b ^ m := by
      intro V hV a _
      have hVs := (hN J).sound V hV
      have hq : 0 < (max p (1 - p)) ^ d := pow_pos
        (lt_of_lt_of_le (by linarith only [hpquarter] : 0 < p) (le_max_left _ _)) d
      exact frameApproxAll_prob_le hp0 hp1 hτ hθ hθ1 hq hR V (frameShift ν a)
        (hτall n V hVs.1 hVs.2.2 p hpquarter hpthreequarter _) hsc
    have hcN := (hN J).card_le
    rw [hJ] at hcN
    exact (frameAllBlock_prob_le hp0 hp1 (N J) hpnt).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcN (by positivity)) (pow_nonneg hb _))
  let S := powersetCard k (univ : Finset (Fin n))
  have hunion : prob (bernMat p (Fin m) (Fin n))
      (fun W => ∃ J ∈ S, FrameAllBlock (N J) ν (frameRadius K ν m) W) ≤
        (n.choose k : ℝ) * B := by
    have h := (prob_exists_le hlaw.nonneg S
      (fun J => FrameAllBlock (N J) ν (frameRadius K ν m))).trans
      (sum_le_sum fun J hJ => hblock J (mem_powersetCard.mp hJ).2)
    simpa only [S, sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin] using h
  have hcover : ∀ W : Fin m → Fin n → Bool, HasCompressibleFrame d δ ν (signMatrixRect W) →
      ¬Compressible.CenteredNormEvent p K W ∨
        ∃ J ∈ S, FrameAllBlock (N J) ν (frameRadius K ν m) W := by
    intro W hW
    by_cases hnorm : Compressible.CenteredNormEvent p K W
    · obtain ⟨J, hJ, hblock⟩ := compressibleFrame_all_cover hp0 hp1 hK hν hsmall hk hfloor N hN W hW hnorm
      exact Or.inr ⟨J, mem_powersetCard.mpr ⟨subset_univ J, hJ⟩, hblock⟩
    · exact Or.inl hnorm
  have hf := (prob_mono hlaw.nonneg hcover).trans
    ((prob_or_le hlaw.nonneg _ _).trans
      (add_le_add (centeredNorm_rectangular_exp hp0 hp1 hK0 m n hshape) hunion))
  simpa only [B, b, mul_assoc] using hf

end

end FiniteMath.NearFair.Analytic
