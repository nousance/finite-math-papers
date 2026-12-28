module

public import Review.NearFair.Compressible.Estimate

@[expose] public section

/-! # The kernel net argument with a variable tensorization parameter -/

namespace NearFair.RefinedCompressible

open Finset Tikhomirov Compressible TailSmallBall

noncomputable section

theorem kernel_near_residual {p K ν : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hK : 1 ≤ K) (hν : 0 < ν) {m n : ℕ} (M : Fin m → Fin n → Bool)
    (hM : CenteredNormEvent p K M) (x y : Fin n → ℝ)
    (hx : signAction M x = 0) (hd : l2norm (x - y) ≤ 2 * ν) :
    ∃ l ∈ shiftGrid n, l2norm (fun i => signSum y (M i) - (l : ℝ) * ν) ≤
      (2 * K + 1) * ν * Real.sqrt (m : ℝ) := by
  let d := y - x
  let s := (2 * p - 1) * ∑ j, d j
  have hd' : l2norm d ≤ 2 * ν := by
    dsimp [d]
    rw [Tikhomirov.Compressible.l2norm_sub_comm]
    exact hd
  have hμ : |2 * p - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hs : |s| ≤ 2 * ν * n := by
    dsimp [s]
    rw [abs_mul]
    have hsum := (abs_sum_le_card_mul_l2norm d).trans
      (mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg n))
    calc |2 * p - 1| * |∑ j, d j| ≤ 1 * ((n : ℝ) * (2 * ν)) :=
          mul_le_mul hμ hsum (abs_nonneg _) zero_le_one
      _ = 2 * ν * n := by ring
  obtain ⟨l, hl, hls⟩ := exists_shiftGrid hν hs
  refine ⟨l, hl, ?_⟩
  have haction : signAction M d = signAction M y := by
    dsimp [d]
    rw [signAction_sub, hx, sub_zero]
  have heq : (fun i => signSum y (M i) - (l : ℝ) * ν) =
      centeredAction p M d + (fun _ : Fin m => s - (l : ℝ) * ν) := by
    funext i
    have hdi := congrFun haction i
    change signSum d (M i) = signSum y (M i) at hdi
    dsimp [centeredAction, s]
    rw [hdi]
    ring
  have hcenter : l2norm (centeredAction p M d) ≤ 2 * K * ν * Real.sqrt (m : ℝ) := by
    have h := (hM d).trans (mul_le_mul_of_nonneg_left hd'
      (mul_nonneg (by linarith) (Real.sqrt_nonneg _)))
    nlinarith
  rw [heq]
  have hnorm := Tikhomirov.Compressible.l2norm_add_le (centeredAction p M d)
    (fun _ : Fin m => s - (l : ℝ) * ν)
  rw [Tikhomirov.Compressible.l2norm_const] at hnorm
  have hshift := mul_le_mul_of_nonneg_right hls (Real.sqrt_nonneg (m : ℝ))
  nlinarith

def ApproxEvent {m n : ℕ} (A ε K ν : ℝ) (y : Fin n → ℝ) (a : ℝ)
    (M : Fin m → Fin n → Bool) : Prop :=
  l2norm (fun i => signSum y (M i) - a) ≤ A * K * ν * Real.sqrt (ε * m)

def tensorBase (ε ρ : ℝ) : ℝ := (Real.exp 1 / ε) ^ ε * ρ ^ (1 - ε)

theorem tensorBase_nonneg {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ) : 0 ≤ tensorBase ε ρ := by
  unfold tensorBase
  positivity

theorem kernel_near_approx {p A ε K ν : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hK : 1 ≤ K) (hν : 0 < ν) (hε : 0 ≤ ε)
    (hgeom : 2 * K + 1 ≤ A * K * Real.sqrt ε) {m n : ℕ} (M : Fin m → Fin n → Bool)
    (hM : CenteredNormEvent p K M) (x y : Fin n → ℝ)
    (hx : signAction M x = 0) (hd : l2norm (x - y) ≤ 2 * ν) :
    ∃ l ∈ shiftGrid n, ApproxEvent A ε K ν y ((l : ℝ) * ν) M := by
  obtain ⟨l, hl, hb⟩ := kernel_near_residual hp0 hp1 hK hν M hM x y hx hd
  refine ⟨l, hl, hb.trans ?_⟩
  change (2 * K + 1) * ν * Real.sqrt (m : ℝ) ≤ A * K * ν * Real.sqrt (ε * m)
  rw [Real.sqrt_mul hε]
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgeom hν.le) (Real.sqrt_nonneg (m : ℝ))
  nlinarith

theorem approxEvent_prob_le {p A ε K ν ρ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hA : 0 < A) (hε : 0 < ε) (hε1 : ε < 1) (hK : 0 < K) (hν : 0 < ν) (hρ : 0 < ρ)
    {m n : ℕ} (y : Fin n → ℝ) (hy : signLevy p y (A * K * ν) ≤ ρ) (a : ℝ) :
    prob (bernMat p (Fin m) (Fin n)) (ApproxEvent A ε K ν y a) ≤ tensorBase ε ρ ^ m := by
  have h := tensorization_two_holds m (fun _ => Fin n → Bool) (fun _ => bernVec p (Fin n))
    (fun _ => isLaw_bernVec hp0 hp1 _) (fun _ v => signSum y v - a) (A * K * ν) ρ
    (by positivity) hρ (fun _ => (prob_le_levy _ _ _ a).trans hy) ε hε hε1.le
  have he : (m : ℝ) - ε * m = (1 - ε) * m := by ring
  rw [he, Real.rpow_mul_natCast (by positivity), Real.rpow_mul_natCast hρ.le, ← mul_pow] at h
  exact h

theorem kernel_subset_prob_le {p A ε K ν ρ δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hA : 0 < A) (hε : 0 < ε) (hε1 : ε < 1) (hK : 1 ≤ K)
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hρ : 0 < ρ) (hδ : δ ≤ 1)
    (hgeom : 2 * K + 1 ≤ A * K * Real.sqrt ε)
    {m n : ℕ} (S : Set (Fin n → ℝ)) (hS : S ⊆ Comp n δ ν)
    (hsmall : ∀ x ∈ S, ∀ y : Fin n → ℝ, l2norm (x - y) ≤ 2 * ν →
      signLevy p y (A * K * ν) ≤ ρ) :
    prob (bernMat p (Fin m) (Fin n)) (fun M => ∃ x ∈ S, signAction M x = 0) ≤
      prob (bernMat p (Fin m) (Fin n)) (fun M => ¬CenteredNormEvent p K M) +
        (4 * (n : ℝ) + 3) * ((n.choose ⌊δ * n⌋₊ : ℝ) * (5 / ν) ^ ⌊δ * n⌋₊) * tensorBase ε ρ ^ m := by
  classical
  obtain ⟨N, hNc, hNnet⟩ := exists_compressible_approximating_net (n := n) hδ hν hν1
  let N' := N.filter fun y => ∃ x ∈ S, l2norm (x - y) ≤ 2 * ν
  have hN' : (N'.card : ℝ) ≤ (n.choose ⌊δ * n⌋₊ : ℝ) * (5 / ν) ^ ⌊δ * n⌋₊ :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans hNc
  have hlaw := isLaw_bernMat hp0 hp1 (Fin m) (Fin n)
  have hincl : ∀ M : Fin m → Fin n → Bool, (∃ x ∈ S, signAction M x = 0) →
      ¬CenteredNormEvent p K M ∨ ∃ y ∈ N', ∃ l ∈ shiftGrid n, ApproxEvent A ε K ν y ((l : ℝ) * ν) M := by
    rintro M ⟨x, hx, hx0⟩
    by_cases hM : CenteredNormEvent p K M
    · obtain ⟨y, hy, hxy⟩ := hNnet x (hS hx)
      obtain ⟨l, hl, happrox⟩ := kernel_near_approx hp0 hp1 hK hν hε.le hgeom M hM x y hx0 hxy
      exact Or.inr ⟨y, mem_filter.mpr ⟨hy, x, hx, hxy⟩, l, hl, happrox⟩
    · exact Or.inl hM
  have hpoint : ∀ y ∈ N', ∀ l : ℤ,
      prob (bernMat p (Fin m) (Fin n)) (ApproxEvent A ε K ν y ((l : ℝ) * ν)) ≤ tensorBase ε ρ ^ m := by
    intro y hy l
    obtain ⟨x, hx, hxy⟩ := (mem_filter.mp hy).2
    exact approxEvent_prob_le hp0 hp1 hA hε hε1 (by linarith) hν hρ y (hsmall x hx y hxy) _
  have hgrid : ((shiftGrid n).card : ℝ) = 4 * (n : ℝ) + 3 := by rw [shiftGrid_card]; norm_num
  have hunion : prob (bernMat p (Fin m) (Fin n))
      (fun M => ∃ y ∈ N', ∃ l ∈ shiftGrid n, ApproxEvent A ε K ν y ((l : ℝ) * ν) M) ≤
        (4 * (n : ℝ) + 3) * ((n.choose ⌊δ * n⌋₊ : ℝ) * (5 / ν) ^ ⌊δ * n⌋₊) * tensorBase ε ρ ^ m := by
    calc prob (bernMat p (Fin m) (Fin n))
          (fun M => ∃ y ∈ N', ∃ l ∈ shiftGrid n, ApproxEvent A ε K ν y ((l : ℝ) * ν) M)
        ≤ ∑ y ∈ N', prob (bernMat p (Fin m) (Fin n))
          (fun M => ∃ l ∈ shiftGrid n, ApproxEvent A ε K ν y ((l : ℝ) * ν) M) := prob_exists_le hlaw.nonneg _ _
      _ ≤ ∑ _y ∈ N', (4 * (n : ℝ) + 3) * tensorBase ε ρ ^ m := by
        apply sum_le_sum
        intro y hy
        calc prob (bernMat p (Fin m) (Fin n))
              (fun M => ∃ l ∈ shiftGrid n, ApproxEvent A ε K ν y ((l : ℝ) * ν) M)
            ≤ ∑ l ∈ shiftGrid n, prob (bernMat p (Fin m) (Fin n))
                (ApproxEvent A ε K ν y ((l : ℝ) * ν)) := prob_exists_le hlaw.nonneg _ _
          _ ≤ ∑ _l ∈ shiftGrid n, tensorBase ε ρ ^ m := sum_le_sum fun l _ => hpoint y hy l
          _ = _ := by rw [sum_const, nsmul_eq_mul, hgrid]
      _ = (N'.card : ℝ) * ((4 * (n : ℝ) + 3) * tensorBase ε ρ ^ m) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((n.choose ⌊δ * n⌋₊ : ℝ) * (5 / ν) ^ ⌊δ * n⌋₊) *
          ((4 * (n : ℝ) + 3) * tensorBase ε ρ ^ m) :=
            mul_le_mul_of_nonneg_right hN' (by positivity [tensorBase_nonneg hε hρ.le])
      _ = _ := by ring
  exact (prob_mono hlaw.nonneg hincl).trans
    ((prob_or_le hlaw.nonneg _ _).trans (add_le_add (le_refl _) hunion))

end

end NearFair.RefinedCompressible
