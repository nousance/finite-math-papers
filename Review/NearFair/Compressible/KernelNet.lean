module

public import Review.NearFair.Compressible.SparseNet
public import Review.Tikhomirov.Tensorization
public import Review.Tikhomirov.Compressible.SpectralNorm

@[expose] public section

/-!
# From kernel vectors to a finite collection of small-ball events

The tensorization parameter is `1/50`. This replaces the explicit choice of
exceptional rows by the already proved tensorization theorem. The scalar shift
is rounded to a grid with at most `4n+3` points; no bound on an unconditioned
random shift is used in the probability estimate.
-/

namespace NearFair.Compressible

open Finset Tikhomirov TailSmallBall

noncomputable section

def signAction {m n : ℕ} (M : Fin m → Fin n → Bool) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun i => signSum x (M i)

def centeredAction {m n : ℕ} (p : ℝ) (M : Fin m → Fin n → Bool) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun i => signSum x (M i) - (2 * p - 1) * ∑ j, x j

def CenteredNormEvent {m n : ℕ} (p K : ℝ) (M : Fin m → Fin n → Bool) : Prop :=
  ∀ x : Fin n → ℝ, l2norm (centeredAction p M x) ≤ K * Real.sqrt (m : ℝ) * l2norm x

def shiftGrid (n : ℕ) : Finset ℤ := Icc (-(2 * (n : ℤ) + 1)) (2 * n + 1)

def ApproxEvent {m n : ℕ} (K ν : ℝ) (y : Fin n → ℝ) (a : ℝ)
    (M : Fin m → Fin n → Bool) : Prop :=
  l2norm (fun i => signSum y (M i) - a) ≤ 22 * K * ν * Real.sqrt ((1 / 50 : ℝ) * m)

theorem signAction_sub {m n : ℕ} (M : Fin m → Fin n → Bool) (x y : Fin n → ℝ) :
    signAction M (x - y) = signAction M x - signAction M y := by
  funext i
  simp [signAction, signSum, mul_sub, sum_sub_distrib]

theorem shiftGrid_card (n : ℕ) : (shiftGrid n).card = 4 * n + 3 := by
  rw [shiftGrid, Int.card_Icc]
  omega

theorem abs_sum_le_card_mul_l2norm {n : ℕ} (x : Fin n → ℝ) :
    |∑ i, x i| ≤ n * l2norm x := by
  calc |∑ i, x i| ≤ ∑ i, |x i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, l2norm x := sum_le_sum fun i _ => abs_coord_le_l2norm x i
    _ = n * l2norm x := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem exists_shiftGrid {n : ℕ} {ν s : ℝ} (hν : 0 < ν) (hs : |s| ≤ 2 * ν * n) :
    ∃ l ∈ shiftGrid n, |s - (l : ℝ) * ν| ≤ ν := by
  let l : ℤ := ⌊s / ν⌋
  have hl := Int.floor_le (s / ν)
  have hu := Int.lt_floor_add_one (s / ν)
  have hl' : (l : ℝ) * ν ≤ s := (le_div_iff₀ hν).mp hl
  have hu' : s < ((l : ℝ) + 1) * ν := (div_lt_iff₀ hν).mp hu
  have hs' := abs_le.mp hs
  have hcastlo : -((2 * (n : ℤ) + 1) : ℝ) ≤ (l : ℝ) := by
    push_cast
    nlinarith
  have hcasthi : (l : ℝ) ≤ ((2 * (n : ℤ) + 1) : ℝ) := by
    push_cast
    nlinarith
  refine ⟨l, mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · exact_mod_cast hcastlo
  · exact_mod_cast hcasthi
  · apply abs_le.mpr
    constructor <;> linarith

theorem kernel_near_approx {p K ν : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hK : 1 ≤ K) (hν : 0 < ν) {m n : ℕ} (M : Fin m → Fin n → Bool)
    (hM : CenteredNormEvent p K M) (x y : Fin n → ℝ)
    (hx : signAction M x = 0) (hd : l2norm (x - y) ≤ 2 * ν) :
    ∃ l ∈ shiftGrid n, ApproxEvent K ν y ((l : ℝ) * ν) M := by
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
  have hbound : l2norm (fun i => signSum y (M i) - (l : ℝ) * ν) ≤
      3 * K * ν * Real.sqrt (m : ℝ) := by
    rw [heq]
    have hnorm := Tikhomirov.Compressible.l2norm_add_le (centeredAction p M d)
      (fun _ : Fin m => s - (l : ℝ) * ν)
    rw [Tikhomirov.Compressible.l2norm_const] at hnorm
    have hshift := mul_le_mul_of_nonneg_right hls (Real.sqrt_nonneg (m : ℝ))
    have hνs : 0 ≤ ν * Real.sqrt (m : ℝ) := mul_nonneg hν.le (Real.sqrt_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right hK hνs]
  have hroot : 3 * Real.sqrt (m : ℝ) ≤ 22 * Real.sqrt ((1 / 50 : ℝ) * m) := by
    have h1 := Real.sq_sqrt (Nat.cast_nonneg m)
    have h2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (1 / 50 : ℝ) * m)
    nlinarith [Real.sqrt_nonneg (m : ℝ), Real.sqrt_nonneg ((1 / 50 : ℝ) * m)]
  have ht := mul_le_mul_of_nonneg_left hroot (mul_nonneg (by linarith : (0 : ℝ) ≤ K) hν.le)
  dsimp [ApproxEvent]
  nlinarith

theorem approxEvent_prob_le {p K ν ρ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hK : 0 < K) (hν : 0 < ν) (hρ : 0 < ρ) {m n : ℕ}
    (y : Fin n → ℝ) (hy : signLevy p y (22 * K * ν) ≤ ρ) (a : ℝ) :
    prob (bernMat p (Fin m) (Fin n)) (ApproxEvent K ν y a) ≤
      (Real.exp 1 / (1 / 50 : ℝ)) ^ ((1 / 50 : ℝ) * m) *
        ρ ^ ((m : ℝ) - (1 / 50 : ℝ) * m) := by
  exact tensorization_two_holds m (fun _ => Fin n → Bool) (fun _ => bernVec p (Fin n))
    (fun _ => isLaw_bernVec hp0 hp1 _) (fun _ v => signSum y v - a) (22 * K * ν) ρ
    (by positivity) hρ (fun _ => (prob_le_levy _ _ _ a).trans hy)
    (1 / 50) (by norm_num) (by norm_num)

def tensorBase (ρ : ℝ) : ℝ :=
  (Real.exp 1 / (1 / 50 : ℝ)) ^ (1 / 50 : ℝ) * ρ ^ (49 / 50 : ℝ)

theorem tensorBase_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ tensorBase ρ := by
  unfold tensorBase
  positivity

theorem approxEvent_prob_le_pow {p K ν ρ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hK : 0 < K) (hν : 0 < ν) (hρ : 0 < ρ) {m n : ℕ}
    (y : Fin n → ℝ) (hy : signLevy p y (22 * K * ν) ≤ ρ) (a : ℝ) :
    prob (bernMat p (Fin m) (Fin n)) (ApproxEvent K ν y a) ≤ tensorBase ρ ^ m := by
  have h := approxEvent_prob_le (m := m) hp0 hp1 hK hν hρ y hy a
  have he : (m : ℝ) - (1 / 50 : ℝ) * m = (49 / 50 : ℝ) * m := by ring
  rw [he, Real.rpow_mul_natCast (by positivity), Real.rpow_mul_natCast hρ.le, ← mul_pow] at h
  exact h

/-- Exact finite-size union bound for any selected class of compressible
vectors. The only class-specific input is the point estimate already proved
for classes I/II and for all unit vectors in `NetPoint.lean`. -/
theorem kernel_subset_prob_le {p K ν ρ δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hK : 1 ≤ K) (hν : 0 < ν) (hν1 : ν ≤ 1) (hρ : 0 < ρ) (hδ : δ ≤ 1)
    {m n : ℕ} (S : Set (Fin n → ℝ)) (hS : S ⊆ Comp n δ ν)
    (hsmall : ∀ x ∈ S, ∀ y : Fin n → ℝ, l2norm (x - y) ≤ 2 * ν →
      signLevy p y (22 * K * ν) ≤ ρ) :
    prob (bernMat p (Fin m) (Fin n)) (fun M => ∃ x ∈ S, signAction M x = 0) ≤
      prob (bernMat p (Fin m) (Fin n)) (fun M => ¬CenteredNormEvent p K M) +
        (4 * (n : ℝ) + 3) * ((n.choose ⌊δ * n⌋₊ : ℝ) * (5 / ν) ^ ⌊δ * n⌋₊) * tensorBase ρ ^ m := by
  classical
  obtain ⟨N, hNc, hNnet⟩ := exists_compressible_approximating_net (n := n) hδ hν hν1
  let N' := N.filter fun y => ∃ x ∈ S, l2norm (x - y) ≤ 2 * ν
  have hN' : (N'.card : ℝ) ≤ (n.choose ⌊δ * n⌋₊ : ℝ) * (5 / ν) ^ ⌊δ * n⌋₊ :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans hNc
  have hlaw := isLaw_bernMat hp0 hp1 (Fin m) (Fin n)
  have hincl : ∀ M : Fin m → Fin n → Bool, (∃ x ∈ S, signAction M x = 0) →
      ¬CenteredNormEvent p K M ∨ ∃ y ∈ N', ∃ l ∈ shiftGrid n, ApproxEvent K ν y ((l : ℝ) * ν) M := by
    rintro M ⟨x, hx, hx0⟩
    by_cases hM : CenteredNormEvent p K M
    · obtain ⟨y, hy, hxy⟩ := hNnet x (hS hx)
      obtain ⟨l, hl, happrox⟩ := kernel_near_approx hp0 hp1 hK hν M hM x y hx0 hxy
      exact Or.inr ⟨y, mem_filter.mpr ⟨hy, x, hx, hxy⟩, l, hl, happrox⟩
    · exact Or.inl hM
  have hpoint : ∀ y ∈ N', ∀ l : ℤ,
      prob (bernMat p (Fin m) (Fin n)) (ApproxEvent K ν y ((l : ℝ) * ν)) ≤ tensorBase ρ ^ m := by
    intro y hy l
    obtain ⟨x, hx, hxy⟩ := (mem_filter.mp hy).2
    exact approxEvent_prob_le_pow hp0 hp1 (by linarith) hν hρ y (hsmall x hx y hxy) _
  have hgrid : ((shiftGrid n).card : ℝ) = 4 * (n : ℝ) + 3 := by
    rw [shiftGrid_card]
    norm_num
  have hunion : prob (bernMat p (Fin m) (Fin n))
      (fun M => ∃ y ∈ N', ∃ l ∈ shiftGrid n, ApproxEvent K ν y ((l : ℝ) * ν) M) ≤
        (4 * (n : ℝ) + 3) * ((n.choose ⌊δ * n⌋₊ : ℝ) * (5 / ν) ^ ⌊δ * n⌋₊) * tensorBase ρ ^ m := by
    calc prob (bernMat p (Fin m) (Fin n))
          (fun M => ∃ y ∈ N', ∃ l ∈ shiftGrid n, ApproxEvent K ν y ((l : ℝ) * ν) M)
        ≤ ∑ y ∈ N', prob (bernMat p (Fin m) (Fin n))
          (fun M => ∃ l ∈ shiftGrid n, ApproxEvent K ν y ((l : ℝ) * ν) M) :=
            prob_exists_le hlaw.nonneg _ _
      _ ≤ ∑ _y ∈ N', (4 * (n : ℝ) + 3) * tensorBase ρ ^ m := by
        apply sum_le_sum
        intro y hy
        calc prob (bernMat p (Fin m) (Fin n))
              (fun M => ∃ l ∈ shiftGrid n, ApproxEvent K ν y ((l : ℝ) * ν) M)
            ≤ ∑ l ∈ shiftGrid n, prob (bernMat p (Fin m) (Fin n))
                (ApproxEvent K ν y ((l : ℝ) * ν)) := prob_exists_le hlaw.nonneg _ _
          _ ≤ ∑ _l ∈ shiftGrid n, tensorBase ρ ^ m := sum_le_sum fun l _ => hpoint y hy l
          _ = _ := by rw [sum_const, nsmul_eq_mul, hgrid]
      _ = (N'.card : ℝ) * ((4 * (n : ℝ) + 3) * tensorBase ρ ^ m) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((n.choose ⌊δ * n⌋₊ : ℝ) * (5 / ν) ^ ⌊δ * n⌋₊) *
          ((4 * (n : ℝ) + 3) * tensorBase ρ ^ m) :=
            mul_le_mul_of_nonneg_right hN' (by positivity [tensorBase_nonneg hρ.le])
      _ = _ := by ring
  exact (prob_mono hlaw.nonneg hincl).trans
    ((prob_or_le hlaw.nonneg _ _).trans (add_le_add (le_refl _) hunion))

theorem tensorBase_pow_fifty {ρ : ℝ} (hρ : 0 ≤ ρ) :
    tensorBase ρ ^ 50 = 50 * Real.exp 1 * ρ ^ 49 := by
  have hA : ((Real.exp 1 / (1 / 50 : ℝ)) ^ (1 / 50 : ℝ)) ^ (50 : ℕ) =
      Real.exp 1 / (1 / 50 : ℝ) := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hB : (ρ ^ (49 / 50 : ℝ)) ^ (50 : ℕ) = ρ ^ (49 : ℕ) := by
    rw [← Real.rpow_mul_natCast hρ]
    norm_num
  rw [tensorBase, mul_pow, hA, hB]
  ring

theorem tensorBase_class_le : tensorBase ((483 : ℝ) / 1250) ≤ (109 : ℝ) / 250 := by
  apply le_of_pow_le_pow_left₀ (by decide : (50 : ℕ) ≠ 0) (by norm_num)
  rw [tensorBase_pow_fifty (by norm_num)]
  have h := Real.exp_one_lt_three.le
  have hmul := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 50 * ((483 : ℝ) / 1250) ^ 49)
  norm_num at hmul ⊢
  nlinarith

theorem tensorBase_coarse_le : tensorBase ((101 : ℝ) / 200) ≤ (283 : ℝ) / 500 := by
  apply le_of_pow_le_pow_left₀ (by decide : (50 : ℕ) ≠ 0) (by norm_num)
  rw [tensorBase_pow_fifty (by norm_num)]
  have h := Real.exp_one_lt_three.le
  have hmul := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 50 * ((101 : ℝ) / 200) ^ 49)
  norm_num at hmul ⊢
  nlinarith

end

end NearFair.Compressible
