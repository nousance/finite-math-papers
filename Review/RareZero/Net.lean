module

public import Review.RareZero.Matrix
public import Review.RareZero.NetGeometry
public import Review.RareZero.Rounding.Ternary
public import Review.Tikhomirov.TheoremA.Deterministic

@[expose] public section

/-! # The actual ternary rounded net at one threshold level -/

namespace RareZero

open Finset Tikhomirov Tikhomirov.TheoremA

noncomputable section

def permTernaryVec {ι : Type*} (σ : Equiv.Perm ι) :
    (ι → Option Bool) ≃ (ι → Option Bool) where
  toFun v := fun i => v (σ i)
  invFun v := fun i => v (σ.symm i)
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp

theorem prob_ternaryVec_perm (ρ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (E : (ι → Option Bool) → Prop) :
    prob (ternaryVec ρ ι) (fun v => E fun i => v (σ i)) = prob (ternaryVec ρ ι) E := by
  apply Reduction.prob_comp_equiv (permTernaryVec σ)
  intro v
  unfold ternaryVec piW permTernaryVec
  exact Equiv.prod_comp σ (fun i => ternary ρ (v i))

theorem ternarySum_perm {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (x : ι → ℝ) (v : ι → Option Bool) :
    ternarySum (fun i => x (σ i)) (fun i => v (σ i)) = ternarySum x v := by
  unfold ternarySum
  exact Equiv.sum_comp σ (fun i => ternaryValue (v i) * x i)

theorem ternaryLevy_perm (ρ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (x : ι → ℝ) (t : ℝ) :
    ternaryLevy ρ (fun i => x (σ i)) t = ternaryLevy ρ x t := by
  unfold ternaryLevy levy
  congr 1
  funext lam
  rw [← prob_ternaryVec_perm ρ σ (fun v => |ternarySum (fun i => x (σ i)) v - lam| ≤ t)]
  exact prob_congr _ (fun v => by rw [ternarySum_perm])

def SmallBall (ρ κ : ℝ) {n : ℕ} (z : Fin n → ℝ) : Prop :=
  ∀ t : ℝ, Real.sqrt n ≤ t →
    prob (ternaryVec ρ (Fin n)) (fun v => |ternarySum z v| ≤ t) ≤ κ * t

open Classical in
def netD (ρ L₄ : ℝ) (n N : ℕ) (A : Fin n → Finset ℤ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset A).filter (fun y =>
    L₄ / N ≤ ternaryLevy ρ (fun i => (y i : ℝ)) (Real.sqrt n))

def LevelEvent (ρ L δ ν T : ℝ) {m n : ℕ} (M : Fin m → Fin n → Option Bool) : Prop :=
  ∃ x ∈ Incomp n δ ν, (ternaryRealMat M).mulVec x = 0 ∧
    T / 2 ≤ ternaryThreshold ρ x L ∧ ternaryThreshold ρ x L ≤ T

def GoodPair (ρ κ R : ℝ) {m n : ℕ} (σ : Equiv.Perm (Fin n))
    (y : Fin n → ℤ) (M : Fin m → Fin n → Option Bool) : Prop :=
  SmallBall ρ κ (zvec σ y) ∧ l2norm ((ternaryRealMat M).mulVec (zvec σ y)) ≤ R

/-- Every kernel vector at a level produces an actual net point. -/
theorem exists_goodPair {ρ L δ ν T L₄ K : ℝ} {m n : ℕ}
    (hn : 2 ≤ n) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hL : 1 ≤ L)
    (hδn : 1 / (n : ℝ) ≤ δ) (hδ1 : δ ≤ 1 / 2) (hν : 0 < ν)
    (hT : 0 < T) (hT2 : T ≤ ν / 2) (hK : 0 ≤ K)
    (hL₄ : 6 * L₄ ≤ (1 / 8 : ℝ) * L * ν)
    (M : Fin m → Fin n → Option Bool)
    (hnorm : ∀ z, l2norm ((ternaryRealMat M).mulVec z) ≤ K * Real.sqrt n * l2norm z)
    (hlevel : LevelEvent ρ L δ ν T M) :
    ∃ σ ∈ Lattice5.sortPerms n,
      ∃ y ∈ netD ρ L₄ n (⌊ν / T⌋₊ - 1) (boxA n δ ν T),
        GoodPair ρ (20 * L * T / Real.sqrt n) (K * n) σ y M := by
  obtain ⟨x, hx, hker, hTl, hTu⟩ := hlevel
  obtain ⟨Y, hclose, hsmall, hlev⟩ := ternary_scaledVector_exists hρ0 hρ1 (by omega) hL x
  obtain ⟨σ, hσ, hmem⟩ := rounded_box_permutation hn hδn hδ1 hν hT hx hTl hTu hclose
  have hz : zvec σ (fun i => Y (σ i)) = fun i => (Y i : ℝ) := by
    funext i
    simp only [zvec, Equiv.apply_symm_apply]
  refine ⟨σ, hσ, fun i => Y (σ i), ?_, ?_⟩
  · unfold netD
    rw [mem_filter, Fintype.mem_piFinset]
    refine ⟨hmem, ?_⟩
    rw [ternaryLevy_perm ρ σ (fun i => (Y i : ℝ))]
    obtain ⟨N, hN, hN1, -, -, -⟩ := Lattice5.floor_facts hT hT2
    have hhalf := Lattice5.half_threshold_ge hT hT2
    rw [hN] at hhalf ⊢
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
    have h1 : L₄ / N ≤ (1 / 8 : ℝ) * L * (ν / (6 * N)) := by
      rw [div_le_iff₀ hNp]
      have he : (1 / 8 : ℝ) * L * (ν / (6 * N)) * N = (1 / 8 : ℝ) * L * ν / 6 := by
        field_simp
      rw [he]
      linarith only [hL₄]
    have h2 := mul_le_mul_of_nonneg_left (hhalf.trans hTl)
      (show 0 ≤ (1 / 8 : ℝ) * L by positivity)
    exact h1.trans (h2.trans hlev)
  · unfold GoodPair
    rw [hz]
    constructor
    · intro t ht
      have ht0 : 0 ≤ t := (Real.sqrt_nonneg _).trans ht
      refine (hsmall t ht).trans ?_
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hTu (show 0 ≤ 20 * L by positivity)) ht0
      have hdiv := div_le_div_of_nonneg_right hmul (Real.sqrt_nonneg (n : ℝ))
      convert hdiv using 1; ring
    · exact FiniteMath.RareZero.rounded_kernel_norm_le (ternaryRealMat M)
        (x := x) (y := fun i => (Y i : ℝ))
        (a := Real.sqrt n / ternaryThreshold ρ x L) hK
        (fun i => by rw [abs_sub_comm]; exact hclose i) hnorm hker

end
end RareZero
