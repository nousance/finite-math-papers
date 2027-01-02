module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Span.Defs
public import Review.ExpansionSecondProof.ExtraText
public import Review.ExpansionSecondProof.MeanWindow

@[expose] public section

/-!
# The mean number of sign vectors in the span of n − 1 random rows

The corollary on the mean in The second term in the singularity probability of a random sign
matrix. The sample has r = n − 1 rows of length n. The entries are independent with values 0, +1
and −1 of masses ρ, (1−ρ)(1/2+δ) and (1−ρ)(1/2−δ), or independent fair signs.
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionVertexMean

open Filter Finset Topology Asymptotics
open scoped Classical

variable {n r : ℕ}

/-- The base ν. -/
def nu : ℝ := 3/4 * Real.exp (-(1/10^12))

/-- The base ν is below 3/4. -/
theorem nu_lt : 0 < nu ∧ nu < 3/4 := by
  have := FiniteMath.SecondTerm.nu_gt
  exact ⟨lt_trans (by norm_num) (show 0.74 < nu from this), FiniteMath.SecondTerm.nu_lt⟩

/-- The number S of all sign vectors in the real span of the rows. A true bit denotes +1. -/
def vertices (A : Fin r → Fin n → ℤ) : ℕ :=
  (univ.filter fun b : Fin n → Bool =>
    (fun j => if b j then (1:ℝ) else -1) ∈
      Submodule.span ℝ (Set.range fun i j => (A i j : ℝ))).card

/-! ## Varying laws -/

/-- The values of the three letters. -/
def letter : Fin 3 → ℤ := ![0, 1, -1]

/-- The masses of the three letters. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

/-- The mean of a function of r independent rows of length n. -/
def mean (r n : ℕ) (ρ δ : ℝ) (f : (Fin r → Fin n → ℤ) → ℕ) : ℝ :=
  ∑ X : Fin r → Fin n → Fin 3, (f fun i j => letter (X i j)) * ∏ i, ∏ j, entry ρ δ (X i j)

/-- The probability that a signed sum of k independent copies, j of them with a minus sign,
vanishes. This is p_j for k = 2 and w_j for k = 4. -/
def vanish (ρ δ : ℝ) (k j : ℕ) : ℝ :=
  ∑ x : Fin k → Fin 3, if ∑ i : Fin k, (if (i : ℕ) < j then -1 else 1) * letter (x i) = 0 then
    ∏ i, entry ρ δ (x i) else 0

/-- The probability t_j that a signed sum of three independent copies, j of them with a minus
sign, is 1 or −1. -/
def success (ρ δ : ℝ) (j : ℕ) : ℝ :=
  ∑ x : Fin 3 → Fin 3, if |∑ i : Fin 3, (if (i : ℕ) < j then -1 else 1) * letter (x i)| = 1 then
    ∏ i, entry ρ δ (x i) else 0

/-- The expected number T_r of successful triples. -/
def tripleMean (ρ δ : ℝ) (r n : ℕ) : ℝ :=
  r.choose 3 * (success ρ δ 0 ^ n + 3 * success ρ δ 1 ^ n)

/-- The four terms of the mean. -/
def leading (ρ δ : ℝ) (r n : ℕ) : ℝ :=
  2 * r * (1-ρ)^n + 2 * tripleMean ρ δ r n +
    2^(n-1) * n.choose 2 * (vanish ρ δ 2 0 ^ r + vanish ρ δ 2 1 ^ r) +
    3/8 * 2^n * n.choose 4 * (vanish ρ δ 4 0 ^ r + 4 * vanish ρ δ 4 1 ^ r + 3 * vanish ρ δ 4 2 ^ r)

open FiniteMath.SecondTerm (law3 entry3 letter3 sg bv signs rows)
open FiniteMath.Verification.ExpansionSwitch (mass weight)

theorem sg_real (b : Bool) : (letter3 (sg b) : ℝ) = if b then (1:ℝ) else -1 := by
  rw [FiniteMath.SecondTerm.letter3_sg]; cases b <;> simp [bv]

theorem vertices_eq (X : Fin r → Fin n → Fin 3) : vertices (rows X) = (signs X).card := by
  refine card_bij (fun b _ j => sg (b j)) (fun b hb => ?_) (fun b _ b' _ h => ?_) fun y hy => ?_
  · refine mem_filter.mpr ⟨mem_univ _, fun j => (by decide : ∀ b, sg b ≠ 0) (b j), ?_⟩
    refine FiniteMath.SecondTerm.inSpan_mem.mpr ?_
    simp only [sg_real]
    exact (mem_filter.mp hb).2
  · funext j
    exact (by decide : Function.Injective sg) (congrFun h j)
  · obtain ⟨h₁, h₂⟩ := (mem_filter.mp hy).2
    have h₃ : (fun j => sg (decide (y j = 1))) = y := by
      funext j
      have := h₁ j
      revert this
      generalize y j = a
      revert a; decide
    refine ⟨fun j => decide (y j = 1), mem_filter.mpr ⟨mem_univ _, ?_⟩, h₃⟩
    have h₄ := FiniteMath.SecondTerm.inSpan_mem.mp h₂
    rw [← h₃] at h₄
    simp only [sg_real] at h₄
    exact h₄

theorem mean_eq (r n : ℕ) (ρ δ : ℝ) : mean r n ρ δ vertices =
    FiniteMath.SecondTerm.mean (weight fun _ : Fin r => weight fun _ : Fin n => entry3 ρ δ)
      (fun X => ((signs X).card : ℝ)) := by
  refine sum_congr rfl fun X _ => ?_
  dsimp only
  rw [mul_comm, ← vertices_eq]; rfl

theorem success_eq (ρ δ : ℝ) (j : ℕ) : success ρ δ j = FiniteMath.SecondTerm.tk ρ δ j :=
  FiniteMath.SecondTerm.sum_ite_eq_mass (weight fun _ : Fin 3 => entry3 ρ δ)
    fun x => |∑ i : Fin 3, (if (i : ℕ) < j then -1 else 1) * letter (x i)| = 1

theorem vanish_eq (ρ δ : ℝ) (k j : ℕ) : vanish ρ δ k j = FiniteMath.SecondTerm.vk ρ δ k j :=
  FiniteMath.SecondTerm.sum_ite_eq_mass (weight fun _ : Fin k => entry3 ρ δ)
    fun x => ∑ i : Fin k, (if (i : ℕ) < j then -1 else 1) * letter (x i) = 0

theorem leading_eq (ρ δ : ℝ) (m : ℕ) : leading ρ δ m (m+1) = FiniteMath.SecondTerm.colMean ρ δ m +
    (2 * m * (1-ρ)^(m+1) + 2 * FiniteMath.SecondTerm.tripleMean ρ δ m (m+1)) := by
  unfold leading tripleMean FiniteMath.SecondTerm.colMean FiniteMath.SecondTerm.tripleMean
  simp only [success_eq, vanish_eq, Nat.add_sub_cancel]
  ring

theorem window (T : ℝ) : ∃ w > 0, ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ w →
    (n:ℝ) * δ^2 ≤ T → |mean (n-1) n ρ δ vertices - leading ρ δ (n-1) n| ≤ 8 * nu^n := by
  obtain ⟨w, hw, h⟩ := FiniteMath.SecondTerm.mean_window T
  refine ⟨w, hw, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n h hn ρ δ h₁ h₂ h₃ h₄
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  rw [Nat.add_sub_cancel, mean_eq, leading_eq]
  exact h ρ δ h₁ h₂ h₃ h₄ m rfl

theorem big_of_le {f : ℕ → ℝ} (h : ∀ᶠ n : ℕ in atTop, |f n| ≤ 8 * nu^n) :
    f =O[atTop] fun n => nu^n := by
  refine IsBigO.of_bound 8 ?_
  filter_upwards [h] with n h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg nu_lt.1.le n)]
  exact h

/-- The mean of S for r = n − 1. -/
theorem vertex_mean {ρ δ : ℕ → ℝ} {T : ℝ} (hρ₀ : ∀ n, 0 ≤ ρ n) (hρ₁ : ∀ n, ρ n ≤ 1)
    (hδ₁ : ∀ n, |δ n| ≤ 1/2) (hρ : Tendsto ρ atTop (𝓝 0))
    (hδ : ∀ n : ℕ, (n : ℝ) * δ n ^ 2 ≤ T) :
    (fun n : ℕ => mean (n-1) n (ρ n) (δ n) vertices - leading (ρ n) (δ n) (n-1) n)
      =O[atTop] fun n => nu^n := by
  have _ := hρ₁
  have _ := hδ₁
  obtain ⟨w, hw, h⟩ := window T
  refine big_of_le ?_
  filter_upwards [h, FiniteMath.SecondTerm.eventually_window hρ hδ hw] with n h hn
  exact h (ρ n) (δ n) (hρ₀ n) hn.1 hn.2 (hδ n)

/-! ## Fair signs -/

/-- The mean of a function of r independent uniform sign vectors. -/
def fairMean (r n : ℕ) (f : (Fin r → Fin n → ℤ) → ℕ) : ℝ :=
  (∑ x : Fin r → Fin n → Bool, (f fun i j => if x i j then 1 else -1 : ℝ)) / 2^(r*n)

theorem fair_eq (r n : ℕ) : fairMean r n vertices = mean r n 0 0 vertices := by
  have h (x : Fin r → Fin n → Bool) : (fun i j => if x i j then (1:ℤ) else -1) =
      rows fun i j => sg (x i j) := by
    funext i j
    exact (FiniteMath.SecondTerm.letter3_sg (x i j)).symm
  rw [mean_eq]
  unfold fairMean FiniteMath.SecondTerm.mean
  simp only [h, vertices_eq]
  let e (x : Fin r → Fin n → Bool) (i : Fin r) (j : Fin n) : Fin 3 := sg (x i j)
  have he : Function.Injective e := fun x y hxy => by
    funext i j
    exact (by decide : Function.Injective sg) (congrFun (congrFun hxy i) j)
  have hw (x) : weight (fun _ : Fin r => weight fun _ : Fin n => entry3 0 0) (e x) =
      (1/2)^(r*n) := by
    unfold weight
    have : ∀ i j, entry3 0 0 (e x i j) = 1/2 := by
      intro i j
      simp only [e]
      cases x i j <;> simp [sg, entry3]
    simp only [this, prod_const, card_univ, Fintype.card_fin]
    rw [← pow_mul, mul_comm]
  have h₁ : ∑ X ∈ univ.image e, weight (fun _ : Fin r => weight fun _ : Fin n => entry3 0 0) X *
      ((signs X).card : ℝ) = ∑ X, weight (fun _ : Fin r => weight fun _ : Fin n => entry3 0 0) X *
      ((signs X).card : ℝ) := by
    refine sum_subset (subset_univ _) fun X _ hX => ?_
    have : ∃ i j, X i j = 0 := by
      by_contra! h
      refine hX (mem_image.mpr ⟨fun i j => decide (X i j = 1), mem_univ _, ?_⟩)
      funext i j
      have := h i j
      simp only [e]
      revert this
      generalize X i j = a
      revert a; decide
    obtain ⟨i, j, hij⟩ := this
    have h0 : weight (fun _ : Fin r => weight fun _ : Fin n => entry3 0 0) X = 0 := by
      unfold weight
      exact prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) (by rw [hij]; simp [entry3]))
    rw [h0, zero_mul]
  rw [← h₁, sum_image fun a _ b _ h => he h]
  simp only [hw]
  rw [← mul_sum, one_div, inv_pow, div_eq_inv_mul]

/-- The mean of S for fair signs and r = n − 1. -/
theorem fair_vertex_mean :
    (fun n : ℕ => fairMean (n-1) n vertices -
        (((n:ℝ)-1) * (n+2) + 8 * ((n-1).choose 3 + n.choose 4) * (3/4)^n))
      =O[atTop] fun n => nu^n := by
  obtain ⟨w, hw, h⟩ := window 0
  refine big_of_le ?_
  filter_upwards [h, eventually_ge_atTop 1] with n h hn
  have h := h 0 0 le_rfl hw.le (by rw [abs_zero]; exact hw.le) (by simp)
  rw [fair_eq]
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  rw [Nat.add_sub_cancel] at h ⊢
  refine (le_of_eq ?_).trans h
  rw [leading_eq, FiniteMath.SecondTerm.colMean_fair, FiniteMath.SecondTerm.tripleMean_fair]
  congr 2
  push_cast
  ring

end FiniteMath.Verification.ExpansionVertexMean
end
