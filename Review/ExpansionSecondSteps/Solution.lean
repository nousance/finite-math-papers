module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Review.ExpansionSecondProof.MeanWindow
public import Review.ExpansionExtraVertices.Solution

@[expose] public section

/-!
# Three assertions inside the proofs

From The second term in the singularity probability of a random sign matrix: squares of rank at
most n − 2 have upper base at most 1/4, the part of the mean number of sign vectors in the span
that comes from dependent rows has upper base at most 1/2, and the error in Theorem "extra
vertices" is exponentially small relative to the expected number of successful triples.
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionSecondSteps

open Filter Finset Topology
open scoped Classical

variable {n r : ℕ}

/-- The values of the three letters. -/
def letter : Fin 3 → ℤ := ![0, 1, -1]

/-- The masses of the three letters. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

/-- The rank over the real numbers. -/
def realRank (A : Fin r → Fin n → ℤ) : ℕ :=
  (Matrix.of fun i j => (A i j : ℝ) : Matrix (Fin r) (Fin n) ℝ).rank

/-- The number of all sign vectors in the real span of the rows. A true bit denotes +1. -/
def vertices (A : Fin r → Fin n → ℤ) : ℕ :=
  (univ.filter fun b : Fin n → Bool =>
    (fun j => if b j then (1:ℝ) else -1) ∈
      Submodule.span ℝ (Set.range fun i j => (A i j : ℝ))).card

/-- The probability of an event for r independent rows of length n. -/
def probability (r n : ℕ) (ρ δ : ℝ) (E : (Fin r → Fin n → ℤ) → Prop) : ℝ :=
  ∑ X : Fin r → Fin n → Fin 3, if E (fun i j => letter (X i j)) then
    ∏ i, ∏ j, entry ρ δ (X i j) else 0

/-- The mean of a function of r independent rows of length n. -/
def mean (r n : ℕ) (ρ δ : ℝ) (f : (Fin r → Fin n → ℤ) → ℕ) : ℝ :=
  ∑ X : Fin r → Fin n → Fin 3, (f fun i j => letter (X i j)) * ∏ i, ∏ j, entry ρ δ (X i j)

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

theorem mean_ofNat (r n : ℕ) (ρ δ : ℝ) (f : (Fin r → Fin n → ℤ) → ℕ) : mean r n ρ δ f =
    FiniteMath.SecondTerm.mean (weight fun _ : Fin r => weight fun _ : Fin n => entry3 ρ δ)
      (fun X => (f (rows X) : ℝ)) :=
  sum_congr rfl fun X _ => by rw [mul_comm]; rfl

theorem rank_eq (X : Fin r → Fin n → Fin 3) : realRank (rows X) = FiniteMath.SecondTerm.rk X := rfl

/-- Rank at most n − 2 in a square, for every base c above 1/4. -/
theorem corank_two {ρ δ : ℕ → ℝ} {T : ℝ} (hρ₀ : ∀ n, 0 ≤ ρ n) (hρ : Tendsto ρ atTop (𝓝 0))
    (hδ : ∀ n : ℕ, (n : ℝ) * δ n ^ 2 ≤ T) {c : ℝ} (hc : 1/4 < c) :
    ∀ᶠ n : ℕ in atTop, probability n n (ρ n) (δ n) (fun A => realRank A + 2 ≤ n) ≤ c^n := by
  obtain ⟨w, hw, h⟩ := FiniteMath.SecondTerm.low_rank T hc
  filter_upwards [h, FiniteMath.SecondTerm.eventually_window hρ hδ hw] with n h hn
  exact h (ρ n) (δ n) (hρ₀ n) hn.1 hn.2 (hδ n)

/-- The part of the mean from n − 1 dependent rows, for every base c above 1/2. -/
theorem deficient_mean {ρ δ : ℕ → ℝ} {T : ℝ} (hρ₀ : ∀ n, 0 ≤ ρ n) (hρ : Tendsto ρ atTop (𝓝 0))
    (hδ : ∀ n : ℕ, (n : ℝ) * δ n ^ 2 ≤ T) {c : ℝ} (hc : 1/2 < c) :
    ∀ᶠ n : ℕ in atTop, mean (n-1) n (ρ n) (δ n)
      (fun A => if realRank A < n-1 then vertices A else 0) ≤ c^n := by
  -- a base above 1/4 and a window for the signs whose quotient is below c
  obtain ⟨w₀, hw₀, hw₁, hw₂⟩ : ∃ w₀ > 0, w₀ ≤ 1/1000 ∧ 1/4 < (1/2 - 2*w₀) * c := by
    refine ⟨min (1/1000) ((c - 1/2) / (8*c)), lt_min (by norm_num) (by
      apply div_pos <;> linarith), min_le_left _ _, ?_⟩
    have h : min (1/1000) ((c - 1/2) / (8*c)) * (8*c) ≤ c - 1/2 := by
      rw [← le_div_iff₀ (by linarith)]; exact min_le_right _ _
    nlinarith
  obtain ⟨w, hw, h⟩ := FiniteMath.SecondTerm.low_rank T hw₂
  filter_upwards [h, FiniteMath.SecondTerm.eventually_window hρ hδ (lt_min hw hw₀),
    eventually_ge_atTop 1] with n h hn hn1
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  have hW : FiniteMath.SecondTerm.Win w₀ (ρ (m+1)) (δ (m+1)) :=
    ⟨hρ₀ _, hn.1.trans (min_le_right _ _), hn.2.trans (min_le_right _ _)⟩
  have h₁ := (FiniteMath.SecondTerm.mean_low (m := m) hW hw₁).trans
    (h _ _ (hρ₀ _) (hn.1.trans (min_le_left _ _)) (hn.2.trans (min_le_left _ _)) (hδ _))
  have hlo : 0 < 1/2 - 2*w₀ := by linarith
  have hc₀ : 0 < c := by linarith
  have h₂ := FiniteMath.SecondTerm.cancel_pow (C := 1) hlo (by positivity) le_rfl zero_le_one
    (h₁.trans_eq (one_mul _).symm)
  rw [one_mul] at h₂
  refine le_trans (le_of_eq ?_) h₂
  rw [Nat.add_sub_cancel, mean_ofNat]
  refine sum_congr rfl fun X _ => ?_
  dsimp only
  congr 2
  rw [rank_eq, vertices_eq]
  by_cases hX : FiniteMath.SecondTerm.rk X < m
  · rw [ite_eq_left hX]
    congr 1
    ext y
    simp only [signs, FiniteMath.SecondTerm.Low, mem_filter, mem_univ, true_and, hX]
  · rw [ite_eq_right hX]
    symm
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun y _ hy => hX hy.1

/-- An extra vertex: a sign vector in the real span of the rows that differs from every row and
its negative. -/
def Extra (A : Fin r → Fin n → ℤ) (v : Fin n → ℤ) : Prop :=
  (∀ j, v j = 1 ∨ v j = -1) ∧
    (fun j => (v j : ℝ)) ∈ Submodule.span ℝ (Set.range fun i j => (A i j : ℝ)) ∧
    ∀ i, v ≠ A i ∧ v ≠ -A i

/-- The probability of an event for r independent uniform sign vectors. -/
def fair (r n : ℕ) (E : (Fin r → Fin n → ℤ) → Prop) : ℝ :=
  ((univ.filter fun x : Fin r → Fin n → Bool =>
    E fun i j => if x i j then 1 else -1).card : ℝ) / 2^(r*n)

/-- The relative error for fair signs, uniformly in 3 ≤ r < n. -/
theorem extra_relative : ∃ C ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ r, 3 ≤ r → r < n →
    |fair r n (fun A => ∃ v, Extra A v) - 4 * r.choose 3 * (3/4)^n| ≤
      C * ε^n * (4 * r.choose 3 * (3/4)^n) := by
  obtain ⟨C, h⟩ := FiniteMath.Verification.ExpansionExtraVertices.extra_vertices
  refine ⟨|C|, Real.exp (-(1/10^12)), Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num), ?_⟩
  filter_upwards [h] with n h r h3 hr
  refine (h r (by omega) hr).1.trans ?_
  have h₁ : (1:ℝ) ≤ 4 * r.choose 3 := by
    have : 1 ≤ r.choose 3 := Nat.choose_pos h3
    have : (1:ℝ) ≤ r.choose 3 := by exact_mod_cast this
    linarith
  have h₂ : (0:ℝ) ≤ |C| * Real.exp (-(1/10^12)) ^ n * (3/4)^n := by positivity
  unfold FiniteMath.Verification.ExpansionExtraVertices.nu
  calc C * (3/4 * Real.exp (-(1/10^12))) ^ n ≤ |C| * (3/4 * Real.exp (-(1/10^12))) ^ n :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ = (|C| * Real.exp (-(1/10^12)) ^ n * (3/4)^n) * 1 := by rw [mul_pow]; ring
    _ ≤ (|C| * Real.exp (-(1/10^12)) ^ n * (3/4)^n) * (4 * r.choose 3) :=
        mul_le_mul_of_nonneg_left h₁ h₂
    _ = _ := by ring

end FiniteMath.Verification.ExpansionSecondSteps
end
