module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Tactic

public import Review.ExpansionTermsProof.ReductionKernels
public import Review.ExpansionTermsProof.ReductionRows
public import Review.ExpansionTermsProof.ReductionShapes
public import Review.ExpansionTermsProof.ReductionSum

@[expose] public section

/-! # The reduction theorem and its five lemmas

An `m × n` matrix with `m = n - j` has independent entries 0, 1 and -1, nearly fair. Its rank deficiency
comes from finitely many types of relation spaces up to an error of smaller base. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionTermsReduction

open Finset Filter Module Topology Matrix MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

variable {m n d N : ℕ}

/-- The reduction theorem. The constant `a` is 1 for `j ≥ 1` and 2 for square matrices with `d ≥ 2`. -/
theorem reduction_theorem {j d : ℕ} {a θ : ℝ}
    (hreg : 1 ≤ j ∧ 1 ≤ d ∧ a = 1 ∨ j = 0 ∧ 2 ≤ d ∧ a = 2) (hθ : 1/2 ≤ θ)
    {ρ δ : ℕ → ℝ} (h : Regime ρ δ) :
    base (fun n => pr (ρ n) (δ n) {x : Draw (n - j) n | (real x).rank + d ≤ n - j} -
        a * ∑ᶠ H ∈ listed θ (n - j) d, mass (ρ n) (δ n) H ^ n) ≤ ENNReal.ofReal (θ * (1/2) ^ d) ∧
    base (fun n => pr (ρ n) (δ n) {x : Draw (n - j) n | (real x).rank + d = n - j} -
        a * ∑ᶠ H ∈ listed θ (n - j) d, mass (ρ n) (δ n) H ^ n) ≤
      ENNReal.ofReal (θ * (1/2) ^ d) := by
  exact reduction hreg hθ h

#print axioms reduction_theorem

/-- The same errors for each base `c > θ 2^(-d)`, uniformly in the law. -/
theorem reduction_rate {j d : ℕ} {a θ c : ℝ}
    (hreg : 1 ≤ j ∧ 1 ≤ d ∧ a = 1 ∨ j = 0 ∧ 2 ≤ d ∧ a = 2) (hθ : 1/2 ≤ θ) (T : ℝ)
    (hc : θ * (1/2) ^ d < c) :
    ∃ w : ℝ, 0 < w ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n : ℝ) * δ ^ 2 ≤ T →
      |pr ρ δ {x : Draw (n - j) n | (real x).rank + d ≤ n - j} -
        a * ∑ᶠ H ∈ listed θ (n - j) d, mass ρ δ H ^ n| ≤ c ^ n ∧
      |pr ρ δ {x : Draw (n - j) n | (real x).rank + d = n - j} -
        a * ∑ᶠ H ∈ listed θ (n - j) d, mass ρ δ H ^ n| ≤ c ^ n := by
  exact reduction_uniform hreg hθ T hc

#print axioms reduction_rate

/-- A space of dimension `d` has probability at most `p^d` for the largest atom `p`, and `h(H) ≤ 2^(-d)`. -/
theorem mass_bound (H : Relations m) (hd : finrank ℝ H = d) :
    (∀ ρ δ : ℝ, IsLaw ρ δ → mass ρ δ H ≤ atom ρ δ ^ d) ∧ mass 0 0 H ≤ (1/2) ^ d := by
  refine ⟨fun ρ δ h => mass_le h H hd, ?_⟩
  have h := mass_le (ρ := 0) (δ := 0) ⟨le_rfl, zero_le_one, by norm_num⟩ H hd
  rwa [show atom 0 0 = 1/2 by simp [atom]] at h

#print axioms mass_bound

/-- Every space of relations has a pivot form. -/
theorem pivots (H : Relations m) (hd : finrank ℝ H = d) :
    ∃ (p : Fin d ↪ Fin m) (E : Matrix (Fin d) (Fin m) ℝ), Pivot H p E := by
  exact pivot_exists H hd

#print axioms pivots

/-- Lemma 1, for every choice of pivots. The matrix `[I ∣ -A]` of a listed space is totally unimodular.
Each row of `A` has odd support of size at most seven. -/
theorem normalized {θ : ℝ} (hθ : 1/2 ≤ θ) {H : Relations m} (hH : H ∈ listed θ m d)
    {p : Fin d ↪ Fin m} {E : Matrix (Fin d) (Fin m) ℝ} (h : Pivot H p E) :
    E.IsTotallyUnimodular ∧ ∀ i, Odd (univ.filter fun j => j ∉ Set.range p ∧ E i j ≠ 0).card ∧
      (univ.filter fun j => j ∉ Set.range p ∧ E i j ≠ 0).card ≤ 7 := by
  exact ⟨unimodular hθ hH h, odd_rows hθ hH h⟩

#print axioms normalized

/-- A listed space has at most `8d` active coordinates. -/
theorem active_bound {θ : ℝ} (hθ : 1/2 ≤ θ) {H : Relations m} (hH : H ∈ listed θ m d) :
    (active H).card ≤ 8 * d := by
  exact active_le hθ hH

#print axioms active_bound

/-- Finitely many types. The spaces of one finite list, each on at most `8d` labels, give all listed
spaces for all `m`, by a placement of the labels and extension by zero. -/
theorem types {θ : ℝ} (hθ : 1/2 ≤ θ) (d : ℕ) :
    ∃ F : Finset (Σ s, Relations s), (∀ t ∈ F, t.1 ≤ 8 * d ∧ t.2 ∈ listed θ t.1 d) ∧
      ∀ (m : ℕ), ∀ H ∈ listed θ m d, ∃ t ∈ F, ∃ e : Fin t.1 ↪ Fin m,
        H = t.2.map (Function.ExtendByZero.linearMap ℝ ℝ e) := by
  let G : ℕ → Finset (Σ s, Relations s) := fun s =>
    (listed_finite hθ s d).toFinset.map ⟨fun K => ⟨s, K⟩, fun _ _ h => by simpa using h⟩
  refine ⟨(range (8 * d + 1)).biUnion G, fun t ht => ?_, fun m H hH => ?_⟩
  · obtain ⟨s, hs, ht⟩ := mem_biUnion.mp ht
    obtain ⟨K, hK, rfl⟩ := Finset.mem_map.mp ht
    exact ⟨Nat.lt_succ_iff.mp (mem_range.mp hs), (Set.Finite.mem_toFinset _).mp hK⟩
  · obtain ⟨s, hs, K, hK, e, he⟩ := listed_type hθ hH
    exact ⟨⟨s, K⟩, mem_biUnion.mpr ⟨s, mem_range.mpr (Nat.lt_succ_of_le hs),
      Finset.mem_map.mpr ⟨K, (Set.Finite.mem_toFinset _).mpr hK, rfl⟩⟩, e, he⟩

#print axioms types

/-- The probability that a signed sum of `l` fair signs is a sign, for odd `l`. It decreases. At
`l = 9` it is below one half. -/
theorem single_sign :
    (∀ l : ℕ, Odd l → ∀ c : Fin l → ℝ, (∀ i, c i = 1 ∨ c i = -1) →
      ((univ.filter fun x : Fin l → Bool => (∑ i, c i * if x i then 1 else -1) = 1 ∨
        (∑ i, c i * if x i then 1 else -1) = -1).card : ℝ) / 2 ^ l = single l) ∧
    (∀ l : ℕ, Odd l → single (l + 2) < single l) ∧ single 9 = 63 / 128 := by
  exact ⟨fun _ hl c hc => single_eq hl c hc, fun _ hl => single_lt hl, single_nine⟩

#print axioms single_sign

/-- Lemma 2. -/
theorem scalar_estimate {b : ℝ} (hb : 0 < b) : ∃ D, Scalar b D := by
  exact scalar hb

#print axioms scalar_estimate

/-- The two conditions on the law in Lemma 3 hold for all large `n`. -/
theorem large_n {ρ δ : ℕ → ℝ} (h : Regime ρ δ) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, 1/2 ≤ spread (ρ n) (δ n) ∧ (1/2) ^ (d + 1) < atom (ρ n) (δ n) ^ d := by
  obtain ⟨w, hw, hlaw⟩ := near_law d (lt_add_one ((1/2 : ℝ) ^ d))
  obtain ⟨T, hT⟩ := h.eventually
  filter_upwards [hT w hw, FiniteMath.Boundary.Expansion.eventually_bias_le T hw] with n h1 h2
  obtain ⟨-, h3, h4, -⟩ := hlaw _ _ h1.1 h1.2.1 (h2 _ h1.2.2)
  exact ⟨h3, h4⟩

#print axioms large_n

/-- Lemma 3. The constant `D` is any one that serves in Lemma 2 for `b = 2^(-d-1)`. -/
theorem frame_bounds (d : ℕ) : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ρ δ : ℝ, IsLaw ρ δ → 1/2 ≤ spread ρ δ →
    (1/2) ^ (d + 1) < atom ρ δ ^ d → ∀ (N : ℕ) (Q : Matrix (Fin N) (Fin d) ℝ), Qᵀ * Q = 1 →
    ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ z : Fin d → ℝ, close ρ δ r Q z ≤ atom ρ δ ^ d ∧
      ∀ D, Scalar ((1/2) ^ (d + 1)) D → (1/2) ^ (d + 1) < close ρ δ r Q z →
        ∃ S : Finset (Fin N), (S.card : ℝ) ≤ d / r ^ 2 ∧
          √(∑ i ∈ Sᶜ, ∑ k, Q i k ^ 2) ≤ √d * D * r := by
  exact frames d

#print axioms frame_bounds

/-- Lemma 4 for one kernel. The class `C` of frames is fixed before the matrix. The bound holds for
every such class and every law with `n δ² ≤ T`. -/
theorem one_kernel_bound (d : ℕ) (T : ℝ) {r p ε : ℝ} (hr : 0 < r) (hp : 0 ≤ p) (hε : 0 < ε) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν, 0 < ν → ν ≤ ν₀ → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ≤ α₀, ∀ J : ℕ,
      ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, IsLaw ρ δ → (n : ℝ) * δ ^ 2 ≤ T →
      ∀ N M : ℕ, N ≤ n → n ≤ N + J → M ≤ n → n ≤ M + J →
      ∀ C : Set (Matrix (Fin N) (Fin d) ℝ), (∀ Q ∈ C, Qᵀ * Q = 1 ∧ close ρ δ r Q 0 ≤ p) →
        pr ρ δ {x : Draw N M | ∃ Q ∈ C, Qᵀ * real x = 0 ∧ Thin α ν Q} ≤ (p + ε) ^ n := by
  exact one_kernel d T hr hp hε

#print axioms one_kernel_bound

/-- Lemma 4 for both kernels of a square matrix. -/
theorem two_kernels_bound (d : ℕ) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ν₀ : ℝ, 0 < w ∧ 0 < ν₀ ∧ ∀ ν, 0 < ν → ν ≤ ν₀ → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ≤ α₀,
      ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n : ℝ) * δ ^ 2 ≤ T →
        pr ρ δ {x : Draw n n | (∃ Q : Matrix (Fin n) (Fin d) ℝ,
            Qᵀ * Q = 1 ∧ Qᵀ * real x = 0 ∧ Thin α ν Q) ∧
          ∃ P : Matrix (Fin n) (Fin d) ℝ, Pᵀ * P = 1 ∧ real x * P = 0 ∧ Thin α ν P} ≤
          (((1/2) ^ d) ^ 2 + ε) ^ n := by
  exact two_kernels d T hε

#print axioms two_kernels_bound

/-- Lemma 5. The rows of `g` are prescribed. The bound does not depend on them. -/
theorem prescribed_rows (T : ℝ) {c : ℝ} (hc : 1/2 < c) :
    ∃ w : ℝ, 0 < w ∧ ∀ J : ℕ, ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w →
      (n : ℝ) * δ ^ 2 ≤ T → ∀ m i : ℕ, n ≤ m + J → m + i ≤ n →
      ∀ g : Fin i → Fin n → ℝ, LinearIndependent ℝ g →
        pr ρ δ {x : Draw m n | ¬ LinearIndependent ℝ (Sum.elim (real x).row g)} ≤ c ^ n := by
  exact prescribed T hc

#print axioms prescribed_rows

end FiniteMath.Verification.ExpansionTermsReduction
end
