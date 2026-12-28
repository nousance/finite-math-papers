module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-! # A conditional failure bound and linear containers for typical matrices

Paper 11, Sections 9.3–9.4 for fair bits. Rank is over the rationals. The parameter
`hollow` forces zeros on the diagonal when it is true, the parameter `exactRank` asks for rank
exactly `t` when it is true and for rank at most `t` otherwise. Probabilities refer to the uniform
law on the rank class and are written as inequalities between numbers of matrices. The
bounded-torsion Freiman-Ruzsa theorem at one prime is a hypothesis where it is used. -/

noncomputable section
namespace FiniteMath.Verification.SymmTextBlocks
open Finset Module
open scoped Classical Pointwise

/-- The bounded-torsion Freiman-Ruzsa theorem of Gowers, Green, Manners and Tao at the
prime `p`, with exponent `C`: a set of doubling `M` in a finite vector space over the field
of order `p` lies in at most `(2M)^C` translates of a subspace no larger than the set. -/
def FreimanRuzsa (p C : ℕ) : Prop :=
  ∀ (d : ℕ) (A : Finset (Fin d → ZMod p)) (M : ℝ), A.Nonempty →
    ((A + A).card : ℝ) ≤ M * A.card →
    ∃ (H : Submodule (ZMod p) (Fin d → ZMod p)) (T : Finset (Fin d → ZMod p)),
      (T.card : ℝ) ≤ (2*M)^C ∧ Nat.card H ≤ A.card ∧ ∀ a ∈ A, ∃ t ∈ T, a - t ∈ H

/-- `T_s = log₂ (s+2)`. -/
def bigT (s : ℝ) : ℝ := Real.logb 2 (s+2)

/-- `ω_s = sqrt (log₂ (2 T_s) / T_s)`. -/
def omega (s : ℝ) : ℝ := Real.sqrt (Real.logb 2 (2 * bigT s) / bigT s)

/-- The leading term `F(n,t) = max (t²/2, nt/2 - t²/8)`. -/
def lead (n t : ℝ) : ℝ := max (t^2/2) (n*t/2 - t^2/8)

abbrev Board (n : ℕ) := Fin n → Fin n → Bool

def rational {n : ℕ} (X : Board n) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if X i j then 1 else 0

def Good {n : ℕ} (X : Board n) (hollow : Bool) : Prop :=
  (∀ i j, X i j = X j i) ∧ (hollow = true → ∀ i, X i i = false)

/-- The matrices counted by `N(n, = t)`, `N(n, ≤ t)` and by `N₀`. -/
def family (n t : ℕ) (hollow exactRank : Bool) : Finset (Board n) :=
  univ.filter fun X => Good X hollow ∧
    if exactRank then (rational X).rank = t else (rational X).rank ≤ t

/-- `X` has a principal block of order `m` and rank at most `r`. -/
def HasBlock {n : ℕ} (X : Board n) (m : ℕ) (r : ℝ) : Prop :=
  ∃ S : Finset (Fin n), S.card = m ∧
    (((rational X).submatrix (fun i : S => i.1) (fun i : S => i.1)).rank : ℝ) ≤ r

/-- The matrices of the rank class without a principal block of order `n - ⌊t/2⌋` and rank at
most `r`. -/
def lacking (n t : ℕ) (hollow exactRank : Bool) (r : ℝ) : Finset (Board n) :=
  (family n t hollow exactRank).filter fun X => ¬ HasBlock X (n - t/2) r

/-- The linear space of a block `S` and a binary matrix `C`: symmetric rational matrices, with
zero diagonal in the hollow model, whose `S,S` block is a rational multiple of that of `C`. -/
def container {n : ℕ} (hollow : Bool) (S : Finset (Fin n)) (C : Board n) :
    Submodule ℚ (Matrix (Fin n) (Fin n) ℚ) where
  carrier := {Z | (∀ i j, Z i j = Z j i) ∧ (hollow = true → ∀ i, Z i i = 0) ∧
    ∃ c : ℚ, ∀ i ∈ S, ∀ j ∈ S, Z i j = c * rational C i j}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl, 0, fun _ _ _ _ => by simp⟩
  add_mem' := by
    rintro Z Z' ⟨h1, h2, c, h3⟩ ⟨h1', h2', c', h3'⟩
    refine ⟨fun i j => by rw [Matrix.add_apply, Matrix.add_apply, h1, h1'], fun h i => by
      rw [Matrix.add_apply, h2 h, h2' h, add_zero], c + c', fun i hi j hj => by
      rw [Matrix.add_apply, h3 i hi j hj, h3' i hi j hj]; ring⟩
  smul_mem' := by
    rintro q Z ⟨h1, h2, c, h3⟩
    refine ⟨fun i j => by rw [Matrix.smul_apply, Matrix.smul_apply, h1], fun h i => by
      rw [Matrix.smul_apply, h2 h, smul_zero], q * c, fun i hi j hj => by
      rw [Matrix.smul_apply, h3 i hi j hj, smul_eq_mul]; ring⟩

/-- The choices of `(S, C)`: `S` has order `n - ⌊t/2⌋`, and `C` is a symmetric binary matrix on `S`
of rank at most `r` with the diagonal convention. `C` is written as an `n × n` matrix that vanishes
outside `S × S`. -/
def choices (n t : ℕ) (hollow : Bool) (r : ℝ) : Finset (Finset (Fin n) × Board n) :=
  univ.filter fun q => q.1.card = n - t/2 ∧ (∀ i j, q.2 i j = q.2 j i) ∧ (hollow = true → ∀ i, q.2 i i = false) ∧
    (∀ i j, ¬ (i ∈ q.1 ∧ j ∈ q.1) → q.2 i j = false) ∧
    (((rational q.2).submatrix (fun i : q.1 => i.1) (fun i : q.1 => i.1)).rank : ℝ) ≤ r

/-- For a compact interval `[κ₀, κ₁]` inside `(0, 4/5)` the probability of failing the block
condition of Theorem 9.2 is at most `2^(-u n² + O(n))`, uniformly for `ω_t ≤ u ≤ c`. -/
theorem conditional_failure (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) (κ₀ κ₁ : ℝ)
    (h₀ : 0 < κ₀) (h₁ : κ₁ < 4/5) :
    ∃ c C A : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ (n t : ℕ) (hollow exactRank : Bool) (u : ℝ), n₀ ≤ n →
      κ₀ ≤ (t:ℝ)/n → (t:ℝ)/n ≤ κ₁ → omega t ≤ u → u ≤ c →
      0 < (family n t hollow exactRank).card ∧
      ((lacking n t hollow exactRank (C*Real.sqrt u*n)).card : ℝ) ≤
        (2:ℝ)^(-(u*(n:ℝ)^2) + A*n) * (family n t hollow exactRank).card := by
  sorry

/-- With `u = ω_t`: a block of rank at most `C n sqrt(ω_t)` exists with probability tending to
one. -/
theorem likely_block (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) (κ₀ κ₁ : ℝ)
    (h₀ : 0 < κ₀) (h₁ : κ₁ < 4/5) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (n t : ℕ) (hollow exactRank : Bool), n₀ ≤ n →
      κ₀ ≤ (t:ℝ)/n → (t:ℝ)/n ≤ κ₁ →
      ((lacking n t hollow exactRank (C*(n*Real.sqrt (omega t)))).card : ℝ) ≤
        ε * (family n t hollow exactRank).card := by
  sorry

/-- With a small fixed `u`: at each fixed rank tolerance `ε n` the failure probability is at most
`2^(-c n²)`, where `c` depends on the interval and on `ε`. -/
theorem fixed_tolerance (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) (κ₀ κ₁ : ℝ)
    (h₀ : 0 < κ₀) (h₁ : κ₁ < 4/5) (ε : ℝ) (ε0 : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (n t : ℕ) (hollow exactRank : Bool), n₀ ≤ n →
      κ₀ ≤ (t:ℝ)/n → (t:ℝ)/n ≤ κ₁ →
      ((lacking n t hollow exactRank (ε*n)).card : ℝ) ≤
        (2:ℝ)^(-(c*(n:ℝ)^2)) * (family n t hollow exactRank).card := by
  sorry

/-- Rank and dimension of one space, with `h = ⌊t/2⌋` and `b = n - h`: every member has rank at most
`2h + rank C`, the dimension is `hb + (h choose 2) + 1_free h + 1_{C ≠ 0}`, and below the
crossing this is `F(n,t) + O(n)`. -/
theorem container_space : ∃ A : ℝ, ∀ (n t : ℕ) (hollow : Bool) (S : Finset (Fin n)) (C : Board n), t ≤ n →
    S.card = n - t/2 → Good C hollow →
    (∀ Z ∈ container hollow S C, Z.rank ≤ 2*(t/2) +
      ((rational C).submatrix (fun i : S => i.1) (fun i : S => i.1)).rank) ∧
    finrank ℚ (container hollow S C) = (t/2)*(n - t/2) + (t/2).choose 2 + (if hollow then 0 else t/2) +
      (if ∃ i ∈ S, ∃ j ∈ S, C i j = true then 1 else 0) ∧
    (1 ≤ n → (t:ℝ) ≤ 4*n/5 → |(finrank ℚ (container hollow S C) : ℝ) - lead n t| ≤ A*n) := by
  sorry

/-- There are at most `2^(2εn² + O(n))` choices of `(S, C)` with `rank C ≤ εn`. -/
theorem container_choices : ∃ A : ℝ, ∀ (n t : ℕ) (hollow : Bool) (ε : ℝ), 0 ≤ ε →
    ((choices n t hollow (ε*n)).card : ℝ) ≤ (2:ℝ)^(2*ε*(n:ℝ)^2 + A*n) := by
  sorry

/-- At a fixed tolerance the spaces of all choices `(S, C)` contain all but an exponentially small
proportion of either ensemble. -/
theorem containers_cover (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) (κ₀ κ₁ : ℝ)
    (h₀ : 0 < κ₀) (h₁ : κ₁ < 4/5) (ε : ℝ) (ε0 : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (n t : ℕ) (hollow exactRank : Bool), n₀ ≤ n →
      κ₀ ≤ (t:ℝ)/n → (t:ℝ)/n ≤ κ₁ →
      (((family n t hollow exactRank).filter fun X =>
        ∀ q ∈ choices n t hollow (ε*n), rational X ∉ container hollow q.1 q.2).card : ℝ) ≤
        (2:ℝ)^(-(c*(n:ℝ)^2)) * (family n t hollow exactRank).card := by
  sorry

/-- With a slowly decreasing tolerance `δ n → 0`: at most `2^(δ n²)` rational linear spaces, of
upper rank `t + δ n` and of dimension `F(n,t) + O(n)`, contain a fraction at least `1 - δ` of the
matrices, the same spaces for exact and for cumulative rank. -/
theorem almost_all_containers (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) (κ₀ κ₁ : ℝ)
    (h₀ : 0 < κ₀) (h₁ : κ₁ < 4/5) :
    ∃ A : ℝ, ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧ ∀ (n t : ℕ) (hollow : Bool), 1 ≤ n →
      κ₀ ≤ (t:ℝ)/n → (t:ℝ)/n ≤ κ₁ →
      ∃ 𝒲 : Finset (Submodule ℚ (Matrix (Fin n) (Fin n) ℚ)), (𝒲.card : ℝ) ≤ (2:ℝ)^(δ n*(n:ℝ)^2) ∧
        (∀ W ∈ 𝒲, (∀ Z ∈ W, (Z.rank : ℝ) ≤ t + δ n*n) ∧ |(finrank ℚ W : ℝ) - lead n t| ≤ A*n) ∧
        ∀ exactRank : Bool, (1 - δ n) * (family n t hollow exactRank).card ≤
          (((family n t hollow exactRank).filter fun X => ∃ W ∈ 𝒲, rational X ∈ W).card : ℝ) := by
  sorry

end FiniteMath.Verification.SymmTextBlocks
