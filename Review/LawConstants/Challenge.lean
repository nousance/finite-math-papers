module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.Order.Round

@[expose] public section

/-! Paper 2, Sections 18.1 and 19: the constants of the argument for small coranks with their nine bounds, and
Lemmas 19.2, 19.3 and 19.4 with the function `U₀`, the exponent `T` and the numbers `-2Ak` and `11n` of the text. The
intentional placeholders are confined to this statement file. The statements were prepared by the same project as the
proofs. -/

noncomputable section
namespace FiniteMath.Verification.LawConstants
open Finset
open scoped Classical

/-! ## The constants of Section 18.1 -/

/-- The data on which the constants depend: a prime `q`, the law `w`, two different letters `x₁` and `x₂`, and the
numbers `δ` and `τ`. -/
structure Data (ι : Type) [Fintype ι] where
  q : ℕ
  w : ι → ℝ
  x₁ : ι
  x₂ : ι
  δ : ℝ
  τ : ℝ

/-- The assumptions. The prime is larger than the number of letters plus two, as in Lemma 3.1. -/
structure Data.Valid {ι : Type} [Fintype ι] (D : Data ι) : Prop where
  prime : D.q.Prime
  large : Fintype.card ι + 2 < D.q
  pos : ∀ x, 0 < D.w x
  sum : ∑ x, D.w x = 1
  ne : D.x₁ ≠ D.x₂
  δ_pos : 0 < D.δ
  δ_le : D.δ ≤ 1/8
  τ_pos : 0 < D.τ
  τ_le : D.τ ≤ 1/2

section Constants
variable {ι : Type} [Fintype ι] (D : Data ι)

/-- The largest atom. -/
def Data.p : ℝ := ⨆ x, D.w x
def Data.κ : ℝ := Real.logb D.q (1 / D.p)
def Data.β : ℝ := D.δ / 8
def Data.m (n : ℕ) : ℕ := ⌊D.β * n⌋₊
def Data.a (n k : ℕ) : ℕ := n - k - 2 * D.m n
def Data.J (n k : ℕ) : ℕ := ⌊(1 - D.δ) * D.κ * n / k⌋₊
def Data.j (n : ℕ) : ℕ := ⌊D.κ * D.m n / 2⌋₊
def Data.σ : ℝ := 2 * D.w D.x₁ * D.w D.x₂
def Data.σ' : ℝ := 8 * D.σ / (D.q:ℝ)^2
def Data.θ : ℝ := min (D.δ / 2) (D.δ * Real.log (1 / D.p))
def Data.e₀ : ℝ := D.θ / 2
def Data.L : ℕ := ⌈13 / D.β⌉₊ + 1
def Data.b (L : ℕ) : ℝ := (1 - D.σ * (1 - Real.cos (2 * Real.pi / (D.q:ℝ)^L)))^(1/2 : ℝ)
def Data.T : ℕ := ⌈4 * (D.q:ℝ)^(2 * D.L) * D.L * Real.log D.q / D.σ'⌉₊
def Data.C : ℕ := 1 + ⌈88 / (D.κ * D.β)⌉₊
def Data.A : ℕ := D.C + 1 + ⌈44 / (D.κ * D.β) + 2 * Real.logb D.q (1 / D.e₀)⌉₊
/-- The number `ρ`, the smallest of eight numbers. -/
def Data.ρ : ℝ :=
  min (D.δ / 4) (min (D.δ * D.κ) (min (D.τ / 2) (min ((1 - D.δ) * D.κ / (D.L + 1))
    (min (D.τ * D.β / (32 * D.L * Real.logb 2 D.q)) (min (D.κ * D.β / (8 * D.C))
      (min (D.τ * D.β * Real.log (1 / D.b D.L) / (32 * D.A * Real.log D.q)) (1 / (2 * D.A * D.T))))))))

/-- The remarks on the constants themselves. -/
theorem constants_range (hD : D.Valid) : 0 < D.κ ∧ D.κ ≤ 1 ∧ D.p = (D.q:ℝ)^(-D.κ) ∧ 0 < D.σ ∧ D.σ ≤ 1/2 ∧
    0 < D.b D.L ∧ D.b D.L < 1 ∧ 0 < D.ρ := by
  sorry

/-- The nine bounds for a size `n` and a corank `k`, in the order of the text. -/
structure NineBounds (n k : ℕ) : Prop where
  one : D.β * n / 2 ≤ D.m n ∧ (D.m n : ℝ) ≤ D.β * n ∧ D.κ * D.β * n / 4 ≤ D.j n ∧ 1 ≤ D.κ * D.β * n / 4 ∧
    1 ≤ D.a n k ∧ (k:ℝ) ≤ D.τ * n / 2 ∧ (k:ℝ) ≤ D.δ * n / 4
  two : (D.q:ℝ)^(D.L * k) * (2:ℝ)^(-(D.τ * D.m n / 8)) ≤ 1/2
  three : D.L ≤ D.J n k ∧ (D.q:ℝ)^(D.J n k * k) ≤ D.p^(-((1 - D.δ) * n)) ∧ D.J n k * k ≤ n
  four : ∀ g : ℝ, 1 ≤ g → g ≤ (D.q:ℝ)^(D.J n k * k) → 2 * (D.q:ℝ)^D.j n * D.p^D.a n k ≤ (D.q:ℝ)^(D.C * k) / g
  five : 2 * (D.q:ℝ)^D.j n * D.p^D.m n ≤ D.e₀ * ((D.q:ℝ)^(D.C * k))⁻¹
  six : (D.q:ℝ)^(n * k) * ((2 * (D.q:ℝ)^(-((D.C:ℝ) * k)))^D.j n +
    (2 * (D.e₀^3)⁻¹ * (D.q:ℝ)^((2 * (D.C:ℝ) - 2 * D.A) * k))^D.j n) ≤ (D.q:ℝ)^(-(20 * (n:ℝ) * k))
  seven : D.b D.L^(D.τ * D.m n / 8) ≤ (D.q:ℝ)^(-((D.A:ℝ) * k))
  eight : (D.q:ℝ)^(2 * D.A * k * D.T) * (2 * ((D.q:ℝ)^D.L)⁻¹)^D.m n ≤ (D.q:ℝ)^(-(11 * (n:ℝ)))
  nine : (1 + D.θ)^n ≤ D.p^(-(D.δ * n)) ∧ (D.q:ℝ)^(k^2) ≤ D.p^(-(D.δ * n * k)) ∧
    8 * (n:ℝ)^k * ((D.J n k : ℝ) + 1)^k ≤ D.p^(-(D.δ * n * k)) ∧
    4 * (n:ℝ)^k * (D.q:ℝ)^(-(17 * (n:ℝ) * k)) ≤ D.p^(n * k)

/-- The nine bounds hold for all large `n` and all `k` between `1` and `ρ n`. -/
theorem nine_bounds (hD : D.Valid) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ D.ρ * n → NineBounds D n k := by
  sorry

end Constants

/-! ## Phases -/

section Letters
variable {ι : Type} [Fintype ι] (D : Data ι) [Fact D.q.Prime] (x : ι → ℤ_[D.q])

/-- The character `e_J(z) = exp (2πi z / q^J)`. -/
def e {q J : ℕ} (z : ZMod (q^J)) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (z.val / (q:ℂ)^J))

/-- The number `φ_J(z)`, the mean of `e_J (ξ z)` for a letter `ξ`. The letters are `q`-adic integers. -/
def φ (J : ℕ) (z : ZMod (D.q^J)) : ℂ := ∑ i, (D.w i : ℂ) * e (PadicInt.toZModPow J (x i) * z)

/-- The distance from `(x₁-x₂) z / q^J` to the nearest integer. -/
def dist (J : ℕ) (z : ZMod (D.q^J)) : ℝ :=
  |((PadicInt.toZModPow J (x D.x₁ - x D.x₂) * z).val : ℝ) / (D.q:ℝ)^J -
    round (((PadicInt.toZModPow J (x D.x₁ - x D.x₂) * z).val : ℝ) / (D.q:ℝ)^J)|

/-- The function `U₀`. -/
def U₀ (J : ℕ) (z : ZMod (D.q^J)) : ℝ := 1 - D.σ' * dist D x J z^2

/-- Lemma 19.2. In the third claim `y` runs over the elements killed by `q^L`. -/
theorem phases (hD : D.Valid) (hx : Function.Injective fun i => PadicInt.toZMod (x i)) (J : ℕ) (hJ : 1 ≤ J) :
    (∀ z, 0 < U₀ D x J z ∧ U₀ D x J z ≤ 1) ∧
    (∀ z, ‖φ D x J z‖^2 ≤ U₀ D x J ((D.q : ZMod (D.q^J)) * z)) ∧
    (∀ z, z ≠ 0 → (D.q:ZMod (D.q^J))^D.L * z = 0 → ‖φ D x J z‖ ≤ D.b D.L) ∧
    (D.L ≤ J → ∀ z, ∑ y with (D.q:ZMod (D.q^J))^D.L * y = 0, U₀ D x J (z + y)^D.T ≤ 2) := by
  sorry

/-! ## A maximal subgroup and its witnesses -/

variable {J k n : ℕ}

/-- The group `U = D_J^k` of parameters. -/
abbrev Params (q J k : ℕ) := Fin k → ZMod (q^J)

/-- The set `F(V)` of the parameters at which the characters on the block `B` are large. -/
def F (B : Finset (Fin n)) (V : Matrix (Fin n) (Fin k) (ZMod (D.q^J))) : Set (Params D.q J k) :=
  {z | z ≠ 0 ∧ (D.q:ℝ)^(-((D.A:ℝ) * k)) < ∏ i ∈ B, ‖φ D x J (V.mulVec z i)‖}

/-- Lemma 19.3. The matrix `V` and the block `B` are arbitrary. The subgroup `P` is maximal among those that contain
all elements killed by `q^L` and are disjoint from `F(V)`. A decomposition of `P` is an isomorphism with a product of
cyclic groups, and `u_l` is the element that corresponds to the generator of the factor `l`. -/
theorem witnesses (hD : D.Valid) (hx : Function.Injective fun i => PadicInt.toZMod (x i)) (hJ : D.L ≤ J)
    (B : Finset (Fin n)) (V : Matrix (Fin n) (Fin k) (ZMod (D.q^J)))
    (hF : ∀ z ∈ F D x B V, D.q^D.L • z ≠ 0) (P : AddSubgroup (Params D.q J k))
    (hP : Maximal (fun P : AddSubgroup (Params D.q J k) =>
      (∀ z, D.q^D.L • z = 0 → z ∈ P) ∧ Disjoint (P : Set (Params D.q J k)) (F D x B V)) P) :
    (∃ r : Fin k → ℕ, (∀ l, D.L ≤ r l ∧ r l ≤ J) ∧ Nonempty (P ≃+ ((l : Fin k) → ZMod (D.q^r l)))) ∧
    ∀ r : Fin k → ℕ, (∀ l, D.L ≤ r l ∧ r l ≤ J) → ∀ E : P ≃+ ((l : Fin k) → ZMod (D.q^r l)),
      ∀ l, r l < J → ∃ c : ℤ, IsCoprime c D.q ∧ ∃ z y : P, z = c • E.symm (Pi.single l 1) + D.q • y ∧
        (D.q:ℝ)^(-(2 * (D.A:ℝ) * k)) < ∏ i ∈ B, U₀ D x J (V.mulVec z.val i) := by
  sorry

/-- A graph over `P`: homomorphisms from `P` to `D_J` for the `n` positions, where the pivot position `i_l` has the
`l`th coordinate. -/
def Graph {q : ℕ} (P : AddSubgroup (Params q J k)) (pivot : Fin k ↪ Fin n) :=
  {v : Fin n → (P →+ ZMod (q^J)) // ∀ l z, v (pivot l) z = z.val l}

/-- Lemma 19.4, for all large `n` and all `k` between `1` and `ρ n`, with the precision `J` and the block length `m`
of Section 18.1. -/
theorem few_graphs (hD : D.Valid) (hx : Function.Injective fun i => PadicInt.toZMod (x i)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ D.ρ * n →
      ∀ (pivot : Fin k ↪ Fin n) (B : Finset (Fin n)), (∀ l, pivot l ∉ B) → #B = D.m n →
      ∀ (P : AddSubgroup (Params D.q (D.J n k) k)) (r : Fin k → ℕ), (∀ l, D.L ≤ r l ∧ r l ≤ D.J n k) →
      ∀ (E : P ≃+ ((l : Fin k) → ZMod (D.q^r l))) (z : {l // r l < D.J n k} → P),
        (∀ l, ∃ c : ℤ, IsCoprime c D.q ∧ ∃ y : P, z l = c • E.symm (Pi.single l.val 1) + D.q • y) →
        (Nat.card {v : Graph P pivot // ∀ l, (D.q:ℝ)^(-(2 * (D.A:ℝ) * k)) <
          ∏ i ∈ B, U₀ D x (D.J n k) (v.val i (z l))} : ℝ) ≤
        (Nat.card P : ℝ)^(n - k) * (D.q:ℝ)^(-(11 * (n:ℝ) * Fintype.card {l // r l < D.J n k})) := by
  sorry

end Letters

end FiniteMath.Verification.LawConstants
