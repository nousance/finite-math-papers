module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! Paper 2, Section 22: two transitions on a rectangle with fewer rows than columns. The intentional
placeholders are confined to this statement file. The statements were prepared by the same project as the proofs.

A sequence of tables is indexed by a type `T` with a filter `l`. Sequences indexed by the natural numbers are the
case `l = atTop`. -/

noncomputable section
namespace FiniteMath.Verification.LawSplitting
open Finset Filter Matrix Topology
open scoped Classical

/-- The probability of an event for a matrix of independent letters of law `w`. -/
def prob {ι : Type} [Fintype ι] {m n : ℕ} (w : ι → ℝ) (E : Matrix (Fin m) (Fin n) ι → Prop) : ℝ :=
  ∑ X, if E X then ∏ i, ∏ j, w (X i j) else 0

variable {ι : Type} [Fintype ι] {F : Type*} [Field F]

/-- The group `G` of the scalars that map the set of letters onto itself. -/
def group (b : ι → F) : Set F := {g | g ≠ 0 ∧ (fun y => g * y) '' Set.range b = Set.range b}

/-- The group is finite, as there are finitely many letters and none is zero. -/
theorem group_finite [Nonempty ι] (b : ι → F) (hb : Function.Injective b) (h0 : ∀ x, b x ≠ 0) :
    (group b).Finite := by
  sorry

/-! ## Making two weights unequal -/

/-- The limit in Section 22.1, for both probabilities. The letters `b x` are nonzero and distinct, and only the
identity maps the set of letters onto itself. The letter `b x` has probability `1/a + v x`, where `a` is the number
of letters. -/
theorem two_weights [Algebra ℚ F] {T : Type*} (l : Filter T) (b : ι → F) (hb : Function.Injective b)
    (h0 : ∀ x, b x ≠ 0) (ha : 2 ≤ Fintype.card ι) (hG : group b = {1}) (k : ℕ) (hk : 2 ≤ k)
    (m n : T → ℕ) (hm : Tendsto m l atTop) (hmn : ∀ᶠ s in l, m s < n s)
    (v : T → ι → ℝ) (hv : ∀ s, ∑ x, v s x = 0) (hw : ∀ s x, 0 ≤ 1/(Fintype.card ι : ℝ) + v s x)
    (t : ℝ) (ht : Tendsto (fun s => n s * Fintype.card ι * ∑ x, v s x^2 - 2/k * Real.log (m s)) l (𝓝 t)) :
    Tendsto (fun s => (Fintype.card ι : ℝ)^(n s * k) *
        prob (fun x => 1/(Fintype.card ι : ℝ) + v s x) (fun X : Matrix (Fin (m s)) (Fin (n s)) ι =>
          (X.map b).rank ≤ m s - k) / (m s : ℝ)^(2*k+2)) l
      (𝓝 (Real.exp (k*t) / (2^k * k.factorial) + Real.exp (((k+1).choose 2 : ℝ) * t) / (k+1).factorial)) ∧
    Tendsto (fun s => (Fintype.card ι : ℝ)^(n s * k) *
        prob (fun x => 1/(Fintype.card ι : ℝ) + v s x) (fun X : Matrix (Fin (m s)) (Fin (n s)) ι =>
          (X.map b).rank = m s - k) / (m s : ℝ)^(2*k+2)) l
      (𝓝 (Real.exp (k*t) / (2^k * k.factorial) + Real.exp (((k+1).choose 2 : ℝ) * t) / (k+1).factorial)) := by
  sorry

/-- The origin of the two terms. The first is the limit for the expected number of choices of `k` disjoint pairs of
equal rows, the second for the expected number of blocks of `k+1` equal rows. -/
theorem two_weights_terms {T : Type*} (l : Filter T) (ha : 2 ≤ Fintype.card ι) (k : ℕ) (hk : 2 ≤ k)
    (m n : T → ℕ) (hm : Tendsto m l atTop) (hmn : ∀ᶠ s in l, m s < n s)
    (v : T → ι → ℝ) (hv : ∀ s, ∑ x, v s x = 0) (hw : ∀ s x, 0 ≤ 1/(Fintype.card ι : ℝ) + v s x)
    (t : ℝ) (ht : Tendsto (fun s => n s * Fintype.card ι * ∑ x, v s x^2 - 2/k * Real.log (m s)) l (𝓝 t)) :
    Tendsto (fun s => (Fintype.card ι : ℝ)^(n s * k) * (((m s).descFactorial (2*k) : ℝ) / (2^k * k.factorial) *
        ((∑ x, (1/(Fintype.card ι : ℝ) + v s x)^2)^(n s))^k) / (m s : ℝ)^(2*k+2)) l
      (𝓝 (Real.exp (k*t) / (2^k * k.factorial))) ∧
    Tendsto (fun s => (Fintype.card ι : ℝ)^(n s * k) * (((m s).choose (k+1) : ℝ) *
        (∑ x, (1/(Fintype.card ι : ℝ) + v s x)^(k+1))^(n s)) / (m s : ℝ)^(2*k+2)) l
      (𝓝 (Real.exp (((k+1).choose 2 : ℝ) * t) / (k+1).factorial)) := by
  sorry

/-- The rank event remains exponentially rare. -/
theorem two_weights_rare [Algebra ℚ F] {T : Type*} (l : Filter T) (b : ι → F) (hb : Function.Injective b)
    (h0 : ∀ x, b x ≠ 0) (ha : 2 ≤ Fintype.card ι) (hG : group b = {1}) (k : ℕ) (hk : 2 ≤ k)
    (m n : T → ℕ) (hm : Tendsto m l atTop) (hmn : ∀ᶠ s in l, m s < n s)
    (v : T → ι → ℝ) (hv : ∀ s, ∑ x, v s x = 0) (hw : ∀ s x, 0 ≤ 1/(Fintype.card ι : ℝ) + v s x)
    (t : ℝ) (ht : Tendsto (fun s => n s * Fintype.card ι * ∑ x, v s x^2 - 2/k * Real.log (m s)) l (𝓝 t)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in l, prob (fun x => 1/(Fintype.card ι : ℝ) + v s x)
      (fun X : Matrix (Fin (m s)) (Fin (n s)) ι => (X.map b).rank ≤ m s - k) ≤ Real.exp (-c * n s) := by
  sorry

/-- Only the identity maps the set `{1,2}` of complex numbers onto itself. -/
theorem one_two : group (![1, 2] : Fin 2 → ℂ) = {1} := by
  sorry

/-- For `k = 2` the two terms agree exactly at `t = log (3/4)`. -/
theorem balance (t : ℝ) : Real.exp ((2:ℕ)*t) / (2^2 * (2:ℕ).factorial) =
    Real.exp (((2+1).choose 2 : ℝ) * t) / (2+1).factorial ↔ t = Real.log (3/4) := by
  sorry

/-! ## Adding a rare letter -/

/-- The letters `b x` with one more letter `c`, which has the index `none`. -/
def adjoin (b : ι → F) (c : F) (o : Option ι) : F := o.elim c b

/-- A vector on the letters as a function on the field, zero elsewhere. -/
def extend (b : ι → F) (v : ι → ℝ) (y : F) : ℝ := ∑ x, if b x = y then v x else 0

/-- The number `C_j`. The sum runs over `g` in `G^j`, with `g_0 = 1`. -/
def C (b : ι → F) (v : ι → ℝ) (j : ℕ) : ℝ :=
  ∑ᶠ g : Fin j → group b, Real.exp (Fintype.card ι * ∑ i : Fin (j+1), ∑ i' : Fin (j+1), if i < i' then
    ∑ x, extend b v ((Fin.cons 1 (fun u => (g u : F)) : Fin (j+1) → F) i * b x) *
      extend b v ((Fin.cons 1 (fun u => (g u : F)) : Fin (j+1) → F) i' * b x) else 0)

/-- The coefficient of `z^k` in `exp (∑_{j=1}^k c_j z^j)`, where `exp p` is the formal sum of the `p^i/i!`. -/
def expCoeff (k : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑' i : ℕ, ((∑ j ∈ Icc 1 k, Polynomial.C (c j) * Polynomial.X^j)^i).coeff k / (i.factorial : ℝ)

/-- Proposition 22.1, for both probabilities. The new letter `c` has mass `w s none`. The masses of the old letters
are `(1-u)(1/a + v_x/√n + r_x)` with `r_x = o(n^{-1/2})`. -/
theorem rare_letter [Algebra ℚ F] {T : Type*} (l : Filter T) (b : ι → F) (hb : Function.Injective b)
    (h0 : ∀ x, b x ≠ 0) (ha : 2 ≤ Fintype.card ι) (c : F) (hc : c ∉ Set.range b) (hc0 : c ≠ 0)
    (k : ℕ) (hk : 2 ≤ k) (m n : T → ℕ) (hm : Tendsto m l atTop) (hmn : ∀ᶠ s in l, m s < n s)
    (w : T → Option ι → ℝ) (hw : ∀ s o, 0 ≤ w s o) (hs : ∀ s, ∑ o, w s o = 1)
    (v : ι → ℝ) (hv : ∑ x, v x = 0) (r : T → ι → ℝ)
    (hr : ∀ x, Tendsto (fun s => Real.sqrt (n s) * r s x) l (𝓝 0))
    (hold : ∀ s x, w s (some x) = (1 - w s none) * (1/(Fintype.card ι : ℝ) + v x / Real.sqrt (n s) + r s x))
    (lam : ℝ) (hlam : 0 < lam) (h : Tendsto (fun s => (m s : ℝ) * (1 - w s none)^(n s)) l (𝓝 lam)) :
    Tendsto (fun s => (Fintype.card ι : ℝ)^(n s * k) *
        prob (w s) (fun X : Matrix (Fin (m s)) (Fin (n s)) (Option ι) => (X.map (adjoin b c)).rank ≤ m s - k)) l
      (𝓝 (expCoeff k fun j => lam^(j+1) * C b v j / (j+1).factorial)) ∧
    Tendsto (fun s => (Fintype.card ι : ℝ)^(n s * k) *
        prob (w s) (fun X : Matrix (Fin (m s)) (Fin (n s)) (Option ι) => (X.map (adjoin b c)).rank = m s - k)) l
      (𝓝 (expCoeff k fun j => lam^(j+1) * C b v j / (j+1).factorial)) := by
  sorry

/-- For unbiased old letters `C_j` is the power `|G|^j`. -/
theorem unbiased [Nonempty ι] (b : ι → F) (hb : Function.Injective b) (h0 : ∀ x, b x ≠ 0) (j : ℕ) :
    C b (fun _ => 0) j = (Set.ncard (group b) : ℝ)^j := by
  sorry

/-- For `k = 2` the limit is `λ⁴ C₁²/8 + λ³ C₂/6`. -/
theorem two_coefficient (lam : ℝ) (D : ℕ → ℝ) :
    expCoeff 2 (fun j => lam^(j+1) * D j / (j+1).factorial) = lam^4 * D 1^2 / 8 + lam^3 * D 2 / 6 := by
  sorry

end FiniteMath.Verification.LawSplitting
