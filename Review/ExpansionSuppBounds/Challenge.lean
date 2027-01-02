module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-! # The explicit bounds behind the sign of the remainder

The steps in the proof of Theorem D of the supplement to Paper 4. An entry of the matrix is 0
with probability ρ, and 1 or -1 with probabilities `(1-ρ)(1/2 ± δ)`. The matrix has `n - j`
rows and n columns. Overlaps of the listed planes are bounded by a sum over copy systems with
`d+2` to `2d+2` labels. Two planes at the cutoff mass `b = 2^(-d-1)`, one with `2d+3` labels
and one with `d+2` labels, give matrices which the list misses, and they outweigh the overlaps
for small and for large `n ρ`. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionSuppBounds

open Module Finset Filter Topology
open scoped Classical

/-- A plane of relations between m rows. -/
abbrev Plane (m : ℕ) := Submodule ℝ (Fin m → ℝ)

/-- An array with entries 0, 1, 2, which stand for the values 0, 1, -1. -/
abbrev Draw (m n : ℕ) := Matrix (Fin m) (Fin n) (Fin 3)

variable {m n : ℕ}

def letter : Fin 3 → ℝ := ![0, 1, -1]

/-- The law of one entry: zero with probability ρ, and signs with bias δ. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

def real (x : Draw m n) : Matrix (Fin m) (Fin n) ℝ := x.map letter

/-- The law of a matrix with independent entries. -/
def law (ρ δ : ℝ) (x : Draw m n) : ℝ := ∏ i, ∏ j, entry ρ δ (x i j)

def pr (ρ δ : ℝ) (E : Set (Draw m n)) : ℝ := ∑ x, if x ∈ E then law ρ δ x else 0

def Satisfies (H : Plane m) (y : Fin m → ℝ) : Prop := ∀ u ∈ H, ∑ i, u i * y i = 0

/-- The probability that one random column satisfies every relation in H. -/
def mass (ρ δ : ℝ) (H : Plane m) : ℝ :=
  ∑ y : Fin m → Fin 3, if Satisfies H fun i => letter (y i) then ∏ i, entry ρ δ (y i) else 0

/-- The mass under fair signs, normalized by the largest mass in this dimension. -/
def beta (H : Plane m) : ℝ := 2 ^ finrank ℝ H * mass 0 0 H

/-- The planes above half the leading mass. -/
def listed (m d : ℕ) : Set (Plane m) := {H | finrank ℝ H = d ∧ 1/2 < beta H}

/-- A witness is a plane of relations between rows, or one between columns. -/
abbrev Witness (m n : ℕ) := Plane m ⊕ Plane n

/-- The full list. Relations between columns are counted for squares only. -/
def full (d m n : ℕ) : Set (Witness m n) :=
  {w | match w with
    | .inl H => H ∈ listed m d
    | .inr H => m = n ∧ H ∈ listed n d}

def Holds (w : Witness m n) (x : Draw m n) : Prop :=
  match w with
  | .inl H => ∀ j, Satisfies H fun i => real x i j
  | .inr H => ∀ i, Satisfies H fun j => real x i j

/-- Matrices with at least one witness in the list L. -/
def union (L : Set (Witness m n)) : Set (Draw m n) := {x | ∃ w ∈ L, Holds w x}

/-- The number of witnesses of a matrix in the list L. -/
def number (L : Set (Witness m n)) (x : Draw m n) : ℕ := {w ∈ L | Holds w x}.ncard

/-- Rank exactly `m - d` if `point` is true, and rank at most `m - d` otherwise. -/
def target (point : Bool) (d m n : ℕ) : Set (Draw m n) :=
  {x | if point then (real x).rank + d = m else (real x).rank + d ≤ m}

/-- The number B, the probability of the target rank without any listed witness. -/
def missed (point : Bool) (d j n : ℕ) (ρ δ : ℝ) : ℝ :=
  pr ρ δ (target point d (n-j) n ∩ (union (full d (n-j) n))ᶜ)

/-- The number Z, the next rank tail plus the expected number of pairs of witnesses. -/
def overlap (d j n : ℕ) (ρ δ : ℝ) : ℝ :=
  pr ρ δ (target false (d+1) (n-j) n) +
    ∑ x : Draw (n-j) n, law ρ δ x * ((number (full d (n-j) n) x).choose 2 : ℝ)

/-- The zero mass tends to zero and `n δ²` stays bounded. -/
structure Regime (ρ δ : ℕ → ℝ) : Prop where
  prob : ∀ n, 0 ≤ ρ n ∧ ρ n ≤ 1 ∧ |δ n| ≤ 1/2
  zero : Tendsto ρ atTop (𝓝 0)
  bias : ∃ T, ∀ n : ℕ, (n:ℝ) * δ n ^ 2 ≤ T

/-- The labels which occur in some relation. -/
def active (H : Plane m) : Finset (Fin m) := univ.filter fun i => ∃ u ∈ H, u i ≠ 0

def sign (b : Bool) : ℝ := if b then 1 else -1

/-- The number `b_i`, the probability of success when position i is zero and the other
positions are fair signs. -/
def one (H : Plane m) (i : Fin m) : ℝ :=
  (univ.filter fun y : Fin m → Bool =>
    Satisfies H (Function.update (fun k => sign (y k)) i 0)).card / 2 ^ m

/-- The gain `g = Σ b_i / b` over the active labels. -/
def gain (H : Plane m) : ℝ := ∑ i ∈ active H, one H i / mass 0 0 H

/-- The space spanned by the sign vectors which satisfy H. -/
def signSpan (H : Plane m) : Submodule ℝ (Fin m → ℝ) :=
  Submodule.span ℝ {y | (∀ i, y i = 1 ∨ y i = -1) ∧ Satisfies H y}

/-- Witness I: `x_1+x_2+x_3+x_4+2x_5 = 0` and `d-1` disjoint equality pairs. -/
def fiveRows (d : ℕ) (i : Fin d) (k : Fin (2*d+3)) : ℝ :=
  if i.val = 0 then if k.val < 4 then 1 else if k.val = 4 then 2 else 0
  else if k.val = 2 * i.val + 3 then 1 else if k.val = 2 * i.val + 4 then -1 else 0

def five (d : ℕ) : Plane (2*d+3) := Submodule.span ℝ (Set.range (fiveRows d))

/-- Witness II: `(x_1+x_2)/2 = y` and `d-1` further coordinates equal to `x_1`. The order of
the coordinates is `x_1, x_2, y`, copies. -/
def averageRows (d : ℕ) (i : Fin d) (k : Fin (d+2)) : ℝ :=
  if i.val = 0 then if k.val < 2 then 1/2 else if k.val = 2 then -1 else 0
  else if k.val = 0 then 1 else if k.val = i.val + 2 then -1 else 0

def average (d : ℕ) : Plane (d+2) := Submodule.span ℝ (Set.range (averageRows d))

/-- The relations of H, placed on the rows `e 0, e 1, ...`. -/
def place {s : ℕ} (e : Fin s ↪ Fin m) (H : Plane s) : Plane m where
  carrier := {u | (∀ k ∉ Set.range e, u k = 0) ∧ u ∘ e ∈ H}
  zero_mem' := ⟨fun _ _ => rfl, H.zero_mem⟩
  add_mem' := fun hu hv => ⟨fun k hk => by simp [hu.1 k hk, hv.1 k hk], H.add_mem hu.2 hv.2⟩
  smul_mem' := fun c _ hu => ⟨fun k hk => by simp [hu.1 k hk], H.smul_mem c hu.2⟩

/-- All relations between the rows. -/
def leftKernel (x : Draw m n) : Plane m where
  carrier := {u | ∀ j, ∑ i, u i * real x i j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv j
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
    rw [hu j, hv j, add_zero]
  smul_mem' := by
    intro c u hu j
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [← mul_sum, hu j, mul_zero]

/-- The sum in the bound for Z. -/
def copySum (d n : ℕ) (l : ℝ) : ℝ := ∑ s ∈ Icc (d+2) (2*d+2), (n:ℝ) ^ s * Real.exp (-(s * l))

/-- The lower bound for B from a witness with s labels and gain g. -/
def bound (d n s : ℕ) (g c C ρ : ℝ) : ℝ :=
  c * ((1/2)^(d+1)) ^ n * (n:ℝ) ^ s * Real.exp (-((s - g) * (n * ρ)) - C * (1 + n * ρ^2))

/-- The first witness for `n ρ ≤ log n`, and the second one for larger ρ. -/
def switched (d n : ℕ) (c C ρ : ℝ) : ℝ :=
  if n * ρ ≤ Real.log n then bound d n (2*d+3) (3/2) c C ρ else bound d n (d+2) 2 c C ρ

variable {d j : ℕ}

/-- `B - (P(F) - E N) = P(U ∩ F^c) + E (N-1)_+ ≤ Z`. -/
theorem identity (hn : 1 ≤ n) {ρ δ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (point : Bool) :
    let F := target point d (n-j) n
    let U := union (full d (n-j) n)
    let N := fun x => (number (full d (n-j) n) x : ℝ)
    missed point d j n ρ δ - (pr ρ δ F - ∑ x, law ρ δ x * N x) =
      pr ρ δ (U ∩ Fᶜ) + ∑ x, law ρ δ x * max (N x - 1) 0 ∧
    pr ρ δ (U ∩ Fᶜ) + ∑ x, law ρ δ x * max (N x - 1) 0 ≤ overlap d j n ρ δ := by
  sorry

/-- The mass of one column: `log(h/b) = -(s-g) ρ + O(ρ² + δ²)`, uniformly over all planes with
at most S active labels. -/
theorem column (S : ℕ) : ∃ C w : ℝ, 0 < w ∧ ∀ (m : ℕ) (H : Plane m), (active H).card ≤ S →
    0 < mass 0 0 H → ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ w → 0 < mass ρ δ H ∧
      |Real.log (mass ρ δ H / mass 0 0 H) + ((active H).card - gain H) * ρ| ≤ C * (ρ^2 + δ^2) := by
  sorry

/-- A system of signed copies has gain zero. -/
theorem copies_gain (H : Plane m) (h : beta H = 1) : gain H = 0 := by
  sorry

/-- Two different listed planes span at least `d+1` dimensions of relations. The mass of their
span is b only for a copy system with `d+2` to `2d+2` labels, and otherwise at most `γ < b`. -/
theorem joins (d : ℕ) : ∃ γ : ℝ, 0 < γ ∧ γ < (1/2)^(d+1) ∧ ∀ (m : ℕ) (H K : Plane m),
    H ∈ listed m d → K ∈ listed m d → H ≠ K →
    d + 1 ≤ finrank ℝ ↥(H ⊔ K) ∧ active (H ⊔ K) = active H ∪ active K ∧
    (mass 0 0 (H ⊔ K) ≤ γ ∨ mass 0 0 (H ⊔ K) = (1/2)^(d+1) ∧ beta (H ⊔ K) = 1 ∧
      finrank ℝ ↥(H ⊔ K) = d + 1 ∧ d + 2 ≤ (active (H ⊔ K)).card ∧
      (active (H ⊔ K)).card ≤ 2*d+2) := by
  sorry

/-- The upper bound on overlaps, with constants that are uniform in the law. -/
theorem upper (hd : 1 ≤ d) (hj : 2 ≤ d+j) (T : ℝ) : ∃ C b' w : ℝ, 0 < C ∧ 0 < b' ∧
    b' < (1/2)^(d+1) ∧ 0 < w ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n:ℝ) * δ^2 ≤ T →
      overlap d j n ρ δ ≤ C * ((1/2)^(d+1)) ^ n * Real.exp (C * (1 + n * ρ^2)) *
        copySum d n (n * ρ) + C * b' ^ n := by
  sorry

/-- Witness I has `s = 2d+3` active labels, mass b and gain 3/2. Only `x_5` can be a single
zero. Its sign solutions span dimension `s - d`. -/
theorem five_facts (hd : 1 ≤ d) : finrank ℝ (five d) = d ∧ mass 0 0 (five d) = (1/2)^(d+1) ∧
    active (five d) = univ ∧ (∀ i, one (five d) i = if i.val = 4 then 3/2 * (1/2)^(d+1) else 0) ∧
    gain (five d) = 3/2 ∧ finrank ℝ (signSpan (five d)) = 2*d+3 - d := by
  sorry

/-- Witness II has `s = d+2` active labels, mass b and gain 2. Only y can be a single zero.
The sign solutions are the two constant strings. The all-ones vector and `(1,-1,0,1,...,1)`
span the space of all solutions, of dimension two. -/
theorem average_facts (hd : 1 ≤ d) : finrank ℝ (average d) = d ∧
    mass 0 0 (average d) = (1/2)^(d+1) ∧ active (average d) = univ ∧
    (∀ i, one (average d) i = if i.val = 2 then 2 * (1/2)^(d+1) else 0) ∧ gain (average d) = 2 ∧
    (∀ y : Fin (d+2) → ℝ, (∀ i, y i = 1 ∨ y i = -1) →
      (Satisfies (average d) y ↔ (∀ i, y i = 1) ∨ ∀ i, y i = -1)) ∧
    ∀ y : Fin (d+2) → ℝ, Satisfies (average d) y ↔ y ∈ Submodule.span ℝ
      {fun _ => 1, fun i => if i.val = 1 then -1 else if i.val = 2 then 0 else 1} := by
  sorry

/-- Placing a plane on other rows keeps its dimension, its number of labels, its gain and the
mass for every law. The equations hold on all columns with probability `h^n`. -/
theorem placed {s : ℕ} (e : Fin s ↪ Fin m) (H : Plane s) : finrank ℝ (place e H) = finrank ℝ H ∧
    active (place e H) = (active H).map e ∧ gain (place e H) = gain H ∧
    ∀ ρ δ : ℝ, mass ρ δ (place e H) = mass ρ δ H ∧
      pr ρ δ {x : Draw m n | Holds (.inl (place e H)) x} = mass ρ δ H ^ n := by
  sorry

/-- Given the equations of a placed witness on all columns, the relations between the rows are
exactly the placed plane and no listed witness holds, with conditional probability `1 - o(1)`.
This holds uniformly over all placements, for witness I at every small ρ and for witness II
if `n ρ ≥ log n`. -/
theorem conditional (hd : 1 ≤ d) (hj : 2 ≤ d+j) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℝ, 0 < w ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n:ℝ) * δ^2 ≤ T →
      (∀ e : Fin (2*d+3) ↪ Fin (n-j), (1 - ε) * mass ρ δ (five d) ^ n ≤
        pr ρ δ ({x | leftKernel x = place e (five d)} ∩ (union (full d (n-j) n))ᶜ)) ∧
      (Real.log n ≤ n * ρ → ∀ e : Fin (d+2) ↪ Fin (n-j), (1 - ε) * mass ρ δ (average d) ^ n ≤
        pr ρ δ ({x | leftKernel x = place e (average d)} ∩ (union (full d (n-j) n))ᶜ)) := by
  sorry

/-- The lower bound `B ≥ (1-o(1)) binom(m,s) h^n` for both witnesses. -/
theorem lower_count (hd : 1 ≤ d) (hj : 2 ≤ d+j) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℝ, 0 < w ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n:ℝ) * δ^2 ≤ T →
      ∀ point, (1 - ε) * ((n-j).choose (2*d+3) * mass ρ δ (five d) ^ n) ≤ missed point d j n ρ δ ∧
        (1 - ε) * ((n-j).choose (d+2) * mass ρ δ (average d) ^ n) ≤ missed point d j n ρ δ := by
  sorry

/-- The explicit lower bound `B ≥ c b^n n^s exp(-(s-g) n ρ - C (1 + n ρ²))` for both witnesses. -/
theorem lower (hd : 1 ≤ d) (hj : 2 ≤ d+j) (T : ℝ) : ∃ c C w : ℝ, 0 < c ∧ 0 < C ∧ 0 < w ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n:ℝ) * δ^2 ≤ T → ∀ point,
      bound d n (2*d+3) (3/2) c C ρ ≤ missed point d j n ρ δ ∧
      bound d n (d+2) 2 c C ρ ≤ missed point d j n ρ δ := by
  sorry

/-- The sum over copy systems in the two ranges of `l = n ρ`, and the quotients of the two
lower bounds by it. -/
theorem compare (hn : 1 ≤ n) (l : ℝ) :
    (l ≤ Real.log n → copySum d n l ≤ (d+1) * (n * Real.exp (-l)) ^ (2*d+2)) ∧
    (Real.log n ≤ l → copySum d n l ≤ (d+1) * (n * Real.exp (-l)) ^ (d+2)) ∧
    (n:ℝ) ^ (2*d+3) * Real.exp (-(((2*d+3 : ℕ) - 3/2 : ℝ) * l)) =
      (n * Real.exp (-l)) ^ (2*d+2) * (n * Real.exp (l/2)) ∧
    (n:ℝ) ^ (d+2) * Real.exp (-(((d+2 : ℕ) - 2 : ℝ) * l)) =
      (n * Real.exp (-l)) ^ (d+2) * Real.exp (2*l) := by
  sorry

/-- The two quotients diverge, `n ρ² ≤ (log n)²/n` in the first range, the lower bound has
nth root tending to b, and it dominates `(b')^n`. All this holds along sequences which switch
between the two ranges. -/
theorem diverge {ρ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ ρ n) (hρ : Tendsto ρ atTop (𝓝 0)) {c : ℝ} (hc : 0 < c)
    (C : ℝ) :
    (∀ n : ℕ, 1 ≤ n → n * ρ n ≤ Real.log n → n * ρ n ^ 2 ≤ Real.log n ^ 2 / n) ∧
    Tendsto (fun n : ℕ => if n * ρ n ≤ Real.log n
      then n * Real.exp (n * ρ n / 2 - C * (1 + n * ρ n ^ 2))
      else Real.exp (2 * (n * ρ n) - C * (1 + n * ρ n ^ 2))) atTop atTop ∧
    Tendsto (fun n : ℕ => switched d n c C (ρ n) ^ (1/(n:ℝ))) atTop (𝓝 ((1/2)^(d+1))) ∧
    ∀ b', 0 < b' → b' < (1/2)^(d+1) →
      Tendsto (fun n : ℕ => b' ^ n / switched d n c C (ρ n)) atTop (𝓝 0) := by
  sorry

/-- The comparison of the two bounds: a lower bound for B of the above form is eventually
valid, and Z is of smaller order than this bound. -/
theorem closing (hd : 1 ≤ d) (hj : 2 ≤ d+j) {ρ δ : ℕ → ℝ} (R : Regime ρ δ) :
    ∃ c C : ℝ, 0 < c ∧ (∀ᶠ n : ℕ in atTop, ∀ point,
        0 < switched d n c C (ρ n) ∧ switched d n c C (ρ n) ≤ missed point d j n (ρ n) (δ n)) ∧
      Tendsto (fun n => overlap d j n (ρ n) (δ n) / switched d n c C (ρ n)) atTop (𝓝 0) := by
  sorry

end FiniteMath.Verification.ExpansionSuppBounds
