module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.BinaryProductProof.CapacityLargest
public import Review.BinaryProductProof.CapacityWeights

@[expose] public section

/-! # Consequences of the capacity formula

`r` is the rank after bordering, `N = 2^(r-1)` and `G = N r!`. The formula itself is `formula` in
`ProductSpanning`, and the definitions up to `Delta` are the same as there. First its coefficients
`L_(x,t)` give the leading exponential terms of four sequences of Whitney numbers. Then the case
of at least five extra columns, where only stars occur. Every statement holds at every rank and
uses no computed table. -/

noncomputable section
namespace FiniteMath.Verification.ProductCapacity

open Finset Polynomial
open scoped Classical Nat Polynomial.Bivariate

/-- A zero-one matrix with distinct nonzero rows and distinct nonzero columns. -/
def Basic {i j : ℕ} (M : Matrix (Fin i) (Fin j) ℝ) : Prop :=
  (∀ x y, M x y = 0 ∨ M x y = 1) ∧ Function.Injective M.row ∧ Function.Injective M.col ∧
    (∀ x, M.row x ≠ 0) ∧ ∀ y, M.col y ≠ 0

/-- The number of zero-one vectors in the column span, zero included. -/
def capacity {i j : ℕ} (M : Matrix (Fin i) (Fin j) ℝ) : ℕ :=
  {v : Fin i → ℝ | (∀ x, v x = 0 ∨ v x = 1) ∧ v ∈ Submodule.span ℝ (Set.range M.col)}.ncard

/-- `J_d(a,b,q)` for `a, b ≥ 1`: the basic matrices with `a - 1` rows, `b - 1` columns,
rank `d` and capacity `q`. -/
def J (d a b q : ℕ) : ℕ :=
  {M : Matrix (Fin (a-1)) (Fin (b-1)) ℝ | Basic M ∧ M.rank = d ∧ capacity M = q}.ncard

abbrev Space (r : ℕ) := Fin r → ℝ

variable {r : ℕ}

def IsSign (x : ℝ) : Prop := x = 1 ∨ x = -1

def Spans (S : Finset (Space r)) : Prop := Submodule.span ℝ (S : Set (Space r)) = ⊤

/-- The projective cube: the sign vectors with last coordinate one. -/
def cube (r : ℕ) : Finset (Space r) :=
  Fintype.piFinset fun i => if i.val+1 = r then {1} else {1, -1}

/-- The first nonzero coefficient is positive. -/
def Normal (f : Space r) : Prop := ∃ i, 0 < f i ∧ ∀ j < i, f j = 0

/-- `Q(P)`: the projective forms with sign values throughout `P`. -/
def tests (P : Finset (Space r)) : Set (Space r) := {f | Normal f ∧ ∀ x ∈ P, IsSign (f ⬝ᵥ x)}

/-- `N_j(T)`: the spanning subsets of `T` with `j` elements. -/
def number (j : ℕ) (T : Set (Space r)) : ℕ :=
  {S : Finset (Space r) | (S : Set (Space r)) ⊆ T ∧ S.card = j ∧ Spans S}.ncard

/-- The coordinate forms. -/
def axes (r : ℕ) : Finset (Space r) := univ.image fun i => Pi.single i 1

/-- `D_F`: the points of the projective cube where every form in `F` is a sign. -/
def domain (F : Finset (Space r)) : Finset (Space r) :=
  (cube r).filter fun x => ∀ f ∈ F, IsSign (f ⬝ᵥ x)

/-- The sets of projective forms, other than coordinates, whose common domain spans. -/
def families (r : ℕ) : Set (Finset (Space r)) :=
  {F | (∀ f ∈ F, Normal f ∧ f ∉ axes r) ∧ Spans (domain F)}

/-- `h_F`: the equalities `x_i = ±x_j`, `i < j`, whose entire half-cube lies in `D_F`. -/
def halves (F : Finset (Space r)) : ℕ :=
  #{p : Fin r × Fin r × Bool | p.1 < p.2.1 ∧
    ∀ x ∈ cube r, x p.1 = (if p.2.2 then 1 else -1) * x p.2.1 → x ∈ domain F}

/-- `P_T(z)`: the spanning subsets of the axes and `T`, by their size beyond `r`. -/
def spanning (T : Finset (Space r)) : ℚ[X] :=
  ∑ u ∈ range (T.card+1), monomial u (number (r+u) (axes r ∪ T : Set (Space r)) : ℚ)

/-- `Δ(F)`, a polynomial in `z` (inner variable) and `y` (outer variable). -/
def Delta (F : Finset (Space r)) : ℚ[X][Y] :=
  ∑ T ∈ F.powerset, (-1)^(F.card-T.card) *
    (Y^T.card * C (C ((spanning T).eval 0)⁻¹ * spanning T))

/-- The sums below are finite. -/
theorem families_finite (r : ℕ) : (families r).Finite := by
  exact SignProjection.Spanning.families_finite r

#print axioms families_finite

/-! ## The coefficients -/

/-- `L_x(y,z)`, the coefficient of `binom(x,a)`, with the subtraction at `x = N/2`. -/
def L (r x : ℕ) : ℚ[X][Y] :=
  (∑ᶠ F ∈ {F ∈ families r | (domain F).card = x}, Delta F) -
    if 2*x = 2^(r-1) then ∑ᶠ F ∈ families r, (halves F : ℚ) • Delta F else 0

/-- `L_(x,t)(z)`, the coefficient of `y^t`. -/
def Lt (r x t : ℕ) : ℚ[X] := (L r x).coeff t

/-- The capacity formula, collected by the size `x` of the domains. -/
theorem formula_by_size {a t u : ℕ} (hr : 2 ≤ r) (ha : 15*2^(r-1) ≤ 32*a) (hu : u ≤ t) :
    (2^(r-1) * r ! * J (r-1) a (r+u) (r+t) : ℚ) / (a ! * (r+u)!) =
      ∑ x ∈ range (2^(r-1)+1) with 15*2^(r-1) ≤ 32*x, (x.choose a : ℚ) * (Lt r x t).coeff u := by
  exact SignProjection.Spanning.formula_by_size hr ha hu

#print axioms formula_by_size

/-! ## Two arrangements and two weights -/

variable {m : ℕ}

/-- A flat of the arrangement with normals `A`, given by the span of the normals of its
hyperplanes. The rank of the flat is the dimension of this span. -/
def Flat (A : Set (Fin m → ℝ)) (V : Submodule ℝ (Fin m → ℝ)) : Prop :=
  ∃ B ⊆ A, V = Submodule.span ℝ B

/-- The flats of rank `d` on exactly `q` hyperplanes. -/
def stratum (A : Set (Fin m → ℝ)) (d q : ℕ) : Set (Submodule ℝ (Fin m → ℝ)) :=
  {V | Flat A V ∧ Module.finrank ℝ V = d ∧ {v ∈ A | v ∈ V}.ncard = q}

/-- The Möbius function of the lattice of flats, from the bottom element. -/
def Mobius (A : Set (Fin m → ℝ)) (μ : Submodule ℝ (Fin m → ℝ) → ℤ) : Prop :=
  μ ⊥ = 1 ∧ ∀ V, Flat A V → V ≠ ⊥ → ∑ᶠ W ∈ {W | Flat A W ∧ W ≤ V}, μ W = 0

/-- The normals of the resonance arrangement in `ℝ^n`: all nonzero zero-one vectors. -/
def resonance (n : ℕ) : Set (Fin n → ℝ) := {v | (∀ x, v x = 0 ∨ v x = 1) ∧ v ≠ 0}

/-- The normals of the threshold arrangement in `ℝ^(n+1)`: the sign vectors, one of each pair
`±v`, which we take with last coordinate one. -/
def threshold (n : ℕ) : Set (Fin (n+1) → ℝ) := {v | (∀ x, IsSign (v x)) ∧ v (Fin.last n) = 1}

/-- Every finite arrangement has finitely many flats and one Möbius function on them. -/
theorem mobius_function {A : Set (Fin m → ℝ)} (hA : A.Finite) (nz : (0 : Fin m → ℝ) ∉ A) :
    {V | Flat A V}.Finite ∧
    ∃ μ, Mobius A μ ∧ ∀ ν, Mobius A ν → ∀ V, Flat A V → ν V = μ V := by
  obtain ⟨N, rfl⟩ := hA.exists_finset_coe
  exact SignProjection.Spanning.Arrangement.mobius_function (by simpa using nz)

#print axioms mobius_function

/-- `w(n) = ∑ c_x x^n` for every `n ≥ 0`, with finitely many bases `x`, all positive. -/
def Expansion (w : ℕ → ℚ) (c : ℕ →₀ ℚ) : Prop :=
  c 0 = 0 ∧ ∀ n, w n = c.sum fun x k => k * (x : ℚ)^n

/-- So one can speak of the coefficient of `x^n`. -/
theorem expansion_unique {w : ℕ → ℚ} {c c' : ℕ →₀ ℚ} (h : Expansion w c) (h' : Expansion w c') :
    c = c' := by
  exact SignProjection.Spanning.Expansion.unique h h'

#print axioms expansion_unique

/-- Resonance, first kind: the flats of rank `r-1` on `q-1` hyperplanes, `q = r+t`. -/
theorem resonance_first (hr : 2 ≤ r) (t : ℕ) {μ : ∀ n, Submodule ℝ (Fin n → ℝ) → ℤ}
    (hμ : ∀ n, Mobius (resonance n) (μ n)) :
    ∃ c, Expansion (fun n => ((∑ᶠ V ∈ stratum (resonance n) (r-1) (r+t-1), |μ n V| : ℤ) : ℚ)) c ∧
      ∀ x, 15*2^(r-1) ≤ 32*x → c x = x / (2^(r-1) * r !) *
        (r * (Lt r x t).eval (-1) - (derivative (Lt r x t)).eval (-1)) := by
  exact SignProjection.Spanning.resonance_first hr t hμ

#print axioms resonance_first

/-- Resonance, second kind. -/
theorem resonance_second (hr : 2 ≤ r) (t : ℕ) :
    ∃ c, Expansion (fun n => ((stratum (resonance n) (r-1) (r+t-1)).ncard : ℚ)) c ∧
      ∀ x, 15*2^(r-1) ≤ 32*x → c x = (r+t) * x / (2^(r-1) * r !) * (Lt r x t).coeff t := by
  exact SignProjection.Spanning.resonance_second hr t

#print axioms resonance_second

/-- Threshold, first kind, divided by `2^n`: the flats of rank `r` on `q = r+t` hyperplanes. -/
theorem threshold_first (hr : 2 ≤ r) (t : ℕ) {μ : ∀ n, Submodule ℝ (Fin (n+1) → ℝ) → ℤ}
    (hμ : ∀ n, Mobius (threshold n) (μ n)) :
    ∃ c, Expansion (fun n => ((∑ᶠ V ∈ stratum (threshold n) r (r+t), |μ n V| : ℤ) : ℚ) / 2^n) c ∧
      ∀ x, 15*2^(r-1) ≤ 32*x → c x = x / (2^(r-1) * r !) * (Lt r x t).eval (-1) := by
  have e := SignProjection.Spanning.half_last
  have h := SignProjection.Spanning.threshold_first hr t (μ := μ) fun n => by rw [e]; exact hμ n
  simp only [e] at h
  exact h

#print axioms threshold_first

/-- Threshold, second kind, divided by `2^n`. -/
theorem threshold_second (hr : 2 ≤ r) (t : ℕ) :
    ∃ c, Expansion (fun n => ((stratum (threshold n) r (r+t)).ncard : ℚ) / 2^n) c ∧
      ∀ x, 15*2^(r-1) ≤ 32*x → c x = x / (2^(r-1) * r !) * (Lt r x t).coeff t := by
  have h := SignProjection.Spanning.threshold_second hr t
  simp only [SignProjection.Spanning.half_last] at h
  exact h

#print axioms threshold_second

/-! ## At least five extra columns -/

/-- A star. Up to reversal its forms are `s_i x_i + s_j x_j + s_k x_k`, one for each leaf `k ∈ K`.
After a signed permutation of the coordinates they are `x_1 + x_2 + x_k`. -/
def Star (F : Finset (Space r)) (i j : Fin r) (s : Space r) (K : Finset (Fin r)) : Prop :=
  i ≠ j ∧ i ∉ K ∧ j ∉ K ∧ (∀ k, IsSign (s k)) ∧ ∀ f, f ∈ F ↔ Normal f ∧ ∃ k ∈ K,
    f = Pi.single i (s i) + Pi.single j (s j) + Pi.single k (s k) ∨
    f = -(Pi.single i (s i) + Pi.single j (s j) + Pi.single k (s k))

/-- Five or more extra forms with a spanning domain of at least `15N/32` points are a star. -/
theorem classification {F : Finset (Space r)} (hF : F ∈ families r)
    (large : 15*2^(r-1) ≤ 32*(domain F).card) (five : 5 ≤ F.card) :
    ∃ i j s K, Star F i j s K := by
  exact SignProjection.Spanning.classification hF large five

#print axioms classification

/-- Every star occurs. With `t` leaves its domain has `N/2 + N/2^(t+1)` points. From two leaves on
it contains exactly one half-cube. -/
theorem star_domain {F : Finset (Space r)} {i j : Fin r} {s : Space r} {K : Finset (Fin r)}
    (h : Star F i j s K) : F ∈ families r ∧ F.card = K.card ∧ F.card ≤ r-2 ∧
      2^(F.card+1) * (domain F).card = 2^(r-1) * (2^F.card + 1) ∧ (2 ≤ F.card → halves F = 1) := by
  have h : SignProjection.Spanning.Star F i j s K := h
  have size := h.card_le
  rw [← h.card_eq] at size
  exact ⟨h.family, h.card_eq, by omega, h.domain_card, h.halves_eq⟩

#print axioms star_domain

/-- The spanning subsets `S` of the axes and a star. Pair the two core axes, and each leaf `k`
with its form, the one in `F` with `f k ≠ 0`. Then `S` has every unused axis, at least one
member of each pair, and both members of some pair. -/
theorem star_subsets {F S : Finset (Space r)} {i j : Fin r} {s : Space r} {K : Finset (Fin r)}
    (h : Star F i j s K) (hS : S ⊆ axes r ∪ F) :
    Spans S ↔ (∀ l ∉ K, l ≠ i → l ≠ j → Pi.single l 1 ∈ S) ∧
      (Pi.single i 1 ∈ S ∨ Pi.single j 1 ∈ S) ∧
      (∀ k ∈ K, Pi.single k 1 ∈ S ∨ ∃ f ∈ S, f ∈ F ∧ f k ≠ 0) ∧
      ((Pi.single i 1 ∈ S ∧ Pi.single j 1 ∈ S) ∨
        ∃ k ∈ K, Pi.single k 1 ∈ S ∧ ∃ f ∈ S, f ∈ F ∧ f k ≠ 0) := by
  exact SignProjection.Spanning.Star.subsets h hS

#print axioms star_subsets

/-- `z P_T(z) = (2+z)^(t+1) - 2^(t+1)` for a star `T` with `t` leaves. -/
theorem star_polynomial {F : Finset (Space r)} {i j : Fin r} {s : Space r} {K : Finset (Fin r)}
    (h : Star F i j s K) :
    X * spanning F = (2+X)^(F.card+1) - 2^(F.card+1) := by
  exact SignProjection.Spanning.Star.polynomial h

#print axioms star_polynomial

/-- `A_t`, with `h = N/2`. It is zero for `t > r-2`. -/
def A (r a t : ℕ) : ℚ :=
  2^(t+1) * r.choose 2 * (r-2).choose t * ∑ j ∈ range (r-2-t+1), (-2)^j * (r-2-t).choose j *
    (((2^(r-2) + 2^(r-2)/2^(t+j)).choose a : ℚ) - (2^(r-2)).choose a)

/-- The spanning sets of `a` points with exactly `t ≥ 5` extra forms. -/
theorem exact_count {a t : ℕ} (hr : 2 ≤ r) (ha : 15*2^(r-1) ≤ 32*a) (ht : 5 ≤ t) :
    (#{P ∈ (cube r).powersetCard a | Spans P ∧ (tests P).ncard = r+t} : ℚ) = A r a t := by
  exact SignProjection.Spanning.exact_count hr ha ht

#print axioms exact_count

/-- The left side of the capacity formula for `t ≥ 5`. -/
theorem formula_five {a t u : ℕ} (hr : 2 ≤ r) (ha : 15*2^(r-1) ≤ 32*a) (ht : 5 ≤ t)
    (hu : u ≤ t) :
    (2^(r-1) * r ! * J (r-1) a (r+u) (r+t) : ℚ) / (a ! * (r+u)!) =
      A r a t * (t.choose u / ((u+1) * 2^u)) := by
  exact SignProjection.Spanning.formula_five hr ha ht hu

#print axioms formula_five

/-- For `r ≥ 7` the largest capacity over all `a ≥ 15N/32` is `2r-2`. -/
theorem largest_capacity (hr : 7 ≤ r) :
    IsGreatest {q | ∃ a b, 15*2^(r-1) ≤ 32*a ∧ J (r-1) a b q ≠ 0} (2*r-2) := by
  exact SignProjection.Spanning.largest hr

#print axioms largest_capacity

/-- In this range it occurs exactly up to `N/2 + 1` types of rows. -/
theorem largest_sizes (hr : 7 ≤ r) {a : ℕ} (ha : 15*2^(r-1) ≤ 32*a) :
    (∃ b, J (r-1) a b (2*r-2) ≠ 0) ↔ a ≤ 2^(r-2) + 1 := by
  exact SignProjection.Spanning.sizes hr ha

#print axioms largest_sizes

/-- Rank seven: twelve types of columns can be available with at most 33 observed types of rows.
Among the sizes `a ≥ 30` these are 30, 31, 32 and 33. -/
theorem rank_seven : (∀ a b, J 6 a b 12 ≠ 0 → a ≤ 33) ∧
    ∀ a, 30 ≤ a → ((∃ b, J 6 a b 12 ≠ 0) ↔ a = 30 ∨ a = 31 ∨ a = 32 ∨ a = 33) := by
  exact SignProjection.Spanning.rank_seven

#print axioms rank_seven

end FiniteMath.Verification.ProductCapacity
