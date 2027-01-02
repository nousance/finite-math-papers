module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic

@[expose] public section

/-! # Binary sections, pairs of forms, and planes at the cutoff

Three finite steps of the supplement to Paper 4. The sign vectors in a space of dimension k
correspond to the binary vectors in a space of dimension k - 1 with one coordinate less.
Two signed sums with 3, 5 or 7 terms have the joint success fractions of a table. At half of
the leading mass there are uncountably many planes of relations. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionSuppSpaces

open Module Finset
open scoped Classical

/-- A plane of relations between m coordinates. -/
abbrev Plane (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m k d : ℕ}

def sign (b : Bool) : ℝ := if b then 1 else -1
def bit (b : Bool) : ℝ := if b then 1 else 0

def Satisfies (H : Plane m) (x : Fin m → ℝ) : Prop := ∀ u ∈ H, ∑ i, u i * x i = 0

/-- The space of all vectors which satisfy every relation in H. -/
def solutions (H : Plane m) : Submodule ℝ (Fin m → ℝ) where
  carrier := {x | Satisfies H x}
  zero_mem' := by intro u _; simp
  add_mem' := by
    intro x y hx hy u hu
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    rw [hx u hu, hy u hu, add_zero]
  smul_mem' := by
    intro c x hx u hu
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
    rw [← mul_sum, hx u hu, mul_zero]

/-- The sign vectors in V and the binary vectors in V. -/
def signs (V : Submodule ℝ (Fin m → ℝ)) : Finset (Fin m → Bool) :=
  univ.filter fun x => (fun i => sign (x i)) ∈ V
def bits (V : Submodule ℝ (Fin m → ℝ)) : Finset (Fin m → Bool) :=
  univ.filter fun x => (fun i => bit (x i)) ∈ V

/-- The probability that fair random signs satisfy every relation in H. -/
def mass (H : Plane m) : ℝ := (univ.filter fun x : Fin m → Bool => Satisfies H fun i => sign (x i)).card / 2 ^ m

/-- The fair mass, normalized by the largest mass in this dimension. -/
def beta (H : Plane m) : ℝ := 2 ^ finrank ℝ H * mass H

/-! ## Binary sections -/

/-- Reversal of the coordinates i with `e i = false`. -/
def flip (e : Fin m → Bool) (V : Submodule ℝ (Fin m → ℝ)) : Submodule ℝ (Fin m → ℝ) where
  carrier := {x | (fun i => sign (e i) * x i) ∈ V}
  zero_mem' := by
    have : (fun i => sign (e i) * (0 : Fin m → ℝ) i) = 0 := by funext i; simp
    rw [Set.mem_ofPred_eq, this]
    exact V.zero_mem
  add_mem' := by
    intro x y hx hy
    have : (fun i => sign (e i) * (x + y) i) = (fun i => sign (e i) * x i) + fun i => sign (e i) * y i := by
      funext i; simp [mul_add]
    rw [Set.mem_ofPred_eq, this]
    exact V.add_mem hx hy
  smul_mem' := by
    intro c x hx
    have : (fun i => sign (e i) * (c • x) i) = c • fun i => sign (e i) * x i := by
      funext i; simp [mul_left_comm]
    rw [Set.mem_ofPred_eq, this]
    exact V.smul_mem c hx

/-- The vector y with a last coordinate zero. -/
def pad (y : Fin m → ℝ) : Fin (m+1) → ℝ := Fin.snoc y 0

/-- The space W of the paper: all y such that (y,0) lies in V. -/
def slice (V : Submodule ℝ (Fin (m+1) → ℝ)) : Submodule ℝ (Fin m → ℝ) where
  carrier := {y | pad y ∈ V}
  zero_mem' := by
    have : pad (0 : Fin m → ℝ) = 0 := by funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [pad]
    rw [Set.mem_ofPred_eq, this]
    exact V.zero_mem
  add_mem' := by
    intro x y hx hy
    have : pad (x + y) = pad x + pad y := by
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [pad]
    rw [Set.mem_ofPred_eq, this]
    exact V.add_mem hx hy
  smul_mem' := by
    intro c x hx
    have : pad (c • x) = c • pad x := by funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [pad]
    rw [Set.mem_ofPred_eq, this]
    exact V.smul_mem c hx

/-- The lift of W: adjoin the all-ones vector to `W × {0}`. -/
def lift (W : Submodule ℝ (Fin m → ℝ)) : Submodule ℝ (Fin (m+1) → ℝ) :=
  Submodule.span ℝ (insert 1 (pad '' (W : Set (Fin m → ℝ))))

/-! ## Pairs of forms -/

/-- `D_s(u) = 2^(-s) binom(s, (s+u)/2)`, and zero when the binomial is invalid. -/
def D (s : ℕ) (u : ℤ) : ℝ :=
  if Even (s + u) ∧ 0 ≤ s + u then (s.choose ((s + u) / 2).toNat : ℝ) / 2 ^ s else 0

def T (i : ℕ) (z : ℤ) : ℝ := D i (1 - z) + D i (-1 - z)

/-- A signed sum of some of the free coordinates, given by its coefficients. -/
def Form (a : Fin m → ℝ) : Prop := ∀ i, a i = 0 ∨ a i = 1 ∨ a i = -1

def support (a : Fin m → ℝ) : Finset (Fin m) := univ.filter fun i => a i ≠ 0

/-- A form succeeds when its value is again a sign. -/
def Succeeds (a : Fin m → ℝ) (x : Fin m → Bool) : Prop :=
  ∑ i, a i * sign (x i) = 1 ∨ ∑ i, a i * sign (x i) = -1

/-- The fraction of sign vectors on which both forms succeed. -/
def joint (a b : Fin m → ℝ) : ℝ := (univ.filter fun x => Succeeds a x ∧ Succeeds b x).card / 2 ^ m

/-- The table of pairs of forms with u and v terms. Entry number h is for overlap h. -/
def entries : ℕ → ℕ → List ℝ
  | 3, 3 => [9/16, 9/16, 5/8]
  | 3, 5 => [15/32, 15/32, 1/2, 9/16]
  | 3, 7 => [105/256, 105/256, 55/128, 15/32]
  | 5, 5 => [25/64, 25/64, 13/32, 7/16, 1/2]
  | 5, 7 => [175/512, 175/512, 45/128, 95/256, 13/32, 15/32]
  | 7, 7 => [1225/4096, 1225/4096, 625/2048, 325/1024, 173/512, 95/256, 55/128]
  | _, _ => []

/-- The pairs of lengths in the table. -/
def lengths : Finset (ℕ × ℕ) := {(3, 3), (3, 5), (3, 7), (5, 5), (5, 7), (7, 7)}

/-! ## Planes at the cutoff -/

/-- The first row is the relation `t x₀ + (1-t) x₁ = x₂`. The other d - 1 rows are the signed pairs
`x₃ = ± x₄`, `x₅ = ± x₆`, and so on, with the signs b. -/
def rows (m d : ℕ) (b : Fin d → Bool) (t : ℝ) (i : Fin d) (k : Fin m) : ℝ :=
  if i.val = 0 then if k.val = 0 then t else if k.val = 1 then 1 - t else if k.val = 2 then -1 else 0
  else if k.val = 2 * i.val + 1 then 1 else if k.val = 2 * i.val + 2 then - sign (b i) else 0

def family (m d : ℕ) (b : Fin d → Bool) (t : ℝ) : Plane m :=
  Submodule.span ℝ (Set.range (rows m d b t))

/-- The normalized mass is the fraction of signs in the space V of solutions, relative to
`2^(dim V)`. -/
theorem fraction (H : Plane m) : finrank ℝ (solutions H) + finrank ℝ H = m ∧
    beta H = (signs (solutions H)).card / 2 ^ finrank ℝ (solutions H) := by
  sorry

/-- Above the cutoff there is a successful sign vector. -/
theorem successful (H : Plane m) (hH : 1/2 < beta H) : (signs (solutions H)).Nonempty := by
  sorry

/-- Flipping by a sign vector in V puts the all-ones vector into the space. Dimension and
number of signs do not change. -/
theorem flips (V : Submodule ℝ (Fin m → ℝ)) (e : Fin m → Bool) (he : e ∈ signs V) :
    1 ∈ flip e V ∧ finrank ℝ (flip e V) = finrank ℝ V ∧
      (signs (flip e V)).card = (signs V).card := by
  sorry

/-- If V contains the all-ones vector, the map `x ↦ (1+x)/2` identifies its sign vectors with
its binary vectors, and complementation preserves the binary vectors. -/
theorem halves (V : Submodule ℝ (Fin m → ℝ)) (h1 : 1 ∈ V) (x : Fin m → Bool) :
    (fun i => (1 + sign (x i)) / 2) = (fun i => bit (x i)) ∧ (x ∈ signs V ↔ x ∈ bits V) ∧
      ((fun i => !x i) ∈ bits V ↔ x ∈ bits V) := by
  sorry

/-- The binary vectors of V which end in zero form the binary section of W. Its dimension is
one less, its size is half, and the normalized fraction is the same. -/
theorem sections (V : Submodule ℝ (Fin (m+1) → ℝ)) (h1 : 1 ∈ V) :
    (∀ y : Fin m → Bool, Fin.snoc y false ∈ bits V ↔ y ∈ bits (slice V)) ∧
      finrank ℝ (slice V) + 1 = finrank ℝ V ∧ (signs V).card = 2 * (bits (slice V)).card ∧
      ((signs V).card : ℝ) / 2 ^ finrank ℝ V = (bits (slice V)).card / 2 ^ finrank ℝ (slice V) := by
  sorry

/-- Slicing and lifting are inverse to each other. -/
theorem lifts : (∀ W : Submodule ℝ (Fin m → ℝ), 1 ∈ lift W ∧ slice (lift W) = W) ∧
    ∀ V : Submodule ℝ (Fin (m+1) → ℝ), 1 ∈ V → lift (slice V) = V := by
  sorry

/-- The nonzero sizes of sign sections are twice the sizes of the binary sections in one
dimension less. -/
theorem sizes (m k : ℕ) :
    {c | ∃ V : Submodule ℝ (Fin (m+1) → ℝ), finrank ℝ V = k + 1 ∧ (signs V).Nonempty ∧
      c = (signs V).card} =
    {c | ∃ W : Submodule ℝ (Fin m → ℝ), finrank ℝ W = k ∧ c = 2 * (bits W).card} := by
  sorry

/-- For a plane of relations above the cutoff, β is the fraction of binary vectors in a space W
with one coordinate and one dimension less. -/
theorem correspondence (H : Plane (m+1)) (hH : 1/2 < beta H) :
    ∃ (e : Fin (m+1) → Bool) (W : Submodule ℝ (Fin m → ℝ)), flip e (solutions H) = lift W ∧
      finrank ℝ W + 1 + finrank ℝ H = m + 1 ∧ beta H = (bits W).card / 2 ^ finrank ℝ W := by
  sorry

/-- The joint success fraction of two forms which agree on their common support up to one sign.
Here u and v are their numbers of terms and h is the overlap. -/
theorem formula {a b : Fin m → ℝ} (ha : Form a) (hb : Form b) (c : Bool)
    (hab : ∀ i ∈ support a ∩ support b, b i = sign c * a i) :
    let u := (support a).card
    let v := (support b).card
    let h := (support a ∩ support b).card
    joint a b = ∑ z ∈ Icc (-(h : ℤ)) h, D h z * T (u - h) z * T (v - h) z := by
  sorry

/-- The table. The overlap of two distinct supports always has an entry. -/
theorem pairs {a b : Fin m → ℝ} (ha : Form a) (hb : Form b) (c : Bool)
    (hab : ∀ i ∈ support a ∩ support b, b i = sign c * a i) (hne : support a ≠ support b)
    (hl : ((support a).card, (support b).card) ∈ lengths) :
    (entries (support a).card (support b).card)[(support a ∩ support b).card]? =
      some (joint a b) := by
  sorry

/-- Every entry of the table occurs for two forms with distinct supports. -/
theorem occurring (u v h : ℕ) (hl : (u, v) ∈ lengths) (hh : h < (entries u v).length) :
    ∃ (m : ℕ) (a b : Fin m → ℝ), Form a ∧ Form b ∧ (∀ i ∈ support a ∩ support b, b i = a i) ∧
      support a ≠ support b ∧ (support a).card = u ∧ (support b).card = v ∧
      (support a ∩ support b).card = h := by
  sorry

/-- The planes of the family have half of the leading mass. The sign vectors which satisfy them
do not depend on t. -/
theorem cutoff (hd : 1 ≤ d) (hm : 2 * d + 1 ≤ m) (b : Fin d → Bool) {t : ℝ} (h0 : 0 < t)
    (h1 : t < 1) :
    finrank ℝ (family m d b t) = d ∧ mass (family m d b t) = (1/2) ^ (d+1) ∧
      beta (family m d b t) = 1/2 ∧
      ∀ x : Fin m → Bool, Satisfies (family m d b t) (fun i => sign (x i)) ↔
        ∀ i j : Fin m, (i.val < 2 ∧ j.val = 2 → x i = x j) ∧
          ∀ l : Fin d, 1 ≤ l.val → i.val = 2 * l.val + 1 → j.val = 2 * l.val + 2 →
            sign (x i) = sign (b l) * sign (x j) := by
  sorry

/-- The rows depend continuously on t, and different t give different planes. -/
theorem varying (hd : 1 ≤ d) (hm : 2 * d + 1 ≤ m) (b : Fin d → Bool) :
    Continuous (rows m d b) ∧ Set.InjOn (family m d b) (Set.Ioo 0 1) := by
  sorry

/-- With the weak inequality there are uncountably many planes, already on 2d + 1 coordinates.
With the strict one there are finitely many. -/
theorem uncountable (hd : 1 ≤ d) :
    (2 * d + 1 ≤ m → ¬ {H : Plane m | finrank ℝ H = d ∧ 1/2 ≤ beta H}.Countable) ∧
      {H : Plane m | finrank ℝ H = d ∧ 1/2 < beta H}.Finite := by
  sorry

end FiniteMath.Verification.ExpansionSuppSpaces
end
