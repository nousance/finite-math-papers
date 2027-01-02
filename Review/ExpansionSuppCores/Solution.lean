module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic
public import Review.ExpansionSuppProof.CoreShapes
public import Review.ExpansionSuppProof.Coefficients
public import Review.ExpansionSuppProof.Types

/-! # The cores of listed spaces and the count of distinct systems

The spaces of relations above half the leading fair mass are classified by a core and by
signed copies. This is Theorem B of the supplement with its table of cores, the support
bound, and the combined coefficients at deficiency two and three.
-/

@[expose] public section

noncomputable section
namespace FiniteMath.Verification.ExpansionSuppCores

open Module Finset
open scoped Classical

/-- A space of relations between m coordinates. -/
abbrev Plane (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m d : ℕ}

def sign (b : Bool) : ℝ := if b then 1 else -1

def Satisfies (H : Plane m) (x : Fin m → ℝ) : Prop := ∀ u ∈ H, ∑ i, u i * x i = 0

/-- The probability that fair random signs satisfy every relation in H. -/
def mass (H : Plane m) : ℝ :=
  (univ.filter fun x : Fin m → Bool => Satisfies H fun i => sign (x i)).card / 2 ^ m

/-- The fair mass, normalized by the largest mass in this dimension. -/
def beta (H : Plane m) : ℝ := 2 ^ finrank ℝ H * mass H

/-- The spaces of dimension d above half the leading mass. -/
def listed (m d : ℕ) : Set (Plane m) := {H | finrank ℝ H = d ∧ 1/2 < beta H}

/-- Coordinates which occur in some relation. -/
def active (H : Plane m) : Finset (Fin m) := univ.filter fun i => ∃ u ∈ H, u i ≠ 0

/-- Two coordinates agree up to a fixed sign on every solution. -/
def Same (H : Plane m) (i j : Fin m) : Prop := ∃ b, ∀ x, Satisfies H x → x i = sign b * x j

/-- The least index of each class of coordinates. -/
def reps (H : Plane m) : Finset (Fin m) := univ.filter fun i => ∀ j, Same H i j → i ≤ j

/-- The class of i is absent from the remaining equations: it can be changed alone. -/
def Loose (H : Plane m) (i : Fin m) : Prop :=
  ∃ x, Satisfies H x ∧ x i ≠ 0 ∧ ∀ j, ¬ Same H i j → x j = 0

/-- The number K of classes, and the number s of classes in the core. -/
def classes (H : Plane m) : ℕ := (reps H).card
def used (H : Plane m) : ℕ := ((reps H).filter fun i => ¬ Loose H i).card

/-- A core has no two equivalent coordinates and uses all of them. -/
def Core (H : Plane m) : Prop := (∀ i, i ∈ active H) ∧ ∀ i j, Same H i j → i = j

/-- The rows of the table of cores: no equation, one circuit on 4, 6 or 8 labels,
two disjoint 4-circuits, two 4-circuits meeting at one index, and equal signed sums
on t + 3 pairs. -/
inductive Row
  | empty
  | circuit (h : Fin 3)
  | apart
  | meeting
  | pairs (t : ℕ)

namespace Row

/-- The columns r, s, β and U of the table. -/
def rank : Row → ℕ
  | empty => 0
  | circuit _ => 1
  | apart => 2
  | meeting => 2
  | pairs t => t + 2

def size : Row → ℕ
  | empty => 0
  | circuit h => 2 * (h.val + 2)
  | apart => 8
  | meeting => 7
  | pairs t => 2 * (t + 3)

def beta : Row → ℝ
  | empty => 1
  | circuit h => ((2 * (h.val + 2)).choose (h.val + 2) : ℝ) / 2 ^ (2 * (h.val + 2) - 1)
  | apart => 9 / 16
  | meeting => 9 / 16
  | pairs t => 1 / 2 + 1 / 2 ^ (t + 3)

def number : Row → ℕ
  | empty => 1
  | circuit h => 2 ^ (2 * (h.val + 2) - 1)
  | apart => 35 * 2 ^ 6
  | meeting => 70 * 2 ^ 6
  | pairs t => (2 * (t + 3)).factorial / (2 ^ (t + 3) * (t + 3).factorial) * 2 ^ (2 * (t + 3) - 1)

/-- The rows with at most d equations. -/
def upTo (d : ℕ) : Finset Row :=
  ({empty, circuit 0, circuit 1, circuit 2, apart, meeting} ∪ (range d).image pairs).filter
    fun R => R.rank ≤ d

end Row

/-- The signed sum of the coordinates in A. -/
def circuit (A : Finset (Fin m)) (b : Fin m → Bool) : Fin m → ℝ :=
  fun i => if i ∈ A then sign (b i) else 0

/-- The equations named in the first column of the table. The pairs are given by a
fixed-point-free involution f. -/
def Shape : (R : Row) → Plane R.size → Prop
  | .empty, H => H = ⊥
  | .circuit _, H => ∃ b, H = Submodule.span ℝ {circuit univ b}
  | .apart, H => ∃ A b, A.card = 4 ∧ H = Submodule.span ℝ {circuit A b, circuit Aᶜ b}
  | .meeting, H => ∃ A B b, A.card = 4 ∧ B.card = 4 ∧ (A ∩ B).card = 1 ∧
      H = Submodule.span ℝ {circuit A b, circuit B b}
  | .pairs t, H => ∃ (f : Fin (2 * (t + 3)) → Fin (2 * (t + 3))) (b : _ → Bool),
      (∀ i, f (f i) = i ∧ f i ≠ i) ∧
      H = Submodule.span ℝ (Set.range fun p : _ × _ =>
        circuit {p.1, f p.1} b - circuit {p.2, f p.2} b)

/-- The one-side count of Theorem B, with K = m - d + r classes. -/
def count (m d : ℕ) (R : Row) : ℕ :=
  Nat.stirlingSecond m (m - d + R.rank) * 2 ^ (d - R.rank) *
    (m - d + R.rank).choose R.size * R.number

/-- One side for a rectangle and two for a square. -/
def sides (m n : ℕ) : ℝ := if m = n then 2 else 1

/-- The same rows in the library. -/
def Row.old : Row → FiniteMath.Boundary.Expansion.Supp.Row
  | .empty => .empty
  | .circuit h => .circuit h
  | .apart => .apart
  | .meeting => .meeting
  | .pairs t => .pairs t

theorem Row.old_rank (R : Row) : R.old.rank = R.rank := by cases R <;> rfl
theorem Row.old_size (R : Row) : R.old.size = R.size := by cases R <;> rfl
theorem Row.old_beta (R : Row) : R.old.mass = R.beta := by cases R <;> rfl
theorem Row.old_number (R : Row) : R.old.number = R.number := by cases R <;> rfl

theorem Row.old_injective : Function.Injective Row.old := by
  intro R Q h
  cases R <;> cases Q <;> simp_all [Row.old]

theorem Row.old_surjective (Q : FiniteMath.Boundary.Expansion.Supp.Row) : ∃ R : Row, R.old = Q := by
  cases Q with
  | empty => exact ⟨.empty, rfl⟩
  | circuit h => exact ⟨.circuit h, rfl⟩
  | apart => exact ⟨.apart, rfl⟩
  | meeting => exact ⟨.meeting, rfl⟩
  | pairs t => exact ⟨.pairs t, rfl⟩

theorem shape_old (R : Row) (H : Plane R.size) :
    Shape R H ↔ FiniteMath.Boundary.Expansion.Supp.perp H ∈ FiniteMath.Boundary.Expansion.Supp.cores R.size R.rank := by
  cases R with
  | empty => exact FiniteMath.Boundary.Expansion.Supp.C.empty_iff H
  | circuit h => exact FiniteMath.Boundary.Expansion.Supp.C.circuit_iff h H
  | apart => exact FiniteMath.Boundary.Expansion.Supp.C.apart_iff H
  | meeting => exact FiniteMath.Boundary.Expansion.Supp.C.meeting_iff H
  | pairs t => exact FiniteMath.Boundary.Expansion.Supp.C.pairs_iff t H

theorem listed_old {H : Plane m} : H ∈ listed m d ↔
    FiniteMath.Boundary.Expansion.Supp.perp H ∈ FiniteMath.Boundary.Expansion.Correction.strict m d := FiniteMath.Boundary.Expansion.Supp.C.mem_listed

theorem core_old {s r : ℕ} (H : Plane s) :
    Core H ∧ H ∈ listed s r ↔ FiniteMath.Boundary.Expansion.Supp.perp H ∈ FiniteMath.Boundary.Expansion.Supp.cores s r := by
  rw [FiniteMath.Boundary.Expansion.Supp.mem_cores_strict, listed_old, and_comm]
  exact and_congr_right fun _ => FiniteMath.Boundary.Expansion.Supp.C.core_iff H

theorem beta_old {H : Plane m} (h : H ∈ listed m d) :
    beta H = 2 ^ d * FiniteMath.Boundary.Expansion.fair (FiniteMath.Boundary.Expansion.Supp.perp H) := by
  rw [← h.1]
  rfl

theorem ncard_old (A : Finset (FiniteMath.Boundary.Core.Space m)) {X : Set (Plane m)}
    (h : ∀ H, H ∈ X ↔ FiniteMath.Boundary.Expansion.Supp.perp H ∈ A) : X.ncard = A.card := by
  rw [← FiniteMath.Boundary.Expansion.Supp.C.ncard_perp A]
  congr 1
  exact Set.ext h

theorem beta_count (x : ℝ) : {H ∈ listed m d | beta H = x}.ncard =
    ((FiniteMath.Boundary.Expansion.Correction.strict m d).filter fun V =>
      2 ^ d * FiniteMath.Boundary.Expansion.fair V = x).card :=
  ncard_old _ fun H => by
    rw [Finset.mem_filter, ← listed_old]
    exact and_congr_right fun h => by rw [beta_old h]

theorem count_old (R : Row) : count m d R = Nat.stirlingSecond m (m - d + R.old.rank) *
    2 ^ (d - R.old.rank) * (m - d + R.old.rank).choose R.old.size * R.old.number := by
  rw [count, R.old_rank, R.old_size, R.old_number]

theorem mem_upTo_old (R : Row) : R ∈ Row.upTo d ↔ R.rank ≤ d := by
  rw [Row.upTo, Finset.mem_filter]
  refine and_iff_right_of_imp fun h => ?_
  cases R with
  | circuit i => fin_cases i <;> simp
  | pairs t =>
    refine Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr ?_))
    change t + 2 ≤ d at h
    omega
  | _ => simp

theorem rows_old : FiniteMath.Boundary.Expansion.Supp.rows d = (Row.upTo d).image Row.old := by
  ext Q
  rw [FiniteMath.Boundary.Expansion.Supp.mem_rows, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨R, rfl⟩ := Row.old_surjective Q
    exact ⟨R, (mem_upTo_old R).mpr (R.old_rank ▸ h), rfl⟩
  · rintro ⟨R, h, rfl⟩
    exact R.old_rank.symm ▸ (mem_upTo_old R).mp h

theorem sum_listed (f : ℝ → ℝ) : ∑ᶠ H ∈ listed m d, f (mass H) =
    ∑ V ∈ FiniteMath.Boundary.Expansion.Correction.strict m d,
      f (FiniteMath.Boundary.Expansion.fair V) := by
  let A := (FiniteMath.Boundary.Expansion.Correction.strict m d).image
    (FiniteMath.Boundary.Expansion.Supp.perp : FiniteMath.Boundary.Core.Space m → Plane m)
  have hA : listed m d = (A : Set (Plane m)) := by
    ext H
    rw [listed_old, Finset.mem_coe, Finset.mem_image]
    constructor
    · exact fun h => ⟨_, h, FiniteMath.Boundary.Expansion.Supp.perp_perp H⟩
    · rintro ⟨V, h, rfl⟩
      rwa [FiniteMath.Boundary.Expansion.Supp.perp_perp]
  rw [hA, finsum_mem_coe_finset, Finset.sum_image FiniteMath.Boundary.Expansion.Supp.perp_injective.injOn]
  refine Finset.sum_congr rfl fun V _ => ?_
  change f (FiniteMath.Boundary.Expansion.fair (FiniteMath.Boundary.Expansion.Supp.perp (FiniteMath.Boundary.Expansion.Supp.perp V))) = _
  rw [FiniteMath.Boundary.Expansion.Supp.perp_perp]

/-- The table of cores: each row consists exactly of the named equations, there are U of
them on a given set of labels, and they have the stated normalized mass. -/
theorem table (R : Row) :
    {H : Plane R.size | Core H ∧ H ∈ listed R.size R.rank} = {H | Shape R H} ∧
    {H : Plane R.size | Shape R H}.ncard = R.number ∧
    ∀ H, Shape R H → beta H = R.beta := by
  have hset : {H : Plane R.size | Core H ∧ H ∈ listed R.size R.rank} = {H | Shape R H} :=
    Set.ext fun H => (core_old H).trans (shape_old R H).symm
  refine ⟨hset, ?_, fun H hH => ?_⟩
  · rw [ncard_old _ (shape_old R), ← R.old_number, ← FiniteMath.Boundary.Expansion.Supp.card_cores, R.old_size, R.old_rank]
  · have hc := (shape_old R H).mp hH
    obtain ⟨Q, h1, h2, h3⟩ := FiniteMath.Boundary.Expansion.Supp.core_row hc
    have hQ : Q = R.old := FiniteMath.Boundary.Expansion.Supp.Row.ext_rank_size (h2.trans R.old_rank.symm)
      (h1.trans R.old_size.symm)
    rw [beta_old ((core_old H).mpr hc).2, h3, hQ, R.old_beta]

#print axioms table

/-- The table is complete, and its rows are told apart by r and s. -/
theorem complete {s : ℕ} (H : Plane s) (hc : Core H) (hb : 1/2 < beta H) :
    ∃! R : Row, R.size = s ∧ R.rank = finrank ℝ H := by
  have hc := (core_old H).mp ⟨hc, rfl, hb⟩
  obtain ⟨Q, h1, h2, -⟩ := FiniteMath.Boundary.Expansion.Supp.core_row hc
  obtain ⟨R, rfl⟩ := Row.old_surjective Q
  rw [R.old_size] at h1
  rw [R.old_rank] at h2
  refine ⟨R, ⟨h1, h2⟩, fun P hP => Row.old_injective (FiniteMath.Boundary.Expansion.Supp.Row.ext_rank_size ?_ ?_)⟩
  · rw [P.old_rank, R.old_rank, hP.2, h2]
  · rw [P.old_size, R.old_size, hP.1, h1]

#print axioms complete

/-- Every listed space has the numbers r and s of exactly one row, and its mass. -/
theorem rows (H : Plane m) (hH : H ∈ listed m d) :
    ∃ R : Row, R.rank ≤ d ∧ classes H + d = m + R.rank ∧ used H = R.size ∧
      beta H = R.beta ∧
      ∀ Q : Row, classes H + d = m + Q.rank → used H = Q.size → Q = R := by
  have hV := listed_old.mp hH
  obtain ⟨Q, h1, h2, h3, h4⟩ := FiniteMath.Boundary.Expansion.Supp.listed_row hV
  obtain ⟨R, rfl⟩ := Row.old_surjective Q
  have hk : classes H = _ := FiniteMath.Boundary.Expansion.Supp.C.classes_eq H
  have hs : used H = _ := FiniteMath.Boundary.Expansion.Supp.C.used_eq H
  refine ⟨R, R.old_rank ▸ h1, ?_, ?_, ?_, fun P hP hP' => Row.old_injective ?_⟩
  · rw [hk, h2, R.old_rank]
  · rw [hs, h3, R.old_size]
  · rw [beta_old hH, h4, R.old_beta]
  · refine FiniteMath.Boundary.Expansion.Supp.row_unique (V := FiniteMath.Boundary.Expansion.Supp.perp H) (d := d) ?_ ?_ h2 h3
    · rw [← hk, hP, P.old_rank]
    · rw [← hs, hP', P.old_size]

#print axioms rows

/-- Theorem B: the number of distinct spaces in a row. -/
theorem counts (hd : d ≤ m) (R : Row) (hr : R.rank ≤ d) :
    {H ∈ listed m d | classes H + d = m + R.rank ∧ used H = R.size}.ncard = count m d R := by
  rw [count_old, ← FiniteMath.Boundary.Expansion.Supp.card_row R.old (R.old_rank.symm ▸ hr) hd]
  refine ncard_old _ fun H => ?_
  have hk : classes H = _ := FiniteMath.Boundary.Expansion.Supp.C.classes_eq H
  have hs : used H = _ := FiniteMath.Boundary.Expansion.Supp.C.used_eq H
  rw [Finset.mem_filter, ← listed_old, R.old_rank, R.old_size, ← hk, ← hs]
  rfl

#print axioms counts

/-- The rows summed in the next statement are those with at most d equations. -/
theorem mem_upTo (R : Row) : R ∈ Row.upTo d ↔ R.rank ≤ d := by
  exact mem_upTo_old R

#print axioms mem_upTo

/-- The main sum of Theorem A for fair signs, as a sum over the table. -/
theorem fair (hd : d ≤ m) (n : ℕ) :
    sides m n * ∑ᶠ H ∈ listed m d, mass H ^ n =
      ∑ R ∈ Row.upTo d, count m d R * (sides m n * (R.beta / 2 ^ d) ^ n) := by
  rw [sum_listed fun x => x ^ n, FiniteMath.Boundary.Expansion.Supp.sum_rows hd fun x => x ^ n, rows_old,
    Finset.sum_image Row.old_injective.injOn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [count_old, R.old_beta]
  ring

#print axioms fair

/-- The support bound of Theorem A. -/
theorem support (H : Plane m) (hH : H ∈ listed m d) :
    (active H).card ≤ used H + 2 * (m - classes H) ∧
      used H + 2 * (m - classes H) ≤ 2 * d + 6 := by
  have hV := listed_old.mp hH
  have hk : classes H = _ := FiniteMath.Boundary.Expansion.Supp.C.classes_eq H
  have hs : used H = _ := FiniteMath.Boundary.Expansion.Supp.C.used_eq H
  have ha : active H = _ := FiniteMath.Boundary.Expansion.Supp.C.active_eq H
  rw [hk, hs, ha]
  exact FiniteMath.Boundary.Expansion.Supp.strict_active_split hV

#print axioms support

/-- The bound is attained by one circuit on eight labels and d - 1 further copies. -/
theorem sharp (hd : 1 ≤ d) (hm : 2 * d + 6 ≤ m) :
    ∃ H ∈ listed m d, (active H).card = 2 * d + 6 ∧ used H = 8 ∧ classes H + d = m + 1 := by
  obtain ⟨V, h1, h2, h3, h4, h5⟩ := FiniteMath.Boundary.Expansion.Supp.eight_attains hd hm
  have hH : FiniteMath.Boundary.Expansion.Supp.perp V ∈ listed m d := listed_old.mpr (by rwa [FiniteMath.Boundary.Expansion.Supp.perp_perp])
  have hk : classes (FiniteMath.Boundary.Expansion.Supp.perp V) = _ := FiniteMath.Boundary.Expansion.Supp.C.classes_eq (FiniteMath.Boundary.Expansion.Supp.perp V)
  have hs : used (FiniteMath.Boundary.Expansion.Supp.perp V) = _ := FiniteMath.Boundary.Expansion.Supp.C.used_eq (FiniteMath.Boundary.Expansion.Supp.perp V)
  have ha : active (FiniteMath.Boundary.Expansion.Supp.perp V) = _ := FiniteMath.Boundary.Expansion.Supp.C.active_eq (FiniteMath.Boundary.Expansion.Supp.perp V)
  refine ⟨FiniteMath.Boundary.Expansion.Supp.perp V, hH, ?_, ?_, ?_⟩
  · rw [ha, FiniteMath.Boundary.Expansion.Supp.perp_perp, h3]
  · rw [hs, FiniteMath.Boundary.Expansion.Supp.perp_perp, h4]
  · rw [hk, FiniteMath.Boundary.Expansion.Supp.perp_perp, h5]

#print axioms sharp

/-- The list in Theorem A is finite up to relabelling. There are finitely many planes which
use all their coordinates, and for every m each listed plane is one of them placed on some of
the m coordinates. -/
theorem types (d : ℕ) : ∃ L : Set (Σ s, Plane s), L.Finite ∧
    (∀ T ∈ L, T.1 ≤ 2 * d + 6 ∧ T.2 ∈ listed T.1 d ∧ ∀ i, i ∈ active T.2) ∧
    ∀ (m : ℕ) (H : Plane m), H ∈ listed m d → ∃ T ∈ L, ∃ e : Fin T.1 ↪ Fin m,
      ∀ x : Fin m → ℝ, Satisfies H x ↔ Satisfies T.2 (x ∘ e) := by
  exact ⟨_, FiniteMath.Boundary.Expansion.Supp.C.templates_finite d, fun _ h => h, fun _ _ h => FiniteMath.Boundary.Expansion.Supp.C.templates_cover h⟩

/-- The five coefficients at deficiency two, for one side. -/
theorem two (hm : 2 ≤ m) :
    {H ∈ listed m 2 | beta H = 1}.ncard = 12 * m.choose 4 + 4 * m.choose 3 ∧
    {H ∈ listed m 2 | beta H = 3/4}.ncard = 240 * m.choose 6 + 160 * m.choose 5 ∧
    {H ∈ listed m 2 | beta H = 5/8}.ncard =
      1792 * m.choose 8 + 1344 * m.choose 7 + 480 * m.choose 6 ∧
    {H ∈ listed m 2 | beta H = 9/16}.ncard = 2240 * m.choose 8 + 4480 * m.choose 7 ∧
    {H ∈ listed m 2 | beta H = 35/64}.ncard = 11520 * m.choose 10 + 9216 * m.choose 9 ∧
    ∀ H ∈ listed m 2, beta H = 1 ∨ beta H = 3/4 ∨ beta H = 5/8 ∨ beta H = 9/16 ∨
      beta H = 35/64 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := FiniteMath.Boundary.Expansion.Supp.two_coefficients hm
  refine ⟨by rw [beta_count, h1], by rw [beta_count, h2], by rw [beta_count, h3],
    by rw [beta_count, h4], by rw [beta_count, h5], fun H hH => ?_⟩
  rw [beta_old hH]
  exact FiniteMath.Boundary.Expansion.Supp.two_masses (listed_old.mp hH)

#print axioms two

/-- The combined coefficient of 9/16 at deficiency three, for one side. -/
theorem three (hm : 3 ≤ m) :
    {H ∈ listed m 3 | beta H = 9/16}.ncard =
      264320 * m.choose 8 + 483840 * m.choose 9 + 201600 * m.choose 10 := by
  rw [beta_count, FiniteMath.Boundary.Expansion.Supp.three_coefficient hm]

#print axioms three

end FiniteMath.Verification.ExpansionSuppCores
end
