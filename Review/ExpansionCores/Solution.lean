module

public import Review.ExpansionProof.LiftSix
public import Review.ExpansionProof.SixLabelCharacterization

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification

open Module Finset
open scoped Classical

namespace SignCores

/-- An allowed space on m labelled coordinates. Its codimension is the
dimension of the relation space. -/
abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m : ℕ}

/-- The accepted sign vectors span the space and attain half the maximal
sign count in its dimension, equivalently fair mass 2^(-(d+1)). -/
def HalfSection (d : ℕ) (V : Space m) : Prop :=
  Submodule.span ℝ {x : Fin m → ℝ | x ∈ V ∧ ∀ i, x i = 1 ∨ x i = -1} = V ∧
  finrank ℝ V + d = m ∧
  2 * ((univ : Finset (Fin m → Bool)).filter fun y =>
    (fun i => if y i then (1 : ℝ) else -1) ∈ V).card = 2 ^ finrank ℝ V

/-- Every label is active and distinct coordinate functions never agree
on the whole space, even after a sign change. -/
def IsCore (r : ℕ) (V : Space m) : Prop :=
  HalfSection r V ∧ (∀ i, Pi.single i (1 : ℝ) ∉ V) ∧
    ∀ i j, ((∀ x ∈ V, x i = x j) ∨ (∀ x ∈ V, x i = -x j)) → i = j

/-- Each triple gives the reduced defect, number of active labels and
count on that fixed labelled set, including orientations. -/
def rows : List (ℕ × ℕ × ℕ) :=
  [(1, 5, 80), (2, 6, 1440), (3, 7, 13440), (4, 8, 26880),
   (2, 8, 26880), (3, 8, 161280)]

/-- A lift uses m−d+r blocks, signs for the d−r deleted members and
a choice of s active representatives. -/
def liftCount (m d : ℕ) : ℕ :=
  (rows.map fun (r, s, u) =>
    if r ≤ d then 2 ^ (d - r) * Nat.stirlingSecond m (m - d + r) *
      ((m - d + r).choose s * u) else 0).sum

end SignCores

open SignCores

namespace SignCores

variable {m : ℕ}

private theorem realSigns (V : Space m) :
    {x : Fin m → ℝ | x ∈ V ∧ ∀ i, x i = 1 ∨ x i = -1} =
      Core.signs '' (Core.accepted V : Set (Fin m → Bool)) := by
  ext x
  constructor
  · rintro ⟨hx, hs⟩
    let y : Fin m → Bool := fun i => decide (x i = 1)
    have he : Core.signs y = x := by
      funext i
      rcases hs i with hi | hi <;>
        norm_num [Core.signs, Core.sign, FiniteMath.Review.ExpansionGeometry.sign, y, hi]
    exact ⟨y, Core.mem_accepted.mpr (he.symm ▸ hx), he⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Core.mem_accepted.mp hy, fun i => Core.sign_cases (y i)⟩

private theorem halfSection_iff (d : ℕ) (V : Space m) :
    HalfSection d V ↔ V ∈ Expansion.Correction.spanned m d := by
  rw [HalfSection, realSigns, Expansion.Correction.mem_spanned_half]
  rfl

private theorem copy_iff (V : Space m) (i j : Fin m) :
    Core.CopyAt V i j ↔ (∀ x ∈ V, x i = x j) ∨ (∀ x ∈ V, x i = -x j) := by
  constructor
  · rintro ⟨b, hb⟩
    cases b with
    | false =>
      right
      intro x hx
      rw [hb x hx, show Core.sign false = -1 from rfl, neg_one_mul]
    | true =>
      left
      intro x hx
      rw [hb x hx, show Core.sign true = 1 from rfl, one_mul]
  · rintro (h | h)
    · exact ⟨true, fun x hx => by rw [h x hx, show Core.sign true = 1 from rfl, one_mul]⟩
    · exact ⟨false, fun x hx => by rw [h x hx, show Core.sign false = -1 from rfl, neg_one_mul]⟩

private theorem isCore_iff (r : ℕ) (V : Space m) :
    IsCore r V ↔ V ∈ Expansion.Lift.cores m r := by
  simp only [IsCore, halfSection_iff, Expansion.Lift.cores, mem_filter,
    Core.Reduced, Expansion.mem_active, copy_iff]

end SignCores

/-- The six core counts on fixed labels, with zero for all other sizes
and defects. The finite set includes each subspace exactly once. -/
theorem six_core_counts :
    ∀ s r : ℕ, ∃ L : Finset (Space s), (∀ V, V ∈ L ↔ IsCore r V) ∧
      L.card = (rows.map fun (a, b, u) => if s = b ∧ r = a then u else 0).sum := by
  intro s r
  refine ⟨Expansion.Lift.cores s r, fun V => (SignCores.isCore_iff r V).symm, ?_⟩
  rw [Expansion.Lift.card_cores]
  simp only [Expansion.Lift.rowCounts, Expansion.Lift.row, Pi.add_apply, rows,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]

#print axioms six_core_counts

/-- The total number of sign-spanned spaces at the half-mass threshold,
including all placements, signed copies and inactive coordinates. -/
theorem signed_lift_count :
    ∀ m d : ℕ, ∃ L : Finset (Space m), (∀ V, V ∈ L ↔ HalfSection d V) ∧
      L.card = liftCount m d := by
  intro m d
  refine ⟨Expansion.Correction.spanned m d, fun V => (SignCores.halfSection_iff d V).symm, ?_⟩
  rw [Expansion.Lift.card_spanned_eq_sixRows]
  simp only [Expansion.Lift.sixRows, Expansion.Lift.term, liftCount, rows,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]

#print axioms signed_lift_count

/-- The five-label cores are precisely the signed equations whose
coefficient magnitudes are 2,1,1,1,1. -/
theorem five_label_core :
    ∀ V : Space 5, IsCore 1 V ↔
      ∃ (i : Fin 5) (ε : Fin 5 → ℝ), (∀ j, ε j = 1 ∨ ε j = -1) ∧
        ∀ x : Fin 5 → ℝ, x ∈ V ↔ 2 * ε i * x i = ∑ j ∈ univ.erase i, ε j * x j := by
  intro V
  rw [SignCores.isCore_iff]
  exact Expansion.Lift.cores_five_mathlib V

#print axioms five_label_core

/-- The doubled coefficient is detected by allowing one zero at its
label and requiring signs everywhere else. -/
theorem five_label_doubled :
    ∀ (V : Space 5) (i : Fin 5),
      IsCore 1 V ∧ (∃ x ∈ V, x i = 0 ∧ ∀ j, j ≠ i → x j = 1 ∨ x j = -1) ↔
        ∃ ε : Fin 5 → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
          ∀ x : Fin 5 → ℝ, x ∈ V ↔ 2 * ε i * x i = ∑ j ∈ univ.erase i, ε j * x j := by
  intro V i
  rw [SignCores.isCore_iff]
  exact Expansion.Lift.cores_five_zero_mathlib V i

#print axioms five_label_doubled

end FiniteMath.Boundary.Verification
end
