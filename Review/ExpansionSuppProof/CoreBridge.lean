module

public import Review.ExpansionSuppProof.Counting

@[expose] public section

/-! # The statement's own definitions of cores, classes and rows -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp.C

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


open Core Correction Place Lift Partition

theorem mass_eq (H : Plane m) : mass H = fair (perp H) := rfl

theorem beta_eq (H : Plane m) : beta H = Supp.beta H := rfl

theorem mem_listed {H : Plane m} : H ∈ listed m d ↔ perp H ∈ strict m d := perp_mem_strict.symm

theorem active_eq (H : Plane m) : active H = Expansion.active (perp H) := (active_perp H).symm

theorem same_iff (H : Plane m) (i j : Fin m) : Same H i j ↔ CopyAt (perp H) i j := Iff.rfl

theorem core_iff (H : Plane m) : Core H ↔ Reduced (perp H) := by
  rw [Core, active_eq]
  rfl

theorem reps_eq (H : Plane m) : reps H = univ.image (classRep (perp H)) := by
  ext i
  rw [reps, mem_filter, mem_image]
  constructor
  · rintro ⟨-, h⟩
    exact ⟨i, mem_univ _, le_antisymm (classRep_le _ i) (h _ (copy_classRep (perp H) i))⟩
  · rintro ⟨j, -, rfl⟩
    refine ⟨mem_univ _, fun l hl => ?_⟩
    have := (copy_iff_rep (perp H) _ _).mp hl
    rw [classRep_idem] at this
    rw [this]
    exact classRep_le _ l

theorem classes_eq (H : Plane m) : classes H = numClasses (perp H) := by
  rw [classes, reps_eq, numClasses]

/-- A representative is idle in the quotient exactly when its class is loose. -/
theorem loose_iff (H : Plane m) (j : Fin (numClasses (perp H))) :
    let C := system (signing (perp H) rfl)
    j ∉ Expansion.active (forget C (perp H)) ↔ Loose H (C.rep j) := by
  intro C
  have hle : perp H ≤ C.space := le_system (perp H) rfl
  have hrep (i : Fin m) : classRep (perp H) i = C.rep (C.block i) :=
    (rep_block (classRep_mem (perp H) rfl) (classSign_mem (perp H)) i).symm
  have hsame (i : Fin m) (l) : Same H (C.rep l) i ↔ C.block i = l := by
    rw [same_iff, copy_iff_rep, hrep, hrep, C.block_rep]
    constructor
    · intro h
      exact (rep_injective C h).symm
    · rintro rfl
      rfl
  rw [mem_active, not_not]
  constructor
  · rintro ⟨x, hx, he⟩
    have hv (l) : x (C.rep l) = (Pi.single j 1 : Fin _ → ℝ) l := congrFun he l
    refine ⟨x, hx, by rw [hv]; simp, fun i hi => ?_⟩
    obtain ⟨b, hb⟩ := copy_classRep (perp H) i
    rw [hb x hx, hrep, hv, Pi.single_eq_of_ne, mul_zero]
    exact fun h => hi ((hsame i j).mpr h)
  · rintro ⟨x, hx, hne, h0⟩
    refine ⟨(x (C.rep j))⁻¹ • x, (perp H).smul_mem _ hx, funext fun l => ?_⟩
    rw [repMap_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hl : l = j
    · subst hl
      rw [inv_mul_cancel₀ hne, Pi.single_eq_same]
    · rw [h0 (C.rep l), mul_zero, Pi.single_eq_of_ne hl]
      rw [hsame, C.block_rep]
      exact hl

theorem used_eq (H : Plane m) : used H = usedClasses (perp H) := by
  let C := system (signing (perp H) rfl)
  have h : (reps H).filter (fun i => ¬ Loose H i) =
      (Expansion.active (forget C (perp H))).image C.rep := by
    ext i
    rw [mem_filter, mem_image, reps_eq, mem_image]
    constructor
    · rintro ⟨⟨l, -, rfl⟩, h⟩
      have hr : classRep (perp H) l = C.rep (C.block l) :=
        (rep_block (classRep_mem (perp H) rfl) (classSign_mem (perp H)) l).symm
      rw [hr] at h ⊢
      exact ⟨C.block l, by_contra fun hn => h ((loose_iff H _).mp hn), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨C.rep j, mem_univ _, ?_⟩, fun h => (loose_iff H j).mpr h hj⟩
      rw [← rep_block (classRep_mem (perp H) rfl) (classSign_mem (perp H)) (C.rep j)]
      exact congrArg C.rep (C.block_rep j)
  rw [used, h, card_image_of_injective _ (rep_injective C)]
  rfl

theorem ncard_perp (A : Finset (Space m)) : {H : Plane m | perp H ∈ A}.ncard = A.card := by
  have h : perp '' {H : Plane m | perp H ∈ A} = (A : Set (Space m)) := by
    ext V
    constructor
    · rintro ⟨H, hH, rfl⟩
      exact hH
    · intro hV
      exact ⟨perp V, by rw [Set.mem_ofPred_eq, perp_perp]; exact hV, perp_perp V⟩
  rw [← Set.ncard_image_of_injective _ perp_injective, h, Set.ncard_coe_finset]

end FiniteMath.Boundary.Expansion.Supp.C
end
