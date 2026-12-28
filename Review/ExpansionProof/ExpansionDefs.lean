module

public import Review.ExpansionProof.Core
public import Review.ExpansionProof.LocalDefs
public import Review.ExpansionIncidence.Solution

@[expose] public section

/-!
# Closed spaces for the finite expansion

A space V here is the allowed column space, the orthogonal complement
of the relation space in the paper. Thus a stronger witness has a smaller
allowed space. The Boolean D includes zeros in the grid when true.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Module Finset
open scoped Classical

variable {m l k S : ℕ} {D : Bool} {B : ℝ}

def wordVec (y : Word m) : Fin m → ℝ := fun i => (vector y i : ℝ)

def grid (D : Bool) (y : Word m) : Prop := D = true ∨ ∀ i, y i ≠ 0

def gridSpan (D : Bool) (V : Core.Space m) : Core.Space m :=
  Submodule.span ℝ (wordVec '' {y : Word m | grid D y ∧ wordVec y ∈ V})

def closed (D : Bool) (V : Core.Space m) : Prop := gridSpan D V = V

def active (V : Core.Space m) : Finset (Fin m) :=
  univ.filter fun i => Pi.single i (1 : ℝ) ∉ V

def fair (V : Core.Space m) : ℝ := ((Core.accepted V).card : ℝ) / 2 ^ m

def actual (r p b : ℝ) (V : Core.Space m) : ℝ :=
  ∑ y : Word m, if wordVec y ∈ V then colMass r p b y else 0

def occurs (V : Core.Space m) (x : Sample m l) : Prop :=
  ∀ j, wordVec (x j) ∈ V

theorem prob_occurs (r p b : ℝ) (V : Core.Space m) (l : ℕ) :
    prob (l := l) r p b (occurs V) = (actual r p b V) ^ l := by
  exact prob_all_col l (fun y => wordVec y ∈ V)

@[simp] theorem mem_active {V : Core.Space m} {i : Fin m} :
    i ∈ active V ↔ Pi.single i (1 : ℝ) ∉ V := by simp [active]

theorem mem_iff_of_active_eq {V : Core.Space m} {x y : Fin m → ℝ}
    (h : ∀ i ∈ active V, x i = y i) : x ∈ V ↔ y ∈ V := by
  have hd : x - y ∈ V := by
    have he : x - y = ∑ i, (x i - y i) • Pi.single i (1 : ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [he]
    refine V.sum_mem fun i _ => ?_
    by_cases hi : i ∈ active V
    · simp [h i hi]
    · exact V.smul_mem _ (by simpa using hi)
  exact ⟨fun hx => by simpa using V.sub_mem hx hd, fun hy => by simpa using V.add_mem hd hy⟩

def listed (D : Bool) (B : ℝ) (k : ℕ) (V : Core.Space m) : Prop :=
  closed D V ∧ finrank ℝ V + k ≤ m ∧ B ≤ fair V

abbrev Supported (D : Bool) (m S : ℕ) :=
  {V : Core.Space m // closed D V ∧ (active V).card ≤ S}

abbrev Witness (D : Bool) (B : ℝ) (m k : ℕ) :=
  OrderDual {V : Core.Space m // listed D B k V}

/-- A closed space is determined by a subset of the finite grid. -/
@[instance_reducible] def finiteClosed (D : Bool) (P : Core.Space m → Prop)
    (h : ∀ V, P V → closed D V) : Fintype {V // P V} :=
  Fintype.ofInjective (fun V => {y : Word m | grid D y ∧ wordVec y ∈ V.val}) (by
    intro V U heq
    apply Subtype.ext
    exact (h _ V.property).symm.trans ((congrArg (fun S : Set (Word m) =>
      Submodule.span ℝ (wordVec '' S)) heq).trans (h _ U.property)))

instance instSupportedFintype : Fintype (Supported D m S) :=
  finiteClosed D _ fun _ h => h.1

instance instWitnessFintype : Fintype (Witness D B m k) :=
  finiteClosed D (listed D B k) fun _ h => h.1

def space (w : Witness D B m k) : Core.Space m := (OrderDual.ofDual w).val

theorem space_listed (w : Witness D B m k) : listed D B k (space w) :=
  (OrderDual.ofDual w).property

theorem witness_le_iff {i j : Witness D B m k} : i ≤ j ↔ space j ≤ space i := Iff.rfl

theorem space_injective : Function.Injective (space (D := D) (B := B) (m := m) (k := k)) :=
  fun _ _ h => Subtype.ext h

end FiniteMath.Boundary.Expansion
end
