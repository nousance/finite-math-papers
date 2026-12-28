module

public import Review.CubeSectionLanguageProof.CocloneStatement
public import Review.CubeSectionLanguageProof.LangCounts

@[expose] public section

/-! # From languages to co-clones

The statement files on languages and on co-clones each have their own types `Relation` and `Formula`,
with the same text. A relation of one file gives the relation of the other with the same arity and the
same tuples, and then the counts and the condition (CA) agree. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionCoclones.Bridge

open Finset
open scoped Classical

/-- The same relation in the file on languages. -/
def toL (R : Relation) : CubeSectionLanguages.Relation := ⟨R.arity, R.one_le, R.tuples⟩

/-- The same relation in the file on co-clones. -/
def ofL (R : CubeSectionLanguages.Relation) : Relation := ⟨R.arity, R.one_le, R.tuples⟩

/-- The same language in the file on languages. -/
def lang (L : Set Relation) : Set CubeSectionLanguages.Relation := {R | ofL R ∈ L}

theorem lang_mono {L L' : Set Relation} (h : L ⊆ L') : lang L ⊆ lang L' := fun _ hR => h hR

theorem toL_mem {L : Set Relation} {R : Relation} (h : R ∈ L) : toL R ∈ lang L := h

theorem lang_singleton (R : Relation) : lang {R} = {toL R} := by
  ext S
  constructor
  · intro h
    have h' : ofL S = R := h
    subst h'
    exact rfl
  · intro h
    have h' : S = toL R := h
    subst h'
    exact rfl

theorem counts_eq (L : Set Relation) (k : ℕ) : counts L k = CubeSectionLanguages.counts (lang L) k := by
  apply Set.Subset.antisymm
  · rintro c ⟨φ, hφ, rfl⟩
    exact ⟨⟨φ.size, fun j => toL (φ.rel j), φ.var⟩, fun j => hφ j, rfl⟩
  · rintro c ⟨φ, hφ, rfl⟩
    exact ⟨⟨φ.size, fun j => ofL (φ.rel j), φ.var⟩, fun j => hφ j, rfl⟩

theorem ca_iff (L : Set Relation) : CA L ↔ CubeSectionLanguages.CA (lang L) :=
  ⟨fun h R hR => h (ofL R) hR, fun h R hR => h (toL R) hR⟩

theorem clauses2_eq : lang clauses2 = CubeSectionLanguages.clauses2 := rfl

theorem isPowerSum_iff (T a : ℕ) : IsPowerSum T a ↔ CubeSectionLanguages.IsPowerSum T a := Iff.rfl

theorem steps_eq (α : ℝ) : steps α = CubeSectionLanguages.steps α := rfl

end FiniteMath.Verification.CubeSectionCoclones.Bridge
