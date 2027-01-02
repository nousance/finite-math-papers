module

public import Review.ExpansionProof.LinkMotifPlace
public import Review.ExpansionProof.LinkSmallSystems

@[expose] public section

/-!
# Row events for a triple and for disjoint signed pairs

An orientation is shared by the whole row. The rows themselves may be
zero, and the two pairs need not have distinct row values.
-/

noncomputable section
namespace FiniteMath.Boundary.Links

open Module Finset Core Expansion
open scoped Classical Matrix

variable {m n : ℕ}

/-- Two rows are equal or are negatives of one another. -/
def agree (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin m) : Prop :=
  (∀ l, A i l = A j l) ∨ (∀ l, A i l = -A j l)

/-- Three distinct row labels with a common row up to sign. -/
def triple (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ e : Fin 3 ↪ Fin m, agree A (e 0) (e 1) ∧ agree A (e 0) (e 2)

/-- Two signed pairs with four distinct row labels. -/
def pairs (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ e : Fin 4 ↪ Fin m, agree A (e 0) (e 1) ∧ agree A (e 2) (e 3)

theorem agree_iff {A : Matrix (Fin m) (Fin n) ℝ} {i j : Fin m} :
    agree A i j ↔ ∃ b : Bool, ∀ l, A j l = sign b * A i l := by
  constructor
  · rintro (h|h)
    · exact ⟨true,fun l => by rw [h l, show sign true = 1 from rfl, one_mul]⟩
    · exact ⟨false,fun l => by rw [h l, show sign false = -1 from rfl, neg_one_mul, neg_neg]⟩
  · rintro ⟨b,h⟩
    rcases sign_cases b with hb|hb
    · exact Or.inl (fun l => by rw [h l, hb, one_mul])
    · exact Or.inr (fun l => by rw [h l, hb, neg_one_mul, neg_neg])

namespace Motif

open Expansion.Partition Expansion.Sixth.Triples

private theorem same_block {s k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {e : Fin s ↪ Fin m} {C : SignedCopy s k}
    (h : ∀ l, (fun i => A (e i) l) ∈ C.space) {i j : Fin s}
    (he : C.block i = C.block j) : agree A (e i) (e j) := by
  have hv (l : Fin n) (p : Fin s) :
      A (e p) l = sign (C.orient p) * A (e (C.rep (C.block p))) l :=
    C.mem_iff.mp (h l) p
  by_cases ho : sign (C.orient i) = sign (C.orient j)
  · exact Or.inl (fun l => by rw [hv l i,hv l j,he,ho])
  · have hn : sign (C.orient i) = -sign (C.orient j) := by
      rcases sign_cases (C.orient i) with hi|hi <;>
        rcases sign_cases (C.orient j) with hj|hj <;> grind
    exact Or.inr (fun l => by rw [hv l i,hv l j,he,hn,neg_mul])

private theorem triple_mem (a b : Bool) : (Small.triple (a,b)).space ∈ fullFamily 3 2 := by
  refine mem_filter.mpr ⟨mem_family.mpr ⟨1,_,rfl,rfl⟩, (full_iff _).mpr ?_⟩
  intro j
  rw [size_eq]
  change 2 ≤ (univ.filter (fun _ : Fin 3 => (0 : Fin 1) = j)).card
  fin_cases j
  decide

private theorem pairs_mem (a b : Bool) : (Small.twoPairs (0,a,b)).space ∈ fullFamily 4 2 := by
  refine mem_filter.mpr ⟨mem_family.mpr ⟨2,_,rfl,rfl⟩, (full_iff _).mpr ?_⟩
  intro j
  rw [size_eq]
  change 2 ≤ (univ.filter (fun i : Fin 4 => (![0,0,1,1] i : Fin 2) = j)).card
  fin_cases j <;> decide

private theorem two_indices (C : SignedCopy 4 2) (ha : active C.space = univ) (p : Fin 2) :
    ∃ i j, C.block i = p ∧ C.block j = p ∧ i ≠ j := by
  have hp := (full_iff C).mp ha p
  rw [size_eq, ← Nat.lt_iff_add_one_le, one_lt_card_iff] at hp
  simpa using hp

private theorem pairs_of_system {A : Matrix (Fin m) (Fin n) ℝ}
    {e : Fin 4 ↪ Fin m} (C : SignedCopy 4 2) (ha : active C.space = univ)
    (h : ∀ l, (fun i => A (e i) l) ∈ C.space) : pairs A := by
  obtain ⟨i,j,hi,hj,hij⟩ := two_indices C ha 0
  obtain ⟨k,l,hk,hl,hkl⟩ := two_indices C ha 1
  have hf : Function.Injective ![i,j,k,l] := by
    intro u v h
    fin_cases u <;> fin_cases v <;> simp at h ⊢ <;> grind
  let f : Fin 4 ↪ Fin 4 := ⟨_,hf⟩
  exact ⟨f.trans e, same_block h (hi.trans hj.symm), same_block h (hk.trans hl.symm)⟩

end Motif

open Motif

/-- An occurrence on three active row labels is precisely a signed triple. -/
theorem triple_rows_iff (A : Matrix (Fin m) (Fin n) ℝ) :
    (∃ V ∈ (Partition.family m 2).filter (fun V => (active V).card = 3),
      ∀ l, (fun i => A i l) ∈ V) ↔ triple A := by
  rw [rows_at_iff]
  constructor
  · rintro ⟨e,U,hU,h⟩
    obtain ⟨k,C,hk,rfl⟩ := Partition.mem_family.mp (mem_filter.mp hU).1
    have he : k = 1 := by omega
    subst k
    exact ⟨e,same_block h (Subsingleton.elim _ _),same_block h (Subsingleton.elim _ _)⟩
  · rintro ⟨e,h₁,h₂⟩
    obtain ⟨a,ha⟩ := agree_iff.mp h₁
    obtain ⟨b,hb⟩ := agree_iff.mp h₂
    refine ⟨e,_,triple_mem a b,fun l => ⟨fun _ => A (e 0) l,?_⟩⟩
    funext i
    fin_cases i
    · exact one_mul _
    · exact (ha l).symm
    · exact (hb l).symm

/-- Four active row labels give two pairs. They may all be equal up to sign. -/
theorem pairs_rows_iff (A : Matrix (Fin m) (Fin n) ℝ) :
    (∃ V ∈ (Partition.family m 2).filter (fun V => (active V).card = 4),
      ∀ l, (fun i => A i l) ∈ V) ↔ pairs A := by
  rw [rows_at_iff]
  constructor
  · rintro ⟨e,U,hU,h⟩
    obtain ⟨k,C,hk,rfl⟩ := Partition.mem_family.mp (mem_filter.mp hU).1
    have he : k = 2 := by omega
    subst k
    exact pairs_of_system C (mem_filter.mp hU).2 h
  · rintro ⟨e,h₁,h₂⟩
    obtain ⟨a,ha⟩ := agree_iff.mp h₁
    obtain ⟨b,hb⟩ := agree_iff.mp h₂
    refine ⟨e,_,pairs_mem a b,fun l => ⟨![A (e 0) l,A (e 2) l],?_⟩⟩
    funext i
    fin_cases i
    · exact one_mul _
    · exact (ha l).symm
    · exact one_mul _
    · exact (hb l).symm

end FiniteMath.Boundary.Links
end
