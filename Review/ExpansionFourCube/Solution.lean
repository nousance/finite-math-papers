module

public import Review.ExpansionProof.SixLabelReduced
public import Mathlib.Data.Set.Card

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification

open Module

namespace FourSignRows

abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m : ℕ}

def SignVector (x : Fin m → ℝ) : Prop := ∀ i, x i = 1 ∨ x i = -1

def sectionOf (V : Space m) : Set (Fin m → ℝ) := {x | x ∈ V ∧ SignVector x}

/-- The sign section spans the four-dimensional space and contains
eight points. Every coordinate is active and no two agree up to sign. -/
def IsFourCore (V : Space m) : Prop :=
  finrank ℝ V = 4 ∧
  Submodule.span ℝ (sectionOf V) = V ∧ (sectionOf V).ncard = 8 ∧
  (∀ i, Pi.single i (1 : ℝ) ∉ V) ∧
  ∀ i j, ((∀ x ∈ V, x i = x j) ∨ (∀ x ∈ V, x i = -x j)) → i = j

def column (A : Fin 4 → Fin m → ℝ) (j : Fin m) : Fin 4 → ℝ := fun k => A k j

def DistinctPairs (A : Fin 4 → Fin m → ℝ) : Prop :=
  ∀ i j, (column A i = column A j ∨ column A i = -column A j) → i = j

/-- Product parity is unchanged by reversing all four signs. Every
antipodal pair of one parity occurs, together with at least one
column of the opposite parity. -/
def FullParity (A : Fin 4 → Fin m → ℝ) : Prop :=
  ∃ p : ℝ, (p = 1 ∨ p = -1) ∧
    (∀ u : Fin 4 → ℝ, SignVector u → (∏ k, u k) = p →
      ∃ j, column A j = u ∨ column A j = -u) ∧
    ∃ j, (∏ k, A k j) = -p

end FourSignRows

open FourSignRows

namespace FourSignRows

open Expansion.Sixth Expansion.Sixth.FourCube
open Finset
open scoped Classical

variable {m : ℕ}

private theorem real_signs (x : Fin m → ℝ) :
    SignVector x ↔ ∃ y, Core.signs y = x := by
  constructor
  · intro hx
    refine ⟨fun i => decide (x i = 1), ?_⟩
    funext i
    rcases hx i with hi|hi <;>
      norm_num [Core.signs, Core.sign, FiniteMath.Review.ExpansionGeometry.sign, hi]
  · rintro ⟨y,rfl⟩ i
    exact Core.sign_cases (y i)

private theorem section_eq (V : Space m) :
    sectionOf V = Core.signs '' (Core.accepted V : Set (Fin m → Bool)) := by
  ext x
  constructor
  · rintro ⟨hx,hs⟩
    obtain ⟨y,rfl⟩ := (real_signs x).mp hs
    exact ⟨y,Core.mem_accepted.mpr hx,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨Core.mem_accepted.mp hy, fun i => Core.sign_cases (y i)⟩

private theorem signed_copy (V : Space m) (i j : Fin m) :
    Core.CopyAt V i j ↔ (∀ x ∈ V, x i = x j) ∨ (∀ x ∈ V, x i = -x j) := by
  constructor
  · rintro ⟨b,hb⟩
    rcases Core.sign_cases b with hp|hn
    · exact Or.inl (fun x hx => by rw [hb x hx, hp, one_mul])
    · exact Or.inr (fun x hx => by rw [hb x hx, hn, neg_one_mul])
  · rintro (h|h)
    · exact ⟨true,fun x hx => by rw [h x hx, show Core.sign true = 1 from rfl, one_mul]⟩
    · exact ⟨false,fun x hx => by rw [h x hx, show Core.sign false = -1 from rfl, neg_one_mul]⟩

private theorem core_iff (V : Space m) :
    IsFourCore V ↔ V ∈ (fourSpaces m).filter Core.Reduced := by
  rw [IsFourCore, section_eq, Set.ncard_image_of_injective _ signs_injective,
    Set.ncard_coe_finset, mem_filter, mem_fourSpaces]
  simp only [Core.Reduced, Expansion.mem_active, signed_copy, Core.signSpan]
  constructor
  · rintro ⟨hd,hs,hc,ha,hp⟩
    exact ⟨⟨hd,eq_univ_of_forall (fun i => Expansion.mem_active.mpr (ha i)),hs,hc⟩,ha,hp⟩
  · exact fun ⟨⟨hd,_,hs,hc⟩,ha,hp⟩ => ⟨hd,hs,hc,ha,hp⟩

/-- A projective column is an antipodal pair of real vertices. -/
private theorem neg_decode (p : Ray × Bool) :
    Core.signs (decode (p.1,!p.2)) = -Core.signs (decode p) := by
  rw [signs_decode, signs_decode]
  rcases p with ⟨p,b⟩
  cases b <;> simp [Core.sign, FiniteMath.Review.ExpansionGeometry.sign]

private theorem same_pair (p q : Ray × Bool) :
    (Core.signs (decode p) = Core.signs (decode q) ∨
      Core.signs (decode p) = -Core.signs (decode q)) ↔ p.1 = q.1 := by
  rw [← neg_decode q]
  have h := decode_bijective.injective
  simp only [signs_injective.eq_iff, h.eq_iff]
  constructor
  · rintro (rfl|rfl) <;> rfl
  · rcases p with ⟨p,a⟩
    rcases q with ⟨q,b⟩
    intro he
    change p = q at he
    subst q
    cases a <;> cases b <;> simp

private theorem column_decode (A : Rows m) (j : Fin m) :
    column (Core.signs ∘ A) j = Core.signs (decode (col A j)) := by
  rw [signs_decode]
  exact signs_col A j

private theorem distinct_iff (A : Rows m) :
    DistinctPairs (Core.signs ∘ A) ↔ Function.Injective (ray A) := by
  simp only [DistinctPairs, column_decode, same_pair]
  rfl

private theorem occurs_iff (A : Rows m) (p : Ray × Bool) :
    (∃ j, column (Core.signs ∘ A) j = Core.signs (decode p) ∨
      column (Core.signs ∘ A) j = -Core.signs (decode p)) ↔ p.1 ∈ rays A := by
  simp only [column_decode, same_pair, rays, mem_image, mem_univ, true_and]

/-- The two classes in the proof are exactly the two sign products. -/
private theorem product_decode (p : Ray × Bool) :
    (∏ k, Core.signs (decode p) k) = -Core.sign p.1.1 := by
  rcases p with ⟨⟨b,i⟩,a⟩
  cases b <;> fin_cases i <;> cases a <;>
    norm_num [Fin.prod_univ_four, Core.signs, decode, twist, pattern,
      Core.sign, FiniteMath.Review.ExpansionGeometry.sign]

private theorem product_column (A : Rows m) (j : Fin m) :
    (∏ k, (Core.signs ∘ A) k j) = -Core.sign (col A j).1.1 := by
  change (∏ k, column (Core.signs ∘ A) j k) = _
  rw [column_decode, product_decode]

private theorem opposite_sign (b : Bool) : Core.sign (!b) = -Core.sign b := by
  cases b <;> simp [Core.sign, FiniteMath.Review.ExpansionGeometry.sign]

private theorem parity_iff (A : Rows m) :
    FullParity (Core.signs ∘ A) ↔ Good (rays A) := by
  constructor
  · rintro ⟨p,hp,hc,j,hj⟩
    obtain ⟨b,rfl⟩ : ∃ b, p = -Core.sign b := by
      rcases hp with rfl|rfl
      · exact ⟨false, by norm_num [Core.sign, FiniteMath.Review.ExpansionGeometry.sign]⟩
      · exact ⟨true,rfl⟩
    refine ⟨b,?_,(col A j).1.2,?_⟩
    · intro k
      apply (occurs_iff A ((b,k),true)).mp
      exact hc _ (fun i => Core.sign_cases _) (product_decode _)
    · rw [product_column, ← opposite_sign b] at hj
      have he := FiniteMath.Review.ExpansionGeometry.sign_injective (neg_inj.mp hj)
      exact mem_image.mpr ⟨j,mem_univ _,Prod.ext he rfl⟩
  · rintro ⟨b,hb,k,hk⟩
    refine ⟨-Core.sign b, by rw [← opposite_sign]; exact Core.sign_cases _,?_,?_⟩
    · intro u hu hp
      obtain ⟨y,rfl⟩ := (real_signs u).mp hu
      obtain ⟨p,rfl⟩ := decode_bijective.surjective y
      rw [product_decode] at hp
      have he := FiniteMath.Review.ExpansionGeometry.sign_injective (neg_inj.mp hp)
      apply (occurs_iff A p).mpr
      have h : p.1 = (b,p.1.2) := Prod.ext he rfl
      rw [h]
      exact hb _
    · obtain ⟨j,-,hj⟩ := mem_image.mp hk
      refine ⟨j,?_⟩
      rw [product_column,hj]
      exact congrArg Neg.neg (opposite_sign b)

private theorem criterion (A : Fin 4 → Fin m → ℝ) (hs : ∀ k, SignVector (A k)) :
    IsFourCore (Submodule.span ℝ (Set.range A)) ↔ DistinctPairs A ∧ FullParity A := by
  choose B hB using fun k => (real_signs _).mp (hs k)
  have he : Core.signs ∘ B = A := funext hB
  rw [← he,core_iff,← rowSpan_eq_span, mem_filter,← good_iff, distinct_iff, parity_iff]
  exact ⟨fun h => ⟨(reduced_iff h.1).mp h.2,h.1⟩,
    fun h => ⟨h.2,(reduced_iff h.2).mpr h.1⟩⟩

private theorem lower_size {A : Rows m} (hg : Good (rays A)) : 5 ≤ m := by
  obtain ⟨b,hb,k,hk⟩ := hg
  have hs : insert (!b,k) (parity b) ⊆ rays A :=
    insert_subset_iff.mpr ⟨hk,image_subset_iff.mpr fun i _ => hb i⟩
  have hn : (!b,k) ∉ parity b := by rw [mem_parity]; cases b <;> simp
  have hc := (card_le_card hs).trans
    (show (rays A).card ≤ (univ : Finset (Fin m)).card from card_image_le)
  rw [card_insert_of_notMem hn, parity_card, card_univ, Fintype.card_fin] at hc
  exact hc

private theorem presentation (V : Space m) (h : IsFourCore V) :
    5 ≤ m ∧ m ≤ 8 ∧
      ∃ A : Fin 4 → Fin m → ℝ, (∀ k, SignVector (A k)) ∧ LinearIndependent ℝ A ∧
        Submodule.span ℝ (Set.range A) = V ∧ DistinctPairs A ∧ FullParity A := by
  have hV := (core_iff V).mp h
  obtain ⟨B,hB⟩ := exists_rows (mem_filter.mp hV).1
  have hg : Good (rays B) := good_iff.mpr (hB.symm ▸ (mem_filter.mp hV).1)
  have hspan := (rowSpan_eq_span B).symm.trans hB
  have hsign : ∀ k, SignVector ((Core.signs ∘ B) k) := fun k i => Core.sign_cases (B k i)
  refine ⟨lower_size hg,reduced_size hV,Core.signs ∘ B,hsign,?_,hspan,
    (criterion _ hsign).mp (hspan.symm ▸ h)⟩
  rw [linearIndependent_iff_card_eq_finrank_span]
  change Fintype.card (Fin 4) = finrank ℝ (Submodule.span ℝ (Set.range (Core.signs ∘ B)))
  rw [Fintype.card_fin,hspan,h.1]

end FourSignRows

/-- Every reduced core with four free coordinates has a sign basis
whose columns meet the parity criterion, and every such basis gives
a reduced core. The only possible support sizes are five through eight. -/
theorem four_cube_core_iff :
    ∀ (m : ℕ) (V : Space m), IsFourCore V ↔
      5 ≤ m ∧ m ≤ 8 ∧
      ∃ A : Fin 4 → Fin m → ℝ, (∀ k, SignVector (A k)) ∧ LinearIndependent ℝ A ∧
        Submodule.span ℝ (Set.range A) = V ∧ DistinctPairs A ∧ FullParity A := by
  intro m V
  constructor
  · exact FourSignRows.presentation V
  · rintro ⟨_,_,A,hs,_,hV,hc⟩
    rw [← hV]
    exact (FourSignRows.criterion A hs).mpr hc

#print axioms four_cube_core_iff

/-- The criterion applies to every four-row sign array. No rank
hypothesis on the rows is needed. -/
theorem four_cube_row_span_iff :
    ∀ (m : ℕ) (A : Fin 4 → Fin m → ℝ), (∀ k, SignVector (A k)) →
      (IsFourCore (Submodule.span ℝ (Set.range A)) ↔ DistinctPairs A ∧ FullParity A) := by
  exact fun _ A => FourSignRows.criterion A

#print axioms four_cube_row_span_iff

end FiniteMath.Boundary.Verification
end
