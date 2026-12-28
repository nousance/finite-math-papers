module

public import Review.CubeSectionProof.CliqueSections

@[expose] public section
/-!
# Reading a cut with independent binary coordinates

Controls are labelled by the bits of S. Each extra bit y has a reference
label (possibly the fixed zero), and a set of controls it reads. It
is free precisely when every read label equals the reference label.
Otherwise y must have the reference value.
-/
noncomputable section
namespace CubeSections
open Finset
open scoped Classical

structure Reader (V Y : Type) where
  ref : Y → Option V
  read : Y → Finset V

namespace Reader
variable {V Y : Type}

def label (S : Finset V) : Option V → Prop
  | none => False
  | some i => i ∈ S

def agrees (P : Reader V Y) (S : Finset V) (y : Y) :=
  ∀ i ∈ P.read y, (i ∈ S ↔ label S (P.ref y))

variable [Fintype Y]

def free (P : Reader V Y) (S : Finset V) : Finset Y :=
  univ.filter (P.agrees S)

def loss (P : Reader V Y) (S : Finset V) :=
  ∑ y, if P.agrees S y then 0 else 1

def rows (P : Reader V Y) (S : Finset V) : Finset (Finset Y) :=
  univ.filter fun T => ∀ y ∉ P.free S, (y ∈ T ↔ label S (P.ref y))

@[simp] lemma mem_free {P : Reader V Y} {S : Finset V} {y : Y} :
    y ∈ P.free S ↔ P.agrees S y := by simp [free]

lemma free_card (P : Reader V Y) (S : Finset V) :
    #(P.free S) = Fintype.card Y - P.loss S := by
  have he : #(P.free S) + P.loss S = Fintype.card Y := by
    rw [free,loss,Finset.card_filter,← sum_add_distrib]
    have eq (y : Y) :
        (if P.agrees S y then 1 else 0) + (if P.agrees S y then 0 else 1) = 1 := by
      split <;> rfl
    simp_rw [eq]
    simp
  omega

@[simp] lemma mem_rows {P : Reader V Y} {S : Finset V} {T : Finset Y} :
    T ∈ P.rows S ↔ ∀ y ∉ P.free S, (y ∈ T ↔ label S (P.ref y)) := by
  simp only [rows,mem_filter,mem_univ,true_and]

lemma rows_card (P : Reader V Y) (S : Finset V) :
    #(P.rows S) = 2^(Fintype.card Y-P.loss S) := by
  rw [← free_card,← card_powerset]
  apply card_bij (fun T _ => T ∩ P.free S)
  · exact fun _ _ => mem_powerset.mpr inter_subset_right
  · intro T ht U hu eq
    ext y
    by_cases hy : y ∈ P.free S
    · have h : y ∈ T ∩ P.free S ↔ y ∈ U ∩ P.free S := by rw [eq]
      simpa only [mem_inter,hy,and_true] using h
    · rw [mem_rows.mp ht y hy,mem_rows.mp hu y hy]
  · intro A ha
    replace ha := mem_powerset.mp ha
    refine ⟨univ.filter fun y => if y ∈ P.free S then y ∈ A else label S (P.ref y),
      mem_rows.mpr ?_,?_⟩
    · intro y hy
      simp only [mem_filter,mem_univ,true_and,hy,ite_false]
    · ext y
      by_cases hy : y ∈ P.free S
      · simp only [mem_inter,hy,mem_filter,mem_univ,ite_true,and_true,true_and]
      · have : y ∉ A := fun h => hy (ha h)
        simp only [mem_inter,hy,this,and_false]

variable [Fintype V]

def pairs (P : Reader V Y) : Finset (Finset V × Finset Y) :=
  univ.filter fun p => p.2 ∈ P.rows p.1

@[simp] lemma mem_pairs {P : Reader V Y} {p : Finset V × Finset Y} :
    p ∈ P.pairs ↔ p.2 ∈ P.rows p.1 := by simp [pairs]

theorem pairs_card (P : Reader V Y) :
    #P.pairs = ∑ S, 2^(Fintype.card Y-P.loss S) := by
  rw [pairs,card_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun S _ => ?_
  rw [← card_filter,← rows_card]
  congr 1
  ext
  simp

end Reader
end CubeSections
