module

public import Review.CubeSectionProof.TripleRows

@[expose] public section
/-!
# The block descriptions are exactly the valid binary inputs
-/
noncomputable section
namespace CliqueCounts.Triples
open Finset
open scoped Classical

open Deletion

abbrev Inputs (i j h e z : ℕ) := Fin 4 ⊕ Fin i ⊕ Fin j ⊕ Fin h ⊕ Fin e ⊕ Fin z
abbrev Outputs (i j h e : ℕ) := Bool ⊕ Fin i ⊕ Fin j ⊕ Fin h ⊕ Fin e ⊕ Fin e

variable {m : Bool} {i j h e z : ℕ}

def read (t : Inputs i j h e z → Bool) : Control :=
  (t (.inl 0),t (.inl 1),t (.inl 2),t (.inl 3))

def word (r : Rows m i j h e z) : Inputs i j h e z → Bool :=
  Sum.elim ![r.1.1,r.1.2.1,r.1.2.2.1,r.1.2.2.2] <|
  Sum.elim (fun a => (r.2.2.1 a).val) <|
  Sum.elim (fun b => (r.2.2.2.1 b).val) <|
  Sum.elim (fun c => (r.2.2.2.2.1 c).val) <|
  Sum.elim (fun d => (r.2.2.2.2.2.1 d).val) r.2.2.2.2.2.2

theorem word_inj : Function.Injective (@word m i j h e z) := by
  rintro ⟨s,w⟩ ⟨t,v⟩ h
  have he : s = t := congrArg read h
  subst t
  have hw : w = v := by
    refine Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
    · exact funext fun a => Subtype.ext (congrFun h (.inr (.inl a)))
    · exact funext fun b => Subtype.ext (congrFun h (.inr (.inr (.inl b))))
    · exact funext fun c => Subtype.ext (congrFun h (.inr (.inr (.inr (.inl c)))))
    · exact funext fun d => Subtype.ext (congrFun h (.inr (.inr (.inr (.inr (.inl d))))))
    · exact funext fun f => congrFun h (.inr (.inr (.inr (.inr (.inr f)))))
  rw [hw]

def Valid (m : Bool) (t : Inputs i j h e z → Bool) :=
  let s := read t
  (binary (b s.1+b s.2.1) ∧ binary (b s.1+(if m then right s else 0))) ∧
  (∀ a, binary (b (t (.inr (.inl a)))+left s)) ∧
  (∀ a, binary (b (t (.inr (.inr (.inl a))))+right s)) ∧
  (∀ a, binary (b (t (.inr (.inr (.inr (.inl a)))))+(left s-right s))) ∧
  (∀ a, binary (b (t (.inr (.inr (.inr (.inr (.inl a))))))+left s)) ∧
  ∀ a, binary (b (t (.inr (.inr (.inr (.inr (.inl a))))))+right s)

lemma valid (r : Rows m i j h e z) : Valid m (word r) :=
  ⟨r.2.1.property,fun a => (r.2.2.1 a).property.1,fun a => (r.2.2.2.1 a).property.1,
    fun a => (r.2.2.2.2.1 a).property.1,fun a => (r.2.2.2.2.2.1 a).property.1,
    fun a => (r.2.2.2.2.2.1 a).property.2⟩

lemma of_valid {t : Inputs i j h e z → Bool} (hv : Valid m t) :
    ∃ r : Rows m i j h e z, word r = t := by
  have one (v : Bool) : binary (b v + 0) := by cases v <;> decide
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hv
  refine ⟨⟨read t,⟨(),h0⟩,(fun a => ⟨_,h1 a,one _⟩),(fun a => ⟨_,h2 a,one _⟩),
    (fun a => ⟨_,h3 a,one _⟩),(fun a => ⟨_,h4 a,h5 a⟩),
    fun f => t (.inr (.inr (.inr (.inr (.inr f)))))⟩,?_⟩
  funext x
  rcases x with a|a|a|a|a|a
  · revert a
    simp [Fin.forall_fin_succ,word,read]
  all_goals rfl

end CliqueCounts.Triples
