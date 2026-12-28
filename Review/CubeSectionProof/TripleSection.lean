module

public import Review.CubeSectionProof.TripleInputs

@[expose] public section
/-!
# A real linear realization for the three blocks
-/
noncomputable section
namespace CliqueCounts.Triples
open Finset
open scoped Classical

open Deletion CubeSections Module
variable {i j h e z : ℕ}

def vector (t : Inputs i j h e z → Bool) : Inputs i j h e z → ℝ := fun a => b (t a)

lemma vector_inj : Function.Injective (vector (i := i) (j := j) (h := h) (e := e) (z := z)) := by
  intro t u h
  ext a
  have eq := congrFun h a
  cases ht : t a <;> cases hu : u a <;> simp [vector,b,ht,hu] at eq ⊢

def rows (m : Bool) (i j h e z : ℕ) : Outputs i j h e → (Inputs i j h e z → ℝ) →ₗ[ℝ] ℝ :=
  let p : Inputs i j h e z → (Inputs i j h e z → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj
  let u := p (.inl 2)-p (.inl 0)
  let v := p (.inl 3)-p (.inl 1)
  Sum.elim (fun a => if a then p (.inl 0)+(if m then v else 0)
    else p (.inl 0)+p (.inl 1)) <|
  Sum.elim (fun a => p (.inr (.inl a))+u) <|
  Sum.elim (fun a => p (.inr (.inr (.inl a)))+v) <|
  Sum.elim (fun a => p (.inr (.inr (.inr (.inl a))))+(u-v)) <|
  Sum.elim (fun a => p (.inr (.inr (.inr (.inr (.inl a)))))+u)
    (fun a => p (.inr (.inr (.inr (.inr (.inl a)))))+v)

lemma read_rows (m : Bool) (t : Inputs i j h e z → Bool) :
    Valid m t ↔ ∀ a, rows m i j h e z a (vector t) = 0 ∨ rows m i j h e z a (vector t) = 1 := by
  cases m <;> simp [Valid,read,left,right,rows,Sum.forall,Bool.forall_bool,vector,binary]
    <;> norm_cast

theorem in_cube (m : Bool) (i j h e z : ℕ) (he : 0 < e) :
    amount m i j h e z ∈ linearSizes (4+i+j+h+e+z) := by
  let I := Inputs i j h e z ⊕ Outputs i j h e
  let g := Fintype.equivFin I
  let f := Sum.elim (LinearMap.proj : Inputs i j h e z → (Inputs i j h e z → ℝ) →ₗ[ℝ] ℝ)
    (rows m i j h e z)
  let T := LinearMap.pi fun a => f (g.symm a)
  have input (x : Inputs i j h e z → ℝ) (a) : T x (g (.inl a)) = x a := by simp [T,f]
  have output (x : Inputs i j h e z → ℝ) (a) : T x (g (.inr a)) = rows m i j h e z a x :=
    by simp [T,f]
  have inj : Function.Injective T := by
    intro x y h
    exact funext fun a => by rw [←input x a,←input y a,h]
  refine ⟨_,T.range,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj inj,finrank_pi]
    simp only [Inputs,Fintype.card_sum,Fintype.card_fin,add_assoc]
  rw [←amount_count m i j h e z he,←Nat.card_eq_fintype_card,←Set.ncard_univ]
  apply Set.ncard_congr (fun r _ => T (vector (word r)))
  · intro r _
    refine ⟨⟨_,rfl⟩,fun a => ?_⟩
    obtain ⟨a,rfl⟩ := g.surjective a
    rcases a with a | a
    · rw [input]
      cases h : word r a <;> simp [vector,h,b]
    · rw [output]
      exact (read_rows m _).mp (valid r) _
  · exact fun _ _ _ _ h => word_inj (vector_inj (inj h))
  · rintro y ⟨⟨x,rfl⟩,h⟩
    let t := fun a => decide (x a = 1)
    have hx : vector t = x := by
      ext a
      have w := h (g (.inl a))
      rw [input] at w
      rcases w with h|h <;> simp [vector,b,t,h]
    have hv : Valid m t := by
      apply (read_rows m _).mpr
      intro a
      rw [hx,←output]
      exact h _
    obtain ⟨r,hr⟩ := of_valid hv
    exact ⟨r,Set.mem_univ _,by rw [hr,hx]⟩

end CliqueCounts.Triples
