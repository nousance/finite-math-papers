module

public import Review.CubeSectionProof.CutRows

@[expose] public section
/-!
# Realizing the cut formula as the size of a real linear section

Retain the input coordinates and append y + x_i - x_ref for each
requested comparison. A missing reference is interpreted as zero.
-/
noncomputable section
namespace CubeSections.Reader
open Finset Module
open scoped Classical

variable {V Y : Type}

private def bits (p : Finset V × Finset Y) : V ⊕ Y → ℝ :=
  Sum.elim (vector p.1) (vector p.2)

private lemma bits_inj : Function.Injective (bits (V := V) (Y := Y)) := by
  intro p q h
  exact Prod.ext (vector_inj (funext fun i => congrFun h (.inl i)))
    (vector_inj (funext fun y => congrFun h (.inr y)))

private def base (a : Option V) : (V ⊕ Y → ℝ) →ₗ[ℝ] ℝ :=
  match a with
  | none => 0
  | some i => LinearMap.proj (.inl i)

private def row (P : Reader V Y) (y : Y) (i : V) : (V ⊕ Y → ℝ) →ₗ[ℝ] ℝ :=
  if i ∈ P.read y then LinearMap.proj (.inr y) + LinearMap.proj (.inl i) - base (P.ref y)
  else 0

private lemma row_ok (P : Reader V Y) (p : Finset V × Finset Y) (y : Y) (i : V) :
    (P.row y i (bits p) = 0 ∨ P.row y i (bits p) = 1) ↔
    i ∈ P.read y → ((i ∈ p.1 ↔ label p.1 (P.ref y)) ∨ (y ∈ p.2 ↔ label p.1 (P.ref y))) := by
  have hb : base (P.ref y) (bits p) = if label p.1 (P.ref y) then 1 else 0 := by
    cases P.ref y <;> simp [base,bits,vector,label]
    split <;> rename_i h <;> simp [h]
  by_cases hi : i ∈ P.read y
  · simp only [row,hi,ite_true,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.proj_apply,hb]
    by_cases hl : label p.1 (P.ref y) <;> by_cases hv : i ∈ p.1 <;> by_cases hy : y ∈ p.2 <;>
      norm_num [bits,vector,hl,hv,hy]
  · simp [row,hi]

variable [Fintype Y]

private lemma all_ok (P : Reader V Y) (p : Finset V × Finset Y) :
    (∀ y i, P.row y i (bits p) = 0 ∨ P.row y i (bits p) = 1) ↔ p.2 ∈ P.rows p.1 := by
  simp only [row_ok,mem_rows,mem_free,agrees]
  constructor
  · intro h y hn
    by_contra hc
    exact hn (fun i hi => (h y i hi).resolve_right hc)
  · intro h y i hi
    by_cases hy : y ∈ p.2 ↔ label p.1 (P.ref y)
    · exact .inr hy
    exact .inl (not_not.mp (mt (h y) hy) i hi)

variable [Fintype V]

theorem section_size (P : Reader V Y) :
    (∑ S, 2^(Fintype.card Y - P.loss S)) ∈ linearSizes (Fintype.card V + Fintype.card Y) := by
  let I := (V ⊕ Y) ⊕ (Y × V)
  let e := Fintype.equivFin I
  let f : I → (V ⊕ Y → ℝ) →ₗ[ℝ] ℝ := Sum.elim LinearMap.proj (fun yi => P.row yi.1 yi.2)
  let T := LinearMap.pi fun i => f (e.symm i)
  have input (x : V ⊕ Y → ℝ) (i : V ⊕ Y) : T x (e (.inl i)) = x i := by
    simp [T,f]
  have output (x : V ⊕ Y → ℝ) (y : Y) (i : V) : T x (e (.inr (y,i))) = P.row y i x := by
    simp [T,f]
  have inj : Function.Injective T := by
    intro x y h
    exact funext fun i => by rw [← input x i,← input y i,h]
  refine ⟨_,T.range,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj inj,finrank_pi,Fintype.card_sum]
  rw [← pairs_card,← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun p _ => T (bits p))
  · intro p hp
    refine ⟨⟨_,rfl⟩,fun i => ?_⟩
    obtain ⟨i,rfl⟩ := e.surjective i
    rcases i with i | ⟨y,i⟩
    · rw [input]
      cases i <;> simp [bits,vector] <;> tauto
    · rw [output]
      exact (P.all_ok p).mpr (mem_pairs.mp hp) y i
  · exact fun _ _ _ _ h => bits_inj (inj h)
  · rintro z ⟨⟨x,rfl⟩,h⟩
    let p := (univ.filter fun i => x (.inl i) = 1, univ.filter fun y => x (.inr y) = 1)
    have eq : bits p = x := by
      ext i
      have hi := h (e (.inl i))
      rw [input] at hi
      cases i <;> rcases hi with h|h <;> simp [bits,vector,p,h]
    refine ⟨p,mem_pairs.mpr ((P.all_ok p).mp ?_),congrArg _ eq⟩
    intro y i
    rw [eq,← output]
    exact h _

end CubeSections.Reader
