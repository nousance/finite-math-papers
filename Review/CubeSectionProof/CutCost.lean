module

public import Review.CubeSectionProof.CutSection

@[expose] public section
/-!
# Adding and repeating costs on the same controls
-/
noncomputable section
namespace CubeSections
open Finset
open scoped Classical

variable {V : Type}

/-- Use exactly m additional input bits. At S, exactly f(S) of them are forced. -/
def Cost (m : ℕ) (f : Finset V → ℕ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (P : Reader V Y), Fintype.card Y = m ∧ ∀ S, P.loss S = f S

namespace Cost
variable {m l : ℕ} {f g : Finset V → ℕ}

theorem zero (V : Type) : Cost 0 (fun _ : Finset V => 0) := by
  refine ⟨Empty,inferInstance,⟨fun _ => none,fun _ => ∅⟩,by simp,?_⟩
  simp [Reader.loss]

theorem add (hf : Cost m f) (hg : Cost l g) : Cost (m+l) (fun S => f S + g S) := by
  obtain ⟨X,_,P,hx,hP⟩ := hf
  obtain ⟨Y,_,Q,hy,hQ⟩ := hg
  let R : Reader V (X ⊕ Y) := ⟨Sum.elim P.ref Q.ref,Sum.elim P.read Q.read⟩
  refine ⟨_,inferInstance,R,by simp [hx,hy],fun S => ?_⟩
  dsimp only
  rw [← hP,← hQ]
  unfold Reader.loss
  rw [Fintype.sum_sum_type]
  congr 1

theorem scale (hf : Cost m f) (t : ℕ) : Cost (t*m) (fun S => t*f S) := by
  induction t with
  | zero => simpa using zero V
  | succ t ih => simpa only [Nat.succ_mul] using ih.add hf

theorem pad (hf : Cost m f) (hle : m ≤ l) : Cost l f := by
  let P : Reader V (Fin (l-m)) := ⟨fun _ => none,fun _ => ∅⟩
  have h : Cost (l-m) (fun _ : Finset V => 0) :=
    ⟨_,inferInstance,P,by simp,by simp [Reader.loss,Reader.agrees,P]⟩
  simpa [Nat.add_sub_of_le hle] using hf.add h

theorem sum {ι : Type} (A : Finset ι) (n : ι → ℕ) (F : ι → Finset V → ℕ)
    (h : ∀ i ∈ A, Cost (n i) (F i)) :
    Cost (∑ i ∈ A, n i) (fun S => ∑ i ∈ A, F i S) := by
  induction A using Finset.induction_on with
  | empty => simpa using zero V
  | @insert a A ha ih =>
    simpa only [sum_insert ha] using
      (h a (mem_insert_self ..)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem single (v : Option V) (A : Finset V) :
    Cost 1 (fun S : Finset V => if ∀ i ∈ A, (i ∈ S ↔ Reader.label S v) then 0 else 1) :=
  ⟨Unit,inferInstance,⟨fun _ => v,fun _ => A⟩,by simp,fun S => by
    rw [Reader.loss,Fintype.sum_unique]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)⟩

theorem root (A : Finset V) : Cost 1 (fun S => if Disjoint A S then 0 else 1) := by
  have h := single none A
  simpa [Reader.label,disjoint_left] using h

theorem edge (u v : V) :
    Cost 1 (fun S : Finset V => if (u ∈ S ↔ v ∈ S) then 0 else 1) := by
  simpa [Reader.label] using single (some v) {u}

theorem value [Fintype V] (hf : Cost m f) :
    (∑ S, 2^(m-f S)) ∈ linearSizes (Fintype.card V + m) := by
  obtain ⟨Y,_,P,rfl,h⟩ := hf
  simpa only [h] using P.section_size

end Cost
end CubeSections
