module

public import Review.CubeSectionProof.CutCost

@[expose] public section
/-!
# The balanced complete bipartite cut

Place an extra fixed zero on the left. Each assignment now defines
one cut, with the orientation determined even for a singleton on the
fixed side. The all-one assignment isolates the fixed zero.
-/
noncomputable section
namespace CubeSections.Cuts
open Finset
open scoped Classical

variable {V : Type} [DecidableEq V]

def cross (p q u v : ℕ) := (p-u)*v + u*(q-v)

def cut (A B S : Finset V) := cross (#A+1) #B #(A ∩ S) #(B ∩ S)

private lemma hits (A S : Finset V) :
    (∑ x ∈ A, if x ∈ S then 1 else 0) = #(A ∩ S) := by
  rw [← card_filter]
  congr 1

private lemma misses (A S : Finset V) :
    (∑ x ∈ A, if x ∈ S then 0 else 1) = #A - #(A ∩ S) := by
  have h :
      (∑ x ∈ A, if x ∈ S then 0 else 1) + (∑ x ∈ A, if x ∈ S then 1 else 0) = #A := by
    rw [← sum_add_distrib]
    have one (x : V) :
        (if x ∈ S then 0 else 1) + (if x ∈ S then 1 else 0) = 1 := by split <;> rfl
    simp [one]
  rw [hits] at h
  omega

private def oneRow (B : Finset V) (x : V) (S : Finset V) :=
  ∑ y ∈ B, if (x ∈ S ↔ y ∈ S) then 0 else 1

private lemma oneRow_eq (B S : Finset V) (x : V) :
    oneRow B x S = if x ∈ S then #B - #(B ∩ S) else #(B ∩ S) := by
  by_cases h : x ∈ S
  · simpa [oneRow,h] using misses B S
  · simp [oneRow,h]

theorem cut_cost (A B : Finset V) : Cost ((#A+1)*#B) (cut A B) := by
  have left : Cost #B (fun S => #(B ∩ S)) := by
    have ha (v : V) : Cost 1 (fun S : Finset V => if v ∈ S then 1 else 0) := by
      simpa using Cost.root {v}
    simpa [hits] using Cost.sum B (fun _ => 1)
      (fun v (S : Finset V) => if v ∈ S then 1 else 0) (fun v _ => ha v)
  have row (x : V) : Cost #B (oneRow B x) := by
    have h (y : V) : Cost 1 (fun S : Finset V => if (x ∈ S ↔ y ∈ S) then 0 else 1) := by
      convert Cost.edge x y using 1
      funext S
      split <;> rfl
    unfold oneRow
    simpa only [sum_const,smul_eq_mul,mul_one] using Cost.sum B (fun _ => 1)
      (fun y (S : Finset V) => if (x ∈ S ↔ y ∈ S) then 0 else 1) (fun y _ => h y)
  have hc := (Cost.sum A (fun _ => #B) (oneRow B) (fun x _ => row x)).add left
  simp only [sum_const,smul_eq_mul] at hc
  rw [Nat.succ_mul]
  convert hc using 1
  funext S
  simp_rw [oneRow_eq]
  have eq (x : V) :
      (if x ∈ S then #B-#(B ∩ S) else #(B ∩ S)) =
      (if x ∈ S then 0 else 1)*#(B ∩ S) + (if x ∈ S then 1 else 0)*(#B-#(B ∩ S)) := by
    split <;> simp
  simp_rw [eq]
  rw [sum_add_distrib,← sum_mul,← sum_mul,hits,misses]
  have := card_le_card (inter_subset_left (s₁ := A) (s₂ := S))
  unfold cut cross
  rw [show #A+1-#(A ∩ S) = #A-#(A ∩ S)+1 by omega]
  ring

end CubeSections.Cuts
