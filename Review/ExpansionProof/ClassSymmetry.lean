module

public import Review.ExpansionProof.ClassPlane

@[expose] public section

/-!
# Intrinsic classes and orientations

A two-coordinate test vector recovers the partition into parallel
directions and the relative orientation inside each part. When all
three directions occur, a vector on a transversal fixes the remaining
orientation ratios.
-/

noncomputable section
namespace FiniteMath.Boundary.Classes

open Finset Function
open scoped Classical

variable {s : ℕ} {f g : Fin s → Fin 3} {b c : Fin s → Bool}

def orient (a b : Bool) : Bool := if a then b else !b

theorem orient_cancel (a b : Bool) : orient (orient a b) b = a := by
  cases a <;> cases b <;> rfl

theorem orient_inj (b : Bool) : Injective (fun a => orient a b) := by
  intro a d h
  simpa only [orient_cancel] using congrArg (fun x => orient x b) h

theorem sign_orient (a b : Bool) : Core.sign (orient a b) = Core.sign a * Core.sign b := by
  cases a <;> cases b <;>
    norm_num [orient,Core.sign,FiniteMath.Review.ExpansionGeometry.sign]

theorem total_relabel (f : Fin s → Fin 3) (b : Fin s → Bool)
    (σ : Equiv.Perm (Fin 3)) (j : Fin 3) (x : Fin s → ℝ) :
    total (σ ∘ f) b (σ j) x = total f b j x := by
  have h : block (σ ∘ f) (σ j) = block f j := by ext i; simp
  rw [total,h,total]

theorem plane_relabel (f : Fin s → Fin 3) (b : Fin s → Bool)
    (σ : Equiv.Perm (Fin 3)) : plane (σ ∘ f) b = plane f b := by
  ext x
  rw [mem_plane_iff_const,mem_plane_iff_const]
  constructor
  · intro h i j
    simpa only [total_relabel] using h (σ i) (σ j)
  · intro h i j
    obtain ⟨i,rfl⟩ := σ.surjective i
    obtain ⟨j,rfl⟩ := σ.surjective j
    rw [total_relabel,total_relabel,h]

theorem total_orient (f : Fin s → Fin 3) (b : Fin s → Bool) (o : Fin 3 → Bool)
    (j : Fin 3) (x : Fin s → ℝ) :
    total f (fun i => orient (o (f i)) (b i)) j x = Core.sign (o j) * total f b j x := by
  rw [total,total,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mem_block] at hi
  rw [hi,sign_orient,mul_assoc]

theorem plane_orient (f : Fin s → Fin 3) (b : Fin s → Bool) (a : Bool) :
    plane f (fun i => orient a (b i)) = plane f b := by
  ext x
  rw [mem_plane,mem_plane]
  simp only [total_orient f b (fun _ => a),mul_right_inj' (Core.sign_ne_zero a)]

theorem plane_orient_two (hf : block f 2 = ∅) (b : Fin s → Bool) (a d : Bool) :
    plane f (fun i => orient (if f i = 0 then a else d) (b i)) = plane f b := by
  have hz (u : Fin s → Bool) (x : Fin s → ℝ) : total f u 2 x = 0 := by simp [total,hf]
  ext x
  rw [mem_plane,mem_plane,hz,hz b]
  simp [total_orient f b (fun j => if j = 0 then a else d)]

/-- The signed unit at i minus the signed unit at j has all class sums
zero. Its expression in another presentation recovers the common class
and the relative sign. -/
theorem same_direction (h : plane f b = plane g c) {i j : Fin s} (hij : f i = f j) :
    g i = g j ∧ orient (c i) (b i) = orient (c j) (b j) := by
  let x : Fin s → ℝ := Pi.single i (Core.sign (b i)) - Pi.single j (Core.sign (b j))
  have hx : x ∈ plane f b := by
    rw [mem_plane]
    simp [x,total_sub,total_single,hij]
  rw [h] at hx
  have hex : ∀ a d : Fin 3, ∃ k : Fin 3, a ≠ k ∧ d ≠ k := by decide
  obtain ⟨k,hik,hjk⟩ := hex (g i) (g j)
  have he := mem_plane_iff_const.mp hx (g i) k
  simp only [x,total_sub,total_single,ite_eq_right hik,ite_eq_right hjk,ite_true,sub_self,
    sub_eq_zero] at he
  split at he
  · rename_i h'
    exact ⟨h'.symm, FiniteMath.Review.ExpansionGeometry.sign_injective
      ((sign_orient ..).trans (he.trans (sign_orient ..).symm))⟩
  · simp at he

theorem all_present (hf : present f) (ht : block f 2 ≠ ∅) :
    Surjective f := by
  intro j
  fin_cases j
  · obtain ⟨i,hi⟩ := hf.1
    exact ⟨i,mem_block.mp hi⟩
  · obtain ⟨i,hi⟩ := hf.2
    exact ⟨i,mem_block.mp hi⟩
  · obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp ht
    exact ⟨i,mem_block.mp hi⟩

theorem permutation_of_eq (hf : Surjective f) (h : plane f b = plane g c) :
    ∃ σ : Equiv.Perm (Fin 3), g = σ ∘ f := by
  choose t ht using hf
  have hi : Injective (g ∘ t) := by
    intro i j he
    simpa only [ht] using (same_direction h.symm (i := t i) (j := t j) he).1
  let σ := Equiv.ofBijective (g ∘ t)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩)
  exact ⟨σ, funext fun i => (same_direction h (ht (f i)).symm).1⟩

/-- A transversal gives all three sums equal to one. The same vector in
the second orientation makes each sum the sign ratio on that part. -/
theorem orient_of_eq (hf : Surjective f) (h : plane f b = plane f c) :
    ∃ a : Bool, c = fun i => orient a (b i) := by
  choose t ht using hf
  let x : Fin s → ℝ := Pi.single (t 0) (Core.sign (b (t 0))) +
    Pi.single (t 1) (Core.sign (b (t 1))) + Pi.single (t 2) (Core.sign (b (t 2)))
  have he (d : Fin s → Bool) (j : Fin 3) :
      total f d j x = Core.sign (orient (d (t j)) (b (t j))) := by
    fin_cases j <;> simp [x,total_add,total_single,ht,sign_orient]
  have hx : x ∈ plane f b := by
    rw [mem_plane]
    simp only [he,sign_orient,Core.sign_mul_self,and_self]
  rw [h] at hx
  refine ⟨orient (c (t 0)) (b (t 0)), ?_⟩
  funext i
  have hu := mem_plane_iff_const.mp hx (f i) 0
  rw [he,he] at hu
  have hv := (same_direction h (i := i) (ht (f i)).symm).2
  rw [← FiniteMath.Review.ExpansionGeometry.sign_injective hu,← hv,orient_cancel]

end FiniteMath.Boundary.Classes
end
