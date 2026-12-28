module

public import Review.ExpansionProof.ExpansionDefs

@[expose] public section

/-!
# Direction classes for planes of relations

The three signed sums agree. An empty last block imposes independent
zero sums on the two nonempty blocks.
-/

noncomputable section

namespace FiniteMath.Boundary.Classes

open Finset
open scoped Classical

variable {s : ℕ}

def block (f : Fin s → Fin 3) (j : Fin 3) : Finset (Fin s) :=
  univ.filter (fun i => f i = j)

@[simp] theorem mem_block {f : Fin s → Fin 3} {i : Fin s} {j : Fin 3} :
    i ∈ block f j ↔ f i = j := by simp [block]

def present (f : Fin s → Fin 3) : Prop :=
  (block f 0).Nonempty ∧ (block f 1).Nonempty

def total (f : Fin s → Fin 3) (b : Fin s → Bool) (j : Fin 3) (x : Fin s → ℝ) : ℝ :=
  ∑ i ∈ block f j, Core.sign (b i) * x i

theorem total_zero (f : Fin s → Fin 3) (b : Fin s → Bool) (j : Fin 3) :
    total f b j 0 = 0 := by simp [total]

theorem total_add (f : Fin s → Fin 3) (b : Fin s → Bool) (j : Fin 3) (x y : Fin s → ℝ) :
    total f b j (x + y) = total f b j x + total f b j y := by
  simp [total, mul_add, sum_add_distrib]

theorem total_smul (f : Fin s → Fin 3) (b : Fin s → Bool) (j : Fin 3) (a : ℝ)
    (x : Fin s → ℝ) : total f b j (a • x) = a * total f b j x := by
  simp [total, mul_sum, mul_left_comm]

def plane (f : Fin s → Fin 3) (b : Fin s → Bool) : Core.Space s where
  carrier := {x | total f b 0 x = total f b 2 x ∧ total f b 1 x = total f b 2 x}
  zero_mem' := by simp [total_zero]
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    simp [total_add,hx,hx',hy,hy']
  smul_mem' := by
    rintro a x ⟨hx,hx'⟩
    simp [total_smul,hx,hx']

@[simp] theorem mem_plane {f : Fin s → Fin 3} {b : Fin s → Bool} {x : Fin s → ℝ} :
    x ∈ plane f b ↔ total f b 0 x = total f b 2 x ∧ total f b 1 x = total f b 2 x :=
  Iff.rfl

end FiniteMath.Boundary.Classes

namespace FiniteMath.Boundary.Expansion.Sixth

/-- Contribution on a fixed support of size s, including the eight-label
boundary family. The six- and seven-label boundary counts are separate. -/
def classWeight (s : ℕ) (g : ℝ → ℝ) : ℝ :=
  (if s = 3 then 4 * g (1/4) else 0) +
  (if s = 4 then 12 * g (1/4) else 0) +
  (if s = 5 then 160 * g (3/16) else 0) +
  (if s = 6 then 240 * g (3/16) + 480 * g (5/32) else 0) +
  (if s = 7 then 1344 * g (5/32) + 4480 * g (9/64) else 0) +
  (if s = 8 then 1792 * g (5/32) + 2240 * g (9/64) + 26880 * g (1/8) else 0) +
  (if s = 9 then 9216 * g (35/256) else 0) +
  (if s = 10 then 11520 * g (35/256) else 0)

end FiniteMath.Boundary.Expansion.Sixth

end
