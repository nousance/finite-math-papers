module

public import Review.ExpansionProof.SixLabelDefs

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth

open Module Finset Function Core
open scoped Classical

variable {m : ℕ}

namespace FourCube

/-!
# Projective columns of a four-row sign basis

The two parity classes are orthogonal bases of the four-dimensional
coefficient space. Two vertices from different classes have inner product
of absolute value two. We work with one orientation of each vertex pair.
-/

abbrev Index := Fin 4
abbrev Ray := Bool × Index
abbrev Coeff := Index → ℝ

def pattern (p : Ray) : Index → Bool :=
  if p.1 then
    ![![false,true,true,true], ![true,false,true,true],
      ![true,true,false,true], ![true,true,true,false]] p.2
  else
    ![![true,true,true,true], ![true,true,false,false],
      ![true,false,true,false], ![true,false,false,true]] p.2

def vertex (p : Ray) : Coeff := signs (pattern p)

def dot (x y : Coeff) : ℝ := ∑ i, x i * y i

theorem dot_smul (r : ℝ) (x y : Coeff) : dot (r • x) y = r * dot x y := by
  simp [dot, mul_sum, mul_assoc]

theorem dot_add (x y z : Coeff) : dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, sum_add_distrib]

theorem dot_comm (x y : Coeff) : dot x y = dot y x :=
  sum_congr rfl fun _ _ => mul_comm ..

theorem same (b : Bool) (i j : Index) :
    dot (vertex (b,i)) (vertex (b,j)) = if i = j then 4 else 0 := by
  cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [dot, vertex, signs, pattern, sign, FiniteMath.Review.ExpansionGeometry.sign,
      Fin.sum_univ_four]

theorem cross (b : Bool) (i j : Index) :
    dot (vertex (b,i)) (vertex (!b,j)) = 2 ∨
    dot (vertex (b,i)) (vertex (!b,j)) = -2 := by
  cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [dot, vertex, signs, pattern, sign, FiniteMath.Review.ExpansionGeometry.sign,
      Fin.sum_univ_four]

theorem reconstruct (b : Bool) (x : Coeff) (i : Index) :
    ∑ j, dot x (vertex (b,j)) * vertex (b,j) i = 4 * x i := by
  cases b <;> fin_cases i <;>
    norm_num [dot, vertex, signs, pattern, sign, FiniteMath.Review.ExpansionGeometry.sign,
      Fin.sum_univ_four] <;> ring

theorem determined (b : Bool) {x y : Coeff}
    (h : ∀ j, dot x (vertex (b,j)) = dot y (vertex (b,j))) : x = y := by
  funext i
  apply mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0)
  rw [← reconstruct b x i, ← reconstruct b y i]
  exact sum_congr rfl fun j _ => by rw [h j]

def twist (b a : Bool) := if b then a else !a

@[simp] theorem sign_twist (b a : Bool) : sign (twist b a) = sign b * sign a := by
  cases b <;> cases a <;> norm_num [twist, sign, FiniteMath.Review.ExpansionGeometry.sign]

@[simp] theorem twist_true (a : Bool) : twist true a = a := rfl

@[simp] theorem twist_twice (b a : Bool) : twist b (twist b a) = a := by
  cases b <;> simp [twist]

def decode (p : Ray × Bool) : Index → Bool := fun i => twist p.2 (pattern p.1 i)

theorem signs_decode (p : Ray × Bool) : signs (decode p) = sign p.2 • vertex p.1 := by
  funext i
  exact sign_twist ..

theorem decode_bijective : Bijective decode := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp [Ray, Index]⟩
  rintro ⟨⟨a,i⟩,u⟩ ⟨⟨b,j⟩,v⟩ he
  have h := congrArg (fun w => dot (signs w) (vertex (a,i))) he
  simp only [signs_decode, dot_smul, same, ↓reduceIte] at h
  by_cases hab : b = a
  · subst b
    rw [same] at h
    by_cases hji : j = i
    · subst j
      rw [ite_eq_left rfl] at h
      have : u = v := FiniteMath.Review.ExpansionGeometry.sign_injective
        (mul_right_cancel₀ (by norm_num : (4:ℝ) ≠ 0) h)
      rw [this]
    · rw [ite_eq_right hji, mul_zero] at h
      exact (mul_ne_zero (sign_ne_zero _) (by norm_num : (4:ℝ) ≠ 0) h).elim
  · have hb : b = !a := by cases a <;> cases b <;> simp_all
    subst b
    rw [dot_comm (vertex (!a,j))] at h
    rcases cross a i j with hc|hc <;>
      rcases sign_cases u with hu|hu <;> rcases sign_cases v with hv|hv <;>
      norm_num [hc, hu, hv] at h

def columnEquiv : Ray × Bool ≃ (Index → Bool) :=
  Equiv.ofBijective decode decode_bijective

end FourCube

end FiniteMath.Boundary.Expansion.Sixth
end
