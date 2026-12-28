module

public import Review.ExpansionProof.SixLabelReduced

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth

open Module Finset Function Core
open scoped Classical

variable {m : ℕ}

namespace FourCube

/-!
# A five-column circuit

Each column opposite a complete class has twice its value equal to a
signed sum of the four values in that class. This identity rules out
exactly one zero among the four ordinary positions by parity.
-/

theorem UnitSign.mul {a b : ℝ} (ha : UnitSign a) (hb : UnitSign b) :
    UnitSign (a * b) := by
  obtain ⟨c,rfl⟩ := ha
  exact hb.with_orientation c

theorem UnitSign.ne_zero {a : ℝ} (ha : UnitSign a) : a ≠ 0 := by
  obtain ⟨c,rfl⟩ := ha
  exact sign_ne_zero c

theorem UnitSign.cases {a : ℝ} (ha : UnitSign a) : a = 1 ∨ a = -1 := by
  obtain ⟨c,rfl⟩ := ha
  exact sign_cases _

theorem circuit (b : Bool) (x q : Coeff) :
    (∑ i, dot x (vertex (b,i)) * (dot (vertex (b,i)) q / 2)) = 2 * dot x q := by
  have he : (∑ i, dot x (vertex (b,i)) * dot (vertex (b,i)) q) = 4 * dot x q := by
    calc
      _ = ∑ i, ∑ k, dot x (vertex (b,i)) * vertex (b,i) k * q k := by
        apply sum_congr rfl
        intro i _
        rw [show dot (vertex (b,i)) q = ∑ k, vertex (b,i) k * q k from rfl, mul_sum]
        exact sum_congr rfl fun _ _ => (mul_assoc ..).symm
      _ = ∑ k, (4 * x k) * q k := by
        rw [sum_comm]
        exact sum_congr rfl fun k _ => by rw [← sum_mul, reconstruct]
      _ = 4 * dot x q := by simp [dot, mul_sum, mul_assoc]
  simp_rw [← mul_div_assoc]
  rw [← sum_div, he]
  ring

theorem circuit_sign (b : Bool) (i j : Index) :
    UnitSign (dot (vertex (b,i)) (vertex (!b,j)) / 2) := by
  rcases cross b i j with h|h
  · exact ⟨true, by rw [h, show sign true = 1 from rfl]; norm_num⟩
  · exact ⟨false, by rw [h, show sign false = -1 from rfl]; norm_num⟩

theorem three_ne_two {u v w a : ℝ}
    (hu : UnitSign u) (hv : UnitSign v) (hw : UnitSign w) (ha : UnitSign a) :
    u + v + w ≠ 2 * a := by
  rcases hu.cases with h|h <;> rcases hv.cases with g|g <;>
    rcases hw.cases with e|e <;> rcases ha.cases with f|f <;> norm_num [h,g,e,f]

theorem parity_contradiction {f : Index → ℝ} {a : ℝ} (i : Index)
    (hz : f i = 0) (hs : ∀ k, k ≠ i → UnitSign (f k))
    (ha : UnitSign a) (h : ∑ k, f k = 2 * a) : False := by
  rw [Fin.sum_univ_four] at h
  fin_cases i
  · apply three_ne_two (hs 1 (by decide)) (hs 2 (by decide)) (hs 3 (by decide)) ha
    change f 0 = 0 at hz
    simpa [hz] using h
  · apply three_ne_two (hs 0 (by decide)) (hs 2 (by decide)) (hs 3 (by decide)) ha
    change f 1 = 0 at hz
    simpa [hz] using h
  · apply three_ne_two (hs 0 (by decide)) (hs 1 (by decide)) (hs 3 (by decide)) ha
    change f 2 = 0 at hz
    simpa [hz] using h
  · apply three_ne_two (hs 0 (by decide)) (hs 1 (by decide)) (hs 2 (by decide)) ha
    change f 3 = 0 at hz
    simpa [hz] using h

theorem circuit_excludes_zero {b : Bool} {i j : Index} {x : Coeff}
    (hz : dot x (vertex (b,i)) = 0)
    (hs : ∀ k, k ≠ i → UnitSign (dot x (vertex (b,k))))
    (ht : UnitSign (dot x (vertex (!b,j)))) : False := by
  exact parity_contradiction i (by rw [hz, zero_mul])
    (fun k hk => (hs k hk).mul (circuit_sign b k j)) ht (circuit b x (vertex (!b,j)))

end FourCube

end FiniteMath.Boundary.Expansion.Sixth
end
