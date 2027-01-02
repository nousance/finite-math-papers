module

public import Review.ExpansionProof.LinkRankDefs

@[expose] public section

/-! # Normalized four-term relations among five rows -/

noncomputable section
namespace FiniteMath.Boundary.Links.Fiber

open Module Finset Expansion
open scoped Classical Matrix

abbrev Code := Fin 5 → Fin 3

def wallSign (a : Fin 3) : ℝ := if a = 0 then 0 else if a = 1 then 1 else -1

/-- Only one of the five coefficients is zero. Fix the first nonzero sign. -/
def codes : Finset Code :=
  univ.filter fun z : Code =>
    (univ.filter fun i => z i ≠ 0).card = 4 ∧
    (z 0 = 1 ∨ (z 0 = 0 ∧ z 1 = 1))

def relation (z : Code) : Core.Form 5 :=
  ∑ i, wallSign (z i) • (LinearMap.proj i : Core.Form 5)

def wall (z : Code) : Core.Space 5 := LinearMap.ker (relation z)

theorem mem_wall {z : Code} {x : Fin 5 → ℝ} :
    x ∈ wall z ↔ ∑ i, wallSign (z i) * x i = 0 := by
  simp [wall, relation, LinearMap.sum_apply]

end FiniteMath.Boundary.Links.Fiber
end
