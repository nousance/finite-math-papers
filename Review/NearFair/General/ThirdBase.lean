module

public import Review.NearFair.General.ThirdThetaRates
public import Review.NearFair.General.RectangularProbability
public import Review.NearFair.Analytic.RectangularMissing

@[expose] public section

namespace NearFair.General
open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic
noncomputable section

/-- The third-scale wide-matrix remainder with every analytic input discharged. -/
theorem uniformExp_wide_noTheta (a : ℕ) (ha : 1 ≤ a) :
    UniformExp (fun n p => prob (bernMat p (Fin (n - a)) (Fin n))
      WideNoThetaDefect) (29 / 200) :=
  uniformExp_wide_noTheta_of_rectangular ha
    (uniformExp_rectangular_third_missing (a + 1) (by omega))

/-- The special corank-three base needed to continue the third-scale induction.
This is the actual pairless square-matrix event, with no unproved premises. -/
theorem uniformExp_pairless_rankThree :
    UniformExp (fun n p => U p 3 n) (73 / 1000) :=
  uniformExp_pairless_rankThree_of_rectangular
    (uniformExp_rectangular_third_missing 2 (by norm_num))

theorem strictRate_pairless_rankThree :
    StrictRate (fun n p => U p 3 n) ((123 / 200 : ℝ) * (1 / 2) ^ 3) :=
  ⟨73 / 1000, by norm_num, by norm_num, uniformExp_pairless_rankThree⟩

#print axioms uniformExp_wide_noTheta
#print axioms uniformExp_pairless_rankThree
#print axioms strictRate_pairless_rankThree

end
end NearFair.General
