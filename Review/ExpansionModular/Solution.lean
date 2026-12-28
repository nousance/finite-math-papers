module

public import Review.ExpansionProof.Modular

@[expose] public section

namespace FiniteMath.Boundary.Verification

open Filter Matrix Finset
open scoped Classical

/-- The failure event uses the original product law and includes full rational row rank. -/
theorem simultaneous_modular_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ l : ℕ, m ≤ l → l ≤ m + 1 →
      ∀ r p b : ℝ, 0 ≤ r → 1/4 ≤ p → 1/4 ≤ b → r ≤ 3/5 → p ≤ 3/5 → b ≤ 3/5 →
        r + p + b = 1 →
        (∑ x : Fin l → Fin m → Fin 3,
          let A : Matrix (Fin m) (Fin l) ℤ := Matrix.of fun i j => ![(0 : ℤ),1,-1] (x j i)
          if (Function.Injective fun u : Fin m → ℚ => u ᵥ* A.map (Int.castRingHom ℚ)) ∧
              ∃ q : ℕ, 2 ≤ q ∧ ∃ v : Fin m → ℤ,
                (∃ z : Fin m → ℤ, (q : ℤ) ∣ (∑ i, v i * z i) - 1) ∧
                (∀ j, (q : ℤ) ∣ ∑ i, v i * A i j) ∧
                max (16 / (q : ℝ)) (Real.exp (-(c*m))) <
                  ∑ y : Fin m → Fin 3,
                    if (q : ℤ) ∣ ∑ i, v i * ![(0 : ℤ),1,-1] (y i)
                    then ∏ i, ![r,p,b] (y i) else 0
            then ∏ j, ∏ i, ![r,p,b] (x j i) else 0) ≤ Real.exp (-((1/16 : ℝ)*m)) := by
  obtain ⟨c, hc, H⟩ := modular_bound
  refine ⟨c, hc, ?_⟩
  filter_upwards [H] with m h
  intro l hml hlm r p b hr hp hb hr' hp' hb' hsum
  refine le_trans (le_of_eq ?_) (h l hml hlm r p b hr hp hb hr' hp' hb' hsum)
  refine sum_congr rfl fun x _ => ?_
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

#print axioms simultaneous_modular_bound

end FiniteMath.Boundary.Verification
