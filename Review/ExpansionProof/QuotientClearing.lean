module

public import Review.ExpansionProof.Model

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary

open Matrix Finset
open scoped Classical

variable {m l : ℕ} {A : ZMatrix m l}

/-- Clear all entries of a rational rectangular array using a common positive denominator. -/
theorem exists_common_denominator (w : Fin m → Fin l → ℚ) :
    ∃ h : ℕ, 0 < h ∧ ∀ i j, ∃ z : ℤ, (z : ℚ) = (h : ℚ) * w i j := by
  let h := ∏ i, ∏ j, (w i j).den
  refine ⟨h, Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ => (w i j).den_pos)), ?_⟩
  intro i j
  have hd : (w i j).den ∣ h :=
    (dvd_prod_of_mem (fun b => (w i b).den) (mem_univ j)).trans
      (dvd_prod_of_mem (fun a => ∏ b, (w a b).den) (mem_univ i))
  obtain ⟨d, hd⟩ := hd
  refine ⟨(d : ℤ) * (w i j).num, ?_⟩
  rw [hd, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_comm _ (d : ℚ), mul_assoc,
    Rat.den_mul_eq_num]

/-- A matrix of full rational row rank has a positive integer clearing its column lattice. -/
theorem full.exists_clears (hA : full A) : ∃ h : ℕ, 0 < h ∧ clears A h := by
  let f := Int.castRingHom ℚ
  have hsurj : Function.Surjective (A.map f).mulVec :=
    (Matrix.vecMul_injective_iff.mp hA).mulVec_surjective
  obtain ⟨w, hw⟩ := Classical.axiomOfChoice (fun i : Fin m => hsurj (Pi.single i 1))
  obtain ⟨h, hpos, hh⟩ := exists_common_denominator w
  refine ⟨h, hpos, ?_⟩
  intro i
  obtain ⟨u, hu⟩ := Classical.axiomOfChoice (hh i)
  have hcast : f ∘ u = (h : ℚ) • w i := funext hu
  refine ⟨u, ?_⟩
  funext k
  apply Int.cast_injective (α := ℚ)
  change f ((A *ᵥ u) k) = _
  rw [RingHom.map_mulVec, hcast, Matrix.mulVec_smul, hw]
  by_cases hk : k = i <;> simp [hk]

end FiniteMath.Boundary
end
