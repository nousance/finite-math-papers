module

public import Review.ExpansionProof.Model
public import Review.ExpansionProof.QuotientCounts
public import Review.ExpansionProof.BorderDefs

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary

open Matrix Finset
open scoped Classical

variable {m l : ℕ} {A : ZMatrix m l}

open FiniteMath.Review.ExpansionIndex.Characters

/-- A primitive modular row exists exactly at the positive divisors of the
column quotient exponent. No primality assumption is needed. -/
theorem full.deficient_iff_dvd_exponent (hA : full A) {q : ℕ} (hq : 0 < q) :
    deficient q A ↔ q ∣ AddMonoid.exponent (ColumnQuotient A) := by
  have : NeZero q := ⟨hq.ne'⟩
  have : Finite (ColumnQuotient A) := hA.finite_columnQuotient
  rw [← complex_character_exponent]
  constructor
  · rintro ⟨v, hprim, hv⟩
    have he := (phase_order_eq_iff_surjective (quotientRowHom hv)).mpr
      ((quotientRowHom_surjective_iff hv).mpr hprim)
    exact he ▸ Monoid.order_dvd_exponent ((cyclicPhase q).compAddMonoidHom (quotientRowHom hv))
  · intro hd
    obtain ⟨ψ, hψ⟩ := Monoid.exists_orderOf_eq_exponent (G := ColumnDual A)
      Monoid.ExponentExists.of_finite
    change q ∣ Monoid.exponent (ColumnDual A) at hd
    rw [← hψ] at hd
    have horder := orderOf_pow_orderOf_div (orderOf_pos ψ).ne' hd
    let w := (annRowsEquiv A q).symm ⟨_, horder⟩
    exact ⟨liftRow w.val, mem_annRows.mp w.property⟩

/-- The deterministic implication for the normalized moderate-order count.
Only the prime exclusion, the two numerical cutoffs and the original large
exponent event are assumed. -/
theorem largeExponent.count_lower {κ z B : ℝ} (hA : largeExponent κ A)
    (hz : 1 ≤ z) (hzk : z ≤ Real.exp (κ * m)) (hB : 2 * z ^ 2 ≤ B)
    (hp : ¬ ∃ p : ℕ, p.Prime ∧ z < (p : ℝ) ∧ deficient p A) :
    z / 2 ≤ (Y B A : ℝ) / (K₂ A : ℝ) := by
  have : Finite (ColumnQuotient A) := hA.1.finite_columnQuotient
  rw [hA.1.Y_eq_characterCount B, K₂_eq_parityKernel A]
  apply character_ratio_of_exponent (parityKernel (ColumnDual A)) (fun _ hk => hk) hz _ _ hB
  · rw [complex_character_exponent]
    exact hzk.trans hA.le_quotient_exponent
  · intro p hprime hd
    rw [complex_character_exponent] at hd
    exact le_of_not_gt fun hgt =>
      hp ⟨p, hprime, hgt, (hA.1.deficient_iff_dvd_exponent hprime.pos).mpr hd⟩

end FiniteMath.Boundary
end
