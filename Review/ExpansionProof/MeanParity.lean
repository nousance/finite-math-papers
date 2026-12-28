module

public import Review.ExpansionProof.MeanDefs

@[expose] public section

/-! # Counting parity-compatible primitive rows -/

noncomputable section
namespace FiniteMath.Boundary

open Finset
open scoped Classical

namespace Mean

variable {m l q : ℕ}

/-- The bit row obtained by reducing the canonical representatives. -/
def parity (v : Fin m → Fin q) : Fin m → Fin 2 :=
  fun i => ⟨(v i).val % 2, Nat.mod_lt _ (by decide)⟩

/-- The fixed candidates compatible with the parity constraints of M.
Here M will be the binary visibility mask, fixed before drawing signs. -/
def candidates (q : ℕ) (M : ZMatrix m l) : Finset (Fin m → Fin q) :=
  univ.filter fun v => primitive q (liftRow v) ∧ (Even q → parity v ∈ parityRows M)

theorem mem_candidates {M : ZMatrix m l} {v : Fin m → Fin q} :
    v ∈ candidates q M ↔ primitive q (liftRow v) ∧ (Even q → parity v ∈ parityRows M) := by
  simp [candidates]

theorem kills_parity {A : ZMatrix m l} {v : Fin m → Fin q} (hq : Even q)
    (hv : kills q (liftRow v) A) : kills 2 (liftRow (parity v)) A := by
  have hd : (2 : ℤ) ∣ (q : ℤ) := by exact_mod_cast even_iff_two_dvd.mp hq
  intro j
  have hdiff : (2 : ℤ) ∣ (∑ i, liftRow v i * A i j) - ∑ i, liftRow (parity v) i * A i j := by
    rw [← sum_sub_distrib]
    refine dvd_sum fun i _ => ?_
    rw [← sub_mul]
    apply dvd_mul_of_dvd_left
    refine ⟨((v i).val / 2 : ℕ), ?_⟩
    unfold liftRow parity
    dsimp only
    omega
  simpa only [Nat.cast_ofNat, sub_sub_cancel] using dvd_sub (hd.trans (hv j)) hdiff

/-- If the parity kernels coincide, filtering the fixed candidates by the
actual annihilation equations gives precisely the rows being counted. -/
theorem annRows_eq_filter {A M : ZMatrix m l}
    (h : ∀ v : Fin m → ℤ, kills 2 v A ↔ kills 2 v M) (q : ℕ) :
    annRows q A = (candidates q M).filter (fun v => kills q (liftRow v) A) := by
  ext v
  rw [mem_annRows, mem_filter, mem_candidates]
  exact ⟨fun ⟨hp, hk⟩ => ⟨⟨hp, fun he => mem_parityRows.mpr
    ((h _).mp (kills_parity he hk))⟩, hk⟩, fun ⟨⟨hp, _⟩, hk⟩ => ⟨hp, hk⟩⟩

theorem K₂_eq {A M : ZMatrix m l} (h : ∀ v : Fin m → ℤ, kills 2 v A ↔ kills 2 v M) :
    K₂ A = K₂ M := by
  have he : parityRows A = parityRows M := by
    ext v
    rw [mem_parityRows, mem_parityRows]
    exact h _
  rw [K₂, K₂, he]

/-- For even q the parity row and the integer half-quotients determine the
entire row. The number of allowed parity rows is exactly the normalization. -/
theorem card_candidates_even (M : ZMatrix m l) (hq : Even q) :
    (candidates q M).card ≤ K₂ M * (q / 2) ^ m := by
  obtain ⟨n, hn⟩ := hq
  let half (v : Fin m → Fin q) (i : Fin m) : Fin (q / 2) :=
    ⟨(v i).val / 2, by have hi := (v i).isLt; omega⟩
  have hinj : Function.Injective (fun v => (parity v, half v)) := by
    intro v w h
    funext i
    apply Fin.ext
    have h₁ := congrArg (fun t => (t.1 i).val) h
    have h₂ := congrArg (fun t => (t.2 i).val) h
    dsimp [parity, half] at h₁ h₂
    omega
  calc
    _ ≤ (parityRows M ×ˢ (univ : Finset (Fin m → Fin (q / 2)))).card := by
      refine card_le_card_of_injOn (fun v => (parity v, half v)) ?_ hinj.injOn
      intro v hv
      exact mem_product.mpr ⟨(mem_candidates.mp hv).2 ⟨n, hn⟩, mem_univ _⟩
    _ = _ := by rw [card_product, card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, K₂]

theorem card_candidates (M : ZMatrix m l) (q : ℕ) :
    (candidates q M).card ≤ q ^ m := by
  simpa only [Fintype.card_fun, Fintype.card_fin] using card_le_univ (candidates q M)

/-- For m+1 columns the per-row Fourier cost cancels both the row count
and the parity normalization, leaving a reciprocal-order factor. -/
theorem weighted_card (M : ZMatrix m l) (hq : 1 ≤ q) :
    ((candidates q M).card : ℝ) *
        ((if Even q then 2 else 1 : ℝ) / (q : ℝ)) ^ (m + 1) ≤
      2 / (q : ℝ) * K₂ M := by
  have hqr : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have haux (a b : ℝ) (ha : 0 ≤ a) (ha₂ : a ≤ 2) (hab : b * a = q)
      (hcard : ((candidates q M).card : ℝ) ≤ K₂ M * b ^ m) :
      ((candidates q M).card : ℝ) * (a / q) ^ (m + 1) ≤ 2 / (q : ℝ) * K₂ M := by
    have hcancel : b * (a / q) = 1 := by rw [← mul_div_assoc, hab, div_self hqr.ne']
    calc
      _ ≤ ((K₂ M : ℝ) * b ^ m) * (a / q) ^ (m + 1) :=
        mul_le_mul_of_nonneg_right hcard (pow_nonneg (div_nonneg ha hqr.le) _)
      _ = a / q * K₂ M := by
        rw [pow_succ, ← mul_assoc, mul_assoc (K₂ M : ℝ), ← mul_pow, hcancel, one_pow,
          mul_one, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha₂ hqr.le)
        (Nat.cast_nonneg _)
  by_cases he : Even q
  · rw [ite_eq_left he]
    refine haux 2 (↑(q / 2 : ℕ) : ℝ) (by norm_num) le_rfl ?_ ?_
    · obtain ⟨n, hn⟩ := he
      exact_mod_cast (show q / 2 * 2 = q by omega)
    · exact_mod_cast card_candidates_even M he
  · rw [ite_eq_right he]
    refine haux 1 q zero_le_one (by norm_num) (mul_one _) ?_
    have hK : (1 : ℝ) ≤ K₂ M := by exact_mod_cast (show 1 ≤ K₂ M from K₂_pos M)
    refine le_trans ?_ (le_mul_of_one_le_left (pow_nonneg hqr.le m) hK)
    exact_mod_cast card_candidates M q

end Mean

end FiniteMath.Boundary
end
