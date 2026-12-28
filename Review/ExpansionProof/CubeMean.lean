module

public import Review.ExpansionProof.CubeAppend
public import Review.ExpansionProof.CubeLimitBinomial

@[expose] public section

/-! # Product-law identities for the zero-free rows and the appended row -/

noncomputable section
namespace FiniteMath.Boundary.Cube

open Finset
open scoped Classical

variable {m l : ℕ} {ρ δ a : ℝ}

theorem clean_row (ρ δ : ℝ) (i : Fin m) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m l => ∀ j, x j i ≠ 0) = (1-ρ)^l := by
  let s : Fin l → Entry m l := fun j => (j, i)
  have hs : Function.Injective s := fun j k h => congrArg Prod.fst h
  rw [prob_eq_sum]
  exact (expect_entries (pos_neg_sum ρ δ) hs
    (fun y => Tikhomirov.ind (∀ j, y j ≠ 0))).trans (cube_clean_mass ρ δ l)

theorem expected_X (ρ δ : ℝ) (m l : ℕ) :
    ∑ x : Sample m l, weight ρ (pos ρ δ) (neg ρ δ) x * (cubeX x : ℝ) =
      2 * (m : ℝ) * (1-ρ)^l := by
  calc
    _ = ∑ i : Fin m, 2 * prob ρ (pos ρ δ) (neg ρ δ)
        (fun x : Sample m l => ∀ j, x j i ≠ 0) := by
      simp only [prob, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      simp only [cubeX, zeroFreeRows, Nat.cast_mul, Nat.cast_ofNat, ← sum_boole, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : ∀ j, x j i ≠ 0 <;> simp [h, mul_comm]
    _ = _ := by
      simp only [clean_row, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
      ring

theorem vertex_mass (ha : 0 ≤ a) (hp : a ≤ pos ρ δ) (hn : a ≤ neg ρ δ)
    (b : Fin l → Bool) : a^l ≤ colMass ρ (pos ρ δ) (neg ρ δ) (cubeWord b) := by
  calc
    _ = ∏ _i : Fin l, a := by simp
    _ ≤ _ := by
      unfold colMass
      refine prod_le_prod₀ (fun _ _ => ha) fun j _ => ?_
      cases h : b j
      · simpa only [cubeWord, h, Bool.false_eq_true, ite_false] using! hn
      · simpa only [cubeWord, h, ite_true] using! hp

def chargeMean (ρ δ : ℝ) (m : ℕ) : ℝ :=
  ∑ x : Sample m (m+1), weight ρ (pos ρ δ) (neg ρ δ) x * (charged x).card

/-- The same fresh row can test every vertex, since distinct vertices prescribe
disjoint outcomes of that row. -/
theorem charge_bound (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (hp : a ≤ pos ρ δ) (hn : a ≤ neg ρ δ)
    (m : ℕ) :
    chargeMean ρ δ m * a^(m+1) ≤
      prob ρ (pos ρ δ) (neg ρ δ) (badSquare (l := m+1)) := by
  let P (x : Sample m (m+1)) (z : Word (m+1)) := z ∈ (charged x).image cubeWord
  calc
    _ ≤ prob ρ (pos ρ δ) (neg ρ δ)
        (fun y : Sample (m+1) (m+1) => P (dropRow 0 y) (transpose y 0)) := by
      rw [prob_splitRow 0 P, chargeMean, sum_mul]
      refine sum_le_sum fun x _ => ?_
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg hρ (ha.trans hp) (ha.trans hn) x)
      refine le_trans (b := ∑ z ∈ (charged x).image cubeWord,
        colMass ρ (pos ρ δ) (neg ρ δ) z) ?_ ?_
      swap
      · have he : (charged x).image cubeWord = univ.filter (P x) := by ext; simp [P]
        rw [he, sum_filter]
        exact le_of_eq (sum_congr rfl fun z _ => by congr 1)
      rw [← card_image_of_injective (charged x) cubeWord_injective, ← nsmul_eq_mul,
        ← sum_const]
      refine sum_le_sum fun z hz => ?_
      obtain ⟨b, _, rfl⟩ := mem_image.mp hz
      exact vertex_mass ha hp hn b
    _ ≤ _ := by
      refine prob_mono hρ (ha.trans hp) (ha.trans hn) fun y hy => ?_
      obtain ⟨b, hb, he⟩ := mem_image.mp hy
      exact badSquare_of_charged he.symm hb

end FiniteMath.Boundary.Cube
end
