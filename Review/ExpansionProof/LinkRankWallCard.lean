module

public import Review.ExpansionProof.LinkRankWallDefs

@[expose] public section

/-!
# Four-term walls on five coordinates

There are only 3⁵ ternary codes to test. For each normalized code an
accepted sign word is determined by the two coefficients whose signs it
matches, together with its bit at the zero coefficient.
-/

noncomputable section
namespace FiniteMath.Boundary.Links.Fiber

open Finset
open scoped Classical

theorem codes_card : codes.card = 40 := by
  unfold codes
  decide +kernel

private theorem contribution (a : Fin 3) (x : Bool) (ha : a ≠ 0) :
    wallSign a * Core.sign x = 2 * (if x = decide (a = 1) then 1 else 0) - 1 := by
  fin_cases a <;> cases x <;>
    simp_all [wallSign, Core.sign, FiniteMath.Review.ExpansionGeometry.sign] <;> norm_num

private theorem balanced (z : Code) (x : Fin 5 → Bool) {S : Finset (Fin 5)}
    (hs : ∀ i, i ∈ S ↔ z i ≠ 0) (hc : S.card = 4) :
    x ∈ Core.accepted (wall z) ↔ (S.filter fun i => x i = decide (z i = 1)).card = 2 := by
  rw [Core.mem_accepted, mem_wall, ← sum_subset (subset_univ S) (by
    intro i _ hi
    have hz : z i = 0 := not_ne_iff.mp (mt (hs i).mpr hi)
    simp [hz, wallSign])]
  simp only [Core.signs, Function.comp_apply]
  rw [sum_congr rfl (fun i hi => contribution (z i) (x i) ((hs i).mp hi)),
    sum_sub_distrib, ← mul_sum, sum_boole, sum_const, hc, nsmul_eq_mul]
  norm_num
  constructor
  · intro h
    have he : ((S.filter fun i => x i = decide (z i = 1)).card : ℝ) = 2 := by linarith
    exact_mod_cast he
  · intro h
    rw [h]
    norm_num

private theorem count_balanced (S : Finset (Fin 5)) (hc : S.card = 4) (b : Fin 5 → Bool) :
    ((univ : Finset (Fin 5 → Bool)).filter fun x =>
      (S.filter fun i => x i = b i).card = 2).card = 12 := by
  obtain ⟨j, hj⟩ := card_eq_one.mp (show Sᶜ.card = 1 by rw [card_compl, Fintype.card_fin, hc])
  have hne (i : Fin 5) : i ∈ S ↔ i ≠ j := by
    rw [← not_not (a := i ∈ S), ← mem_compl, hj, mem_singleton]
  have ht : (powersetCard 2 S ×ˢ (univ : Finset Bool)).card = 12 := by
    rw [card_product, card_powersetCard, hc, card_univ, Fintype.card_bool]
    decide
  rw [← ht]
  refine card_bij (fun x _ => (S.filter fun i => x i = b i, x j)) ?_ ?_ ?_
  · intro x hx
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨filter_subset _ _, (mem_filter.mp hx).2⟩,
      mem_univ _⟩
  · intro x _ y _ he
    funext i
    by_cases hi : i = j
    · subst i
      exact congrArg Prod.snd he
    have heq : x i = b i ↔ y i = b i := by
      have h := congrArg (fun T : Finset (Fin 5) => i ∈ T) (congrArg Prod.fst he)
      simpa only [mem_filter, (hne i).mpr hi, true_and, eq_iff_iff] using h
    cases hx : x i <;> cases hy : y i <;> cases hb : b i <;> simp_all
  · rintro ⟨T, u⟩ h
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp (mem_product.mp h).1
    let x := fun i => if i = j then u else if i ∈ T then b i else !(b i)
    have he : S.filter (fun i => x i = b i) = T := by
      ext i
      rw [mem_filter]
      by_cases hi : i ∈ T
      · simp [hi, hsub hi, x, (hne i).mp (hsub hi)]
      · by_cases hij : i = j
        · subst i
          simp [hi, hne]
        · simp [hi, hne, hij, x]
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, he.symm ▸ hcard⟩, Prod.ext he (by simp [x])⟩

theorem wall_size {z : Code} (hz : z ∈ codes) :
    (Core.accepted (wall z)).card = 12 := by
  let S := univ.filter fun i => z i ≠ 0
  have hc : S.card = 4 := (mem_filter.mp hz).2.1
  rw [← count_balanced S hc (fun i => decide (z i = 1))]
  apply congrArg Finset.card
  ext x
  rw [mem_filter, and_iff_right (mem_univ _)]
  exact balanced z x (by simp [S]) hc

end FiniteMath.Boundary.Links.Fiber
end
