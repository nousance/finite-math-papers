module

public import Review.ExpansionSuppProof.PairShape
public import Review.ExpansionSuppProof.Perp

@[expose] public section

/-! # One signed circuit on every label -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp

open Module Finset Function Core Correction
open scoped Classical

variable {m l : ℕ} {b c : Fin m → Bool}

/-- The signed sum of all coordinates is zero. -/
def circuitSpace (b : Fin m → Bool) : Space m := perp (Submodule.span ℝ {signs b})

theorem mem_circuitSpace {x : Fin m → ℝ} :
    x ∈ circuitSpace b ↔ ∑ i, sign (b i) * x i = 0 := by
  rw [circuitSpace, mem_perp]
  constructor
  · intro h
    exact h _ (Submodule.mem_span_singleton_self _)
  · intro h u hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
    rw [show ∑ i, signs b i * x i = ∑ i, sign (b i) * x i from rfl, h, mul_zero]

theorem finrank_circuitSpace (hm : 0 < m) : finrank ℝ (circuitSpace b) + 1 = m := by
  have h := finrank_perp (Submodule.span ℝ {signs b})
  rwa [finrank_span_singleton fun h0 => sign_ne_zero (b ⟨0, hm⟩) (congrFun h0 ⟨0, hm⟩)] at h

theorem sum_sign_card (z : Fin m → Bool) :
    ∑ i, sign (z i) = 2 * ((univ.filter fun i => z i = true).card : ℝ) - m := by
  have h (i : Fin m) : sign (z i) = 2 * (if z i = true then (1:ℝ) else 0) - 1 := by
    cases z i <;> norm_num [sign, FiniteMath.Review.ExpansionGeometry.sign]
  rw [sum_congr rfl fun i _ => h i, sum_sub_distrib, ← mul_sum, sum_boole]
  simp

theorem accepted_circuitSpace (l : ℕ) (b : Fin (2 * l) → Bool) :
    (accepted (circuitSpace b)).card = (2 * l).choose l := by
  have h : ((univ : Finset (Fin (2 * l))).powersetCard l).card = (2 * l).choose l := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [← h]
  have hc : ∀ a c : Bool, (a == (a == c)) = c := by decide
  have hd : ∀ a c : Bool, (a == decide (c = true)) = (a == c) := by decide
  apply card_bij' (fun y _ => univ.filter fun i => (b i == y i) = true)
    (fun A _ => fun i => b i == decide (i ∈ A))
  · intro y hy
    refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
    have h := mem_circuitSpace.mp (mem_accepted.mp hy)
    simp only [signs, comp_apply, sign_match] at h
    rw [sum_sign_card, sub_eq_zero] at h
    norm_cast at h
    omega
  · intro A hA
    rw [mem_accepted, mem_circuitSpace]
    simp only [signs, comp_apply, sign_match, hc]
    rw [sum_sign_card]
    have hf : (univ.filter fun i => decide (i ∈ A) = true) = A := by
      ext i
      simp
    rw [hf, (mem_powersetCard.mp hA).2]
    push_cast
    ring
  · intro y _
    funext i
    simp only [mem_filter, mem_univ, true_and]
    cases b i <;> cases y i <;> decide
  · intro A _
    ext i
    simp only [mem_filter, mem_univ, true_and, hc, decide_eq_true_eq]

theorem reduced_circuitSpace (hm : 3 ≤ m) : Reduced (circuitSpace b) := by
  have hs (q : Fin m) : sign (b q) * sign (b q) = 1 := Core.sign_mul_self (b q)
  constructor
  · intro i
    rw [mem_active, mem_circuitSpace]
    simp [Pi.single_apply, sign_ne_zero]
  · rintro i j ⟨o, ho⟩
    by_contra hij
    obtain ⟨q, hq⟩ : ∃ q, q ∉ ({i, j} : Finset (Fin m)) := by
      by_contra! h'
      have := (card_le_card (fun q _ => h' q : univ ⊆ _)).trans card_le_two
      simp at this
      omega
    simp only [mem_insert, mem_singleton, not_or] at hq
    have hx : (Pi.single i (sign (b i)) - Pi.single q (sign (b q)) : Fin m → ℝ) ∈
        circuitSpace b := by
      rw [mem_circuitSpace]
      simp [Pi.single_apply, mul_sub, hs]
    have := ho _ hx
    simp [Pi.single_apply, hij, Ne.symm hij, hq.1, hq.2, Ne.symm hq.1, Ne.symm hq.2,
      sign_ne_zero] at this

theorem circuit_orientation (h : circuitSpace b = circuitSpace c) (i j : Fin m) :
    sign (b i) * sign (c i) = sign (b j) * sign (c j) := by
  have hs (q : Fin m) : sign (b q) * sign (b q) = 1 := Core.sign_mul_self (b q)
  by_cases hij : i = j
  · rw [hij]
  have hx : (Pi.single i (sign (b i)) - Pi.single j (sign (b j)) : Fin m → ℝ) ∈
      circuitSpace b := by
    rw [mem_circuitSpace]
    simp [Pi.single_apply, mul_sub, hs]
  rw [h, mem_circuitSpace] at hx
  simp [Pi.single_apply, mul_sub] at hx
  linear_combination hx

theorem card_normal (o : Fin m) :
    (univ.filter fun b : Fin m → Bool => b o = true).card = 2 ^ (m - 1) := by
  have h1 : (univ.filter fun b : Fin m → Bool => b o = true) =
      Fintype.piFinset fun i => if i = o then {true} else univ := by
    ext b
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      split
      · rename_i hi
        simp [hi, h]
      · exact mem_univ _
    · intro h
      simpa using h o
  rw [h1, Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ o), ite_eq_left rfl,
    card_singleton, one_mul, prod_congr rfl (g := fun _ => 2), prod_const,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  intro i hi
  rw [ite_eq_right (ne_of_mem_erase hi)]
  rfl

theorem card_circuitSpaces (hm : 0 < m) :
    ((univ : Finset (Fin m → Bool)).image circuitSpace).card = 2 ^ (m - 1) := by
  let o : Fin m := ⟨0, hm⟩
  rw [← card_normal o]
  have himage : (univ : Finset (Fin m → Bool)).image circuitSpace =
      (univ.filter fun b : Fin m → Bool => b o = true).image circuitSpace := by
    apply Subset.antisymm
    · intro V hV
      obtain ⟨b, -, rfl⟩ := mem_image.mp hV
      refine mem_image.mpr ⟨fun i => b o == b i, mem_filter.mpr ⟨mem_univ _, by simp⟩, ?_⟩
      ext x
      simp only [mem_circuitSpace, ← sign_match, mul_assoc, ← mul_sum]
      exact mul_eq_zero_iff_left (sign_ne_zero _)
    · exact image_mono _ (subset_univ _)
  rw [himage, card_image_of_injOn]
  intro b hb c hc h
  funext i
  have h5 := circuit_orientation h i o
  rw [(mem_filter.mp (mem_coe.mp hb)).2, (mem_filter.mp (mem_coe.mp hc)).2, sign_match,
    sign_match] at h5
  have := FiniteMath.Review.ExpansionGeometry.sign_injective h5
  revert this
  cases b i <;> cases c i <;> decide

end FiniteMath.Boundary.Expansion.Supp
end
