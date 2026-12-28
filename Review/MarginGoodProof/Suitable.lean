module

public import Review.MarginGoodProof.Layout
public import Review.MarginGoodProof.OneSystem

@[expose] public section

/-! # Existence and number of the layouts -/

noncomputable section
namespace MarginGood
open Finset MarginCost
open scoped Classical

/-- Few sets are small. -/
lemma few_sets (m W : ℕ) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1) :
    (#{s : Finset (Fin m) | #s ≤ W} : ℝ) ≤ Real.exp (x * m + W * Real.log (1 / x)) := by
  have tot : ∑ s : Finset (Fin m), x ^ #s = (x + 1) ^ m := by
    have := sum_pow_mul_eq_add_pow x 1 (univ : Finset (Fin m))
    simpa using this
  have h : (#{s : Finset (Fin m) | #s ≤ W} : ℝ) * x ^ W ≤ Real.exp (x * m) := by
    calc _ = ∑ s ∈ ({s : Finset (Fin m) | #s ≤ W} : Finset _), x ^ W := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ ({s : Finset (Fin m) | #s ≤ W} : Finset _), x ^ #s :=
          sum_le_sum fun s hs => pow_le_pow_of_le_one x0.le x1 (mem_filter.1 hs).2
      _ ≤ ∑ s : Finset (Fin m), x ^ #s := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
      _ = (x + 1) ^ m := tot
      _ ≤ Real.exp x ^ m := by gcongr; exact Real.add_one_le_exp x
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have e : Real.exp (W * Real.log (1 / x)) = (x ^ W)⁻¹ := by
    rw [one_div, Real.log_inv]
    rw [mul_neg, ← Real.log_pow, Real.exp_neg, Real.exp_log (by positivity)]
  rw [Real.exp_add, e, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact h

/-- A block of size h outside R that meets every set of a small family often. -/
theorem exists_block {M h f w : ℕ} {ι : Type*} [Fintype ι] (R : Finset (Fin M)) (hR : #R < M)
    (hh : h ≤ M - #R) (F : ι → Finset (Fin M)) (hF : ∀ z, f ≤ #(F z \ R))
    (hw : 4 * w * M ≤ h * f) (few : (Fintype.card ι : ℝ) * Real.exp (-((h * f / M : ℝ) / 4)) < 1) :
    ∃ I : Finset (Fin M), Disjoint R I ∧ #I = h ∧ ∀ z, w ≤ #(I ∩ F z) := by
  obtain ⟨N, hN⟩ : ∃ N, N = M - #R := ⟨_, rfl⟩
  have M0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have N0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have NM : (N : ℝ) ≤ M := by exact_mod_cast (by omega : N ≤ M)
  have cc : Fintype.card {i : Fin M // i ∉ R} = N := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hN]
  let e : Fin N ≃ {i : Fin M // i ∉ R} := (Fintype.equivFinOfCardEq cc).symm
  let G : ι → Finset (Fin N) := fun z => {i | (e i : Fin M) ∈ F z}
  have cG : ∀ z, #(G z) = #(F z \ R) := by
    intro z
    apply card_bij (fun i _ => (e i : Fin M))
    · intro i hi; exact mem_sdiff.2 ⟨(mem_filter.1 hi).2, (e i).2⟩
    · intro i _ j _ h; exact e.injective (Subtype.ext h)
    · intro b hb
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hb
      exact ⟨e.symm ⟨b, h2⟩, mem_filter.2 ⟨mem_univ _, by simpa using h1⟩, by simp⟩
  let bad : ι → Finset (Fin N → Bool) := fun z => {x | ∑ i, (x i).toNat = h ∧
        (#{i ∈ G z | x i = true} : ℝ) ≤ (h * #(G z) / N : ℝ) / 4}
  let all : Finset (Fin N → Bool) := {x | ∑ i, (x i).toNat = h}
  have call : #all = N.choose h := card_row N h
  have ch : (0 : ℝ) < N.choose h := by exact_mod_cast Nat.choose_pos (hN ▸ hh)
  have low : ∀ z, (h * f / M : ℝ) ≤ h * #(G z) / N := by
    intro z
    have : (f : ℝ) ≤ #(G z) := by rw [cG]; exact_mod_cast hF z
    gcongr
  have lt : (#(univ.biUnion bad) : ℝ) < #all := by
    rw [call]
    calc _ ≤ ∑ z, (#(bad z) : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _z : ι, N.choose h * Real.exp (-((h * f / M : ℝ) / 4)) := by
          apply sum_le_sum; intro z _
          refine (layout_tail (by omega) (hN ▸ hh) (G z)).trans ?_
          have := low z
          gcongr
      _ = N.choose h * (Fintype.card ι * Real.exp (-((h * f / M : ℝ) / 4))) := by
          rw [sum_const, nsmul_eq_mul, card_univ]; ring
      _ < N.choose h * 1 := by gcongr
      _ = _ := mul_one _
  obtain ⟨x, hx, hb⟩ := exists_mem_notMem_of_card_lt_card (by exact_mod_cast lt : #(univ.biUnion bad) < #all)
  have hx := (mem_filter.1 hx).2
  let I : Finset (Fin M) := (univ.filter fun i => x i = true).image fun i => (e i : Fin M)
  have inj : Function.Injective fun i => (e i : Fin M) := fun i j h => e.injective (Subtype.ext h)
  refine ⟨I, ?_, ?_, ?_⟩
  · rw [disjoint_right]; intro i hi
    obtain ⟨j, -, rfl⟩ := mem_image.1 hi
    exact (e j).2
  · rw [card_image_of_injective _ inj, ← hx, card_filter]
    apply sum_congr rfl; intro i _; cases x i <;> simp
  · intro z
    have nb : ¬ (#{i ∈ G z | x i = true} : ℝ) ≤ (h * #(G z) / N : ℝ) / 4 := by
      intro h'
      exact hb (mem_biUnion.2 ⟨z, mem_univ _, mem_filter.2 ⟨mem_univ _, hx, h'⟩⟩)
    push Not at nb
    have c : #{i ∈ G z | x i = true} ≤ #(I ∩ F z) := by
      rw [← card_image_of_injective _ inj]
      apply card_le_card
      intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
      obtain ⟨h1, h2⟩ := mem_filter.1 hj
      exact mem_inter.2 ⟨mem_image.2 ⟨j, mem_filter.2 ⟨mem_univ _, h2⟩, rfl⟩, (mem_filter.1 h1).2⟩
    have w1 : (w : ℝ) ≤ (h * f / M : ℝ) / 4 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      have : ((4 * w * M : ℕ) : ℝ) ≤ ((h * f : ℕ) : ℝ) := Nat.cast_le.2 hw
      push_cast at this; linarith
    have := low z
    have w2 : (w : ℝ) < #{i ∈ G z | x i = true} := by linarith
    have : w < #{i ∈ G z | x i = true} := by exact_mod_cast w2
    omega

end MarginGood
