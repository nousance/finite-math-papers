module

public import Review.ExpansionSecondProof.Rect

@[expose] public section

/-! # The rectangular test when all entries may have different laws -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset
open scoped Classical Nat
open FiniteMath.Verification.ExpansionSwitch (mass weight)

variable {m N : ℕ} {a : ℝ} {l : Fin m → Fin N → Fin 5 → ℝ}

theorem mass_ratEvent' (ha : 0 < a) (hl : ∀ i j, Law (l i j)) (hm : ∀ i j, Mild a (l i j)) (D L : ℕ)
    (S : Finset (Fin N)) (I : Finset (Fin m)) :
    mass (weight fun i : Fin m => weight (l i)) (RatEvent L S I) ≤
      rectCost a D L ^ (Iᶜ).card := by
  refine expose_tests _ (fun i => Law.weight (hl i)) I
    (fun B _ y => L < (univ.filter fun j => cof S I B j ≠ 0).card ∧ dot (cof S I B) y = 0)
    ?_ (rectCost_nonneg a D L) ?_
  · intro A B hAB
    simp only [cof_congr S I A B hAB]
  · intro A i _
    by_cases h : L < (univ.filter fun j => cof S I A j ≠ 0).card
    · refine (mass_mono (Law.weight (hl i)).nonneg fun y hy => hy.2).trans
        ((atom_int ha (Nat.succ_pos L) (l i) (hl i) (hm i) (cof S I A) h).trans ?_)
      unfold rectCost
      have : (0 : ℝ) ≤ 1 / D := by positivity
      linarith
    · refine le_trans (le_of_eq ?_) (rectCost_nonneg a D L)
      exact sum_eq_zero fun y _ => ite_eq_right fun hy => h hy.1

theorem mass_modEvent' (ha : 0 < a) (hl : ∀ i j, Law (l i j)) (hm : ∀ i j, Mild a (l i j)) {D L : ℕ}
    (hD : 2 ≤ D) (S : Finset (Fin N)) (I : Finset (Fin m)) (i₀ : Fin m) :
    mass (weight fun i : Fin m => weight (l i)) (ModEvent D L S I i₀) ≤
      (2 * N ^ 2 : ℕ) * rectCost a D L ^ ((insert i₀ I)ᶜ).card := by
  refine expose_exists _ (fun i => Law.weight (hl i)) (insert i₀ I) (primesAt D S I i₀)
    (fun p B _ y => L < (univ.filter fun j => ((cof S I B j : ℤ) : ZMod p) ≠ 0).card ∧
      ((dot (cof S I B) y : ℤ) : ZMod p) = 0) ?_ ?_ ?_ (rectCost_nonneg a D L) ?_
  · intro A B hAB
    unfold primesAt
    rw [cof_congr S I A B fun i hi => hAB i (mem_insert_of_mem hi), hAB i₀ (mem_insert_self _ _)]
  · intro A
    refine (card_filter_le _ _).trans (card_primeFactors_le ?_)
    have h := abs_dot_cof_le S I A (A i₀)
    have h' : (dot (cof S I A) (A i₀)).natAbs ≤ (S.card)! * 2 ^ S.card := by
      zify
      exact h
    exact h'.trans (factorial_mul_le _ _ (by simpa using card_le_univ S))
  · intro p A B hAB
    simp only [cof_congr S I A B fun i hi => hAB i (mem_insert_of_mem hi)]
  · intro A p hp i _
    obtain ⟨hp, hDp⟩ := mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h : L < (univ.filter fun j => ((cof S I A j : ℤ) : ZMod p) ≠ 0).card
    · refine (mass_mono (Law.weight (hl i)).nonneg (F := fun y => test (fun j =>
        ((cof S I A j : ℤ) : ZMod p)) y = 0) fun y hy => ?_).trans
          ((atom_prime hpp (by omega) ha (Nat.succ_pos L) (l i) (hm i) _ h).trans ?_)
      · have := hy.2
        simpa [dot, test] using this
      · unfold rectCost
        have : 1 / (p : ℝ) ≤ 1 / D := by
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast hDp.le
        linarith
    · refine le_trans (le_of_eq ?_) (rectCost_nonneg a D L)
      exact sum_eq_zero fun y _ => ite_eq_right fun hy => h hy.1

/-- The rectangular test: without a short rational relation, a relation modulo a prime
above D on at most K columns is unlikely. -/
theorem rect_test' (ha : 0 < a) (hl : ∀ i j, Law (l i j)) (hm : ∀ i j, Mild a (l i j)) {D L K : ℕ}
    (hD : 2 ≤ D) (hD' : L ! * 2 ^ L ≤ D) (hc : rectCost a D L ≤ 1) :
    mass (weight fun i : Fin m => weight (l i)) (fun B => NoShort L B ∧ Narrow D K B) ≤
      2 ^ N * 2 ^ m * (1 + m * (2 * N ^ 2 : ℕ)) * rectCost a D L ^ (m - K) := by
  have hlaw := Law.weight (ι := Fin m) (fun i : Fin m => Law.weight (hl i))
  set c := rectCost a D L with hcdef
  have hc₀ : 0 ≤ c := rectCost_nonneg a D L
  let T := (univ : Finset (Finset (Fin N) × Finset (Fin m))).filter
    fun z => z.1.card = z.2.card + 1 ∧ z.1.card ≤ K
  refine (mass_mono hlaw.nonneg (F := fun B => ∃ z ∈ T, RatEvent L z.1 z.2 B ∨
    ∃ i₀ ∈ univ.filter (· ∉ z.2), ModEvent D L z.1 z.2 i₀ B) ?_).trans ?_
  · rintro B ⟨h, hn⟩
    obtain ⟨S, I, h₁, h₂, h₃⟩ := narrow_cases hD' B h hn
    refine ⟨(S, I), mem_filter.mpr ⟨mem_univ _, h₁, h₂⟩, h₃.imp id ?_⟩
    rintro ⟨i₀, hi, h⟩
    exact ⟨i₀, mem_filter.mpr ⟨mem_univ _, hi⟩, h⟩
  refine (mass_exists_mem_le_card hlaw.nonneg T _
    (c := (1 + m * (2 * N ^ 2 : ℕ)) * c ^ (m - K)) ?_).trans ?_
  · rintro ⟨S, I⟩ hz
    obtain ⟨-, h₁, h₂⟩ := mem_filter.mp hz
    dsimp only at h₁ h₂ ⊢
    have hI : (Iᶜ).card = m - I.card := by rw [card_compl, Fintype.card_fin]
    refine (mass_or_le hlaw.nonneg _ _).trans ?_
    rw [add_mul, one_mul]
    apply add_le_add
    · refine (mass_ratEvent' ha hl hm D L S I).trans ?_
      exact pow_le_pow_of_le_one hc₀ hc (by omega)
    · refine (mass_exists_mem_le_card hlaw.nonneg _ _
        (c := (2 * N ^ 2 : ℕ) * c ^ (m - K)) ?_).trans ?_
      · intro i₀ hi₀
        have hi₀ := (mem_filter.mp hi₀).2
        refine (mass_modEvent' ha hl hm hD S I i₀).trans ?_
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply pow_le_pow_of_le_one hc₀ hc
        rw [card_compl, Fintype.card_fin, card_insert_of_notMem hi₀]
        omega
      · rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hc₀ _)
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact_mod_cast (card_filter_le _ _).trans (by simp)
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : T.card ≤ 2 ^ N * 2 ^ m := by
      refine (card_filter_le _ _).trans ?_
      simp [card_univ]
    exact_mod_cast this

end FiniteMath.SecondTerm
end
