module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

/-! # Fewest free coordinates

A point `∑ λ_i v_i` with `λ ∈ [0,c]^ι` has a representation with coefficients in `[0,c]` whose
free coordinates (those strictly inside) carry linearly independent vectors. This is the
vertex step of the restriction count used for Lemma 7.4 inside the proof of Theorem 10.1. -/

noncomputable section
namespace FiniteMath.SymmNaming
open Finset
open scoped Classical

variable {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℚ V]

/-- The free coordinates of `l`. -/
def free (c : ℚ) (l : ι → ℚ) : Finset ι := univ.filter fun i => 0 < l i ∧ l i < c

theorem vertex_step (v : ι → V) (c : ℚ) (l : ι → ℚ) (hl : ∀ i, 0 ≤ l i ∧ l i ≤ c)
    (hdep : ¬ LinearIndependent ℚ (fun i : free c l => v i)) :
    ∃ l' : ι → ℚ, (∀ i, 0 ≤ l' i ∧ l' i ≤ c) ∧ ∑ i, l' i • v i = ∑ i, l i • v i ∧
      (free c l').card < (free c l).card := by
  set F := free c l with hF
  obtain ⟨g, hg, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let G : ι → ℚ := fun i => if h : i ∈ F then g ⟨i, h⟩ else 0
  have hGout : ∀ i, i ∉ F → G i = 0 := fun i h => by simp [G, h]
  have hGsum : ∑ i, G i • v i = 0 := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ F)]
    have h1 : ∑ i : {i // i ∈ F}, G i • v i = 0 := by
      rw [← hg]
      refine Fintype.sum_congr _ _ fun i => ?_
      simp [G, i.2]
    have h2 : ∑ i : {i // ¬ i ∈ F}, G i • v i = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [hGout i i.2]
    rw [h2, add_zero]; convert h1
  have hfree : ∀ i ∈ F, 0 < l i ∧ l i < c := fun i hi => (Finset.mem_filter.mp hi).2
  set S := F.filter fun i => G i ≠ 0
  have hjS : (j : ι) ∈ S := by
    refine Finset.mem_filter.mpr ⟨j.2, ?_⟩
    simp [G, j.2, hj]
  let b : ι → ℚ := fun i => if 0 < G i then (c - l i) / G i else -l i / G i
  have hbpos : ∀ i ∈ S, 0 < b i := by
    intro i hi
    obtain ⟨hiF, hG⟩ := Finset.mem_filter.mp hi
    obtain ⟨h0, h1⟩ := hfree i hiF
    by_cases hp : 0 < G i
    · simp only [b, hp, ite_true]; exact div_pos (by linarith) hp
    · have hn : G i < 0 := lt_of_le_of_ne (not_lt.mp hp) hG
      simp only [b, hp, ite_false]; rw [neg_div, ← div_neg]; exact div_pos h0 (by linarith)
  have hSne : S.Nonempty := ⟨j, hjS⟩
  obtain ⟨k, hkS, hkt⟩ := Finset.exists_mem_eq_inf' hSne b
  set t := S.inf' hSne b with ht_def
  have htle : ∀ i ∈ S, t ≤ b i := fun i hi => Finset.inf'_le _ hi
  have htpos : 0 < t := by rw [hkt]; exact hbpos k hkS
  let l' : ι → ℚ := fun i => l i + t * G i
  have hfeas : ∀ i, 0 ≤ l' i ∧ l' i ≤ c := by
    intro i
    by_cases hiF : i ∈ F
    · by_cases hG : G i = 0
      · simp only [l', hG, mul_zero, add_zero]; exact hl i
      · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨hiF, hG⟩
        have ht := htle i hiS
        obtain ⟨h0, h1⟩ := hfree i hiF
        by_cases hp : 0 < G i
        · simp only [b, hp, ite_true] at ht
          have : t * G i ≤ c - l i := by rwa [le_div_iff₀ hp] at ht
          constructor <;> simp only [l'] <;> nlinarith
        · have hn : G i < 0 := lt_of_le_of_ne (not_lt.mp hp) hG
          simp only [b, hp, ite_false] at ht
          have : -l i ≤ t * G i := by rwa [le_div_iff_of_neg hn] at ht
          constructor <;> simp only [l'] <;> nlinarith
    · simp only [l', hGout i hiF, mul_zero, add_zero]; exact hl i
  refine ⟨l', hfeas, ?_, ?_⟩
  · simp only [l', add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hGsum,
      smul_zero, add_zero]
  · apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro i hi
      by_contra hiF
      have := (Finset.mem_filter.mp hi).2
      simp only [l', hGout i hiF, mul_zero, add_zero] at this
      exact hiF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩)
    · intro e
      have hkF : k ∈ F := (Finset.mem_filter.mp hkS).1
      rw [← e] at hkF
      have hk' := (Finset.mem_filter.mp hkF).2
      have hG : G k ≠ 0 := (Finset.mem_filter.mp hkS).2
      simp only [l', hkt] at hk'
      by_cases hp : 0 < G k
      · simp only [b, hp, ite_true] at hk'
        rw [div_mul_cancel₀ _ hG] at hk'
        linarith [hk'.2]
      · simp only [b, hp, ite_false] at hk'
        rw [div_mul_cancel₀ _ hG] at hk'
        linarith [hk'.1]

/-- Fewest free coordinates: some representation has independent free vectors. -/
theorem vertex (v : ι → V) (c : ℚ) (l₀ : ι → ℚ) (h₀ : ∀ i, 0 ≤ l₀ i ∧ l₀ i ≤ c) :
    ∃ l : ι → ℚ, (∀ i, 0 ≤ l i ∧ l i ≤ c) ∧ ∑ i, l i • v i = ∑ i, l₀ i • v i ∧
      LinearIndependent ℚ (fun i : free c l => v i) := by
  suffices H : ∀ n, ∀ l : ι → ℚ, (free c l).card = n → (∀ i, 0 ≤ l i ∧ l i ≤ c) →
      ∑ i, l i • v i = ∑ i, l₀ i • v i →
      ∃ l' : ι → ℚ, (∀ i, 0 ≤ l' i ∧ l' i ≤ c) ∧ ∑ i, l' i • v i = ∑ i, l₀ i • v i ∧
        LinearIndependent ℚ (fun i : free c l' => v i) from H _ l₀ rfl h₀ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn hl hs
    by_cases hind : LinearIndependent ℚ (fun i : free c l => v i)
    · exact ⟨l, hl, hs, hind⟩
    · obtain ⟨l', hl', hs', hlt⟩ := vertex_step v c l hl hind
      exact ih _ (hn ▸ hlt) l' rfl hl' (hs'.trans hs)

end FiniteMath.SymmNaming
