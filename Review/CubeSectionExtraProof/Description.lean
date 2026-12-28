module

public import Review.CubeSectionExtraProof.ValueCount
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section
/-!
# Sizes described by controls, passing assignments and types

A type tells, for each assignment of the `h` controls, how many of the two values of a bit
are allowed. The value zero is one of the possibilities.
-/
noncomputable section
namespace CubeSections.Quasi
open Finset
open scoped Classical

/-- The number of allowed values of one bit for each assignment of `h` controls. -/
abbrev Kind (h : ℕ) := Finset (Fin h) → Fin 3

/-- The size with passing assignments `Φ` and `μ τ` bits of each type `τ`. -/
def weight {h : ℕ} (Φ : Finset (Finset (Fin h))) (μ : Kind h → ℕ) : ℕ :=
  ∑ x ∈ Φ, ∏ τ, (τ x : ℕ)^μ τ

/-- All sizes with at most `H` controls, passing sets from `𝓕` and types from `𝓖`. -/
def family (H : ℕ) (𝓕 : ∀ h, Set (Finset (Finset (Fin h)))) (𝓖 : ∀ h, Set (Kind h)) (k : ℕ) : Set ℕ :=
  {n | ∃ h ≤ H, ∃ Φ ∈ 𝓕 h, ∃ μ : Kind h → ℕ, (∀ τ, μ τ ≠ 0 → τ ∈ 𝓖 h) ∧
    h + ∑ τ, μ τ = k ∧ n = weight Φ μ}

section Shape
variable {h : ℕ} (Φ : Finset (Finset (Fin h))) (O : Finset (Kind h))

private def full (ν : Vec (Kind h)) (τ : Kind h) : ℕ := if τ ∈ O then ν τ + 1 else 0

private lemma full_weight (ν : Vec (Kind h)) : weight Φ (full O ν) =
    ∑ x ∈ Φ.filter fun x => ∀ τ ∈ O, τ x ≠ 0, 2^(#(O.filter fun τ => τ x = 2) +
      ∑ τ ∈ O with τ x = 2, ν τ) := by
  unfold weight
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  have e : ∏ τ, (τ x : ℕ)^full O ν τ = ∏ τ ∈ O, (τ x : ℕ)^(ν τ + 1) := by
    rw [← prod_subset (subset_univ O)]
    · exact prod_congr rfl fun τ hτ => by simp [full,hτ]
    · intro τ _ hτ
      simp [full,hτ]
  rw [e]
  split
  next ok =>
    have : ∀ τ ∈ O, (τ x : ℕ)^(ν τ + 1) = 2^(if τ x = 2 then ν τ + 1 else 0) := by
      intro τ hτ
      have h0 := ok τ hτ
      generalize τ x = c at h0 ⊢
      fin_cases c <;> simp at h0 ⊢
    rw [prod_congr rfl this,prod_pow_eq_pow_sum,← sum_filter,sum_add_distrib]
    simp [add_comm]
  next no =>
    push Not at no
    obtain ⟨τ,hτ,h0⟩ := no
    exact prod_eq_zero hτ (by simp [h0])

private def total : Vec (Kind h) →+ ℕ := ∑ τ ∈ O, coord τ

private lemma total_apply (ν : Vec (Kind h)) : total O ν = ∑ τ ∈ O, ν τ := by
  simp [total]

/-- The sizes with one passing set and exactly the types in `O`. -/
private def piece (α : ℝ) (k : ℕ) : Set ℕ := shaped (Φ.filter fun x => ∀ τ ∈ O, τ x ≠ 0)
  (fun x => #(O.filter fun τ => τ x = 2)) (fun x => total (O.filter fun τ => τ x = 2))
  (h + #O) (total O) α k

private lemma piece_named (α : ℝ) : Named (piece Φ O α) := by
  apply shaped_named
  intro x ν
  rw [total_apply,total_apply]
  exact sum_le_sum_of_subset (filter_subset _ _)

private lemma mem_piece {α : ℝ} {k n : ℕ} : n ∈ piece Φ O α k ↔
    α*2^k ≤ (n:ℝ) ∧ ∃ μ : Kind h → ℕ, (∀ τ, μ τ ≠ 0 ↔ τ ∈ O) ∧
      h + ∑ τ, μ τ = k ∧ n = weight Φ μ := by
  have sum (ν : Vec (Kind h)) : h + #O + total O ν = h + ∑ τ, full O ν τ := by
    unfold full
    rw [total_apply,sum_ite_mem,univ_inter,sum_add_distrib]
    simp
    ring
  constructor
  · rintro ⟨ν,hk,hn,hα⟩
    refine ⟨hα,full O ν,fun τ => ?_,(sum ν).symm.trans hk,?_⟩
    · unfold full; split <;> simp [*]
    · rw [full_weight,hn]
      exact sum_congr rfl fun x _ => by rw [total_apply]
  · rintro ⟨hα,μ,hμ,hk,hn⟩
    let ν : Vec (Kind h) := fun τ => μ τ - 1
    have e : full O ν = μ := by
      ext τ
      have := hμ τ
      unfold full ν
      split
      next h => have := this.mpr h; omega
      next h => by_contra hne; exact h (this.mp (Ne.symm hne))
    refine ⟨ν,(sum ν).trans (by rw [e]; exact hk),?_,hα⟩
    rw [hn,← e,full_weight]
    exact sum_congr rfl fun x _ => by rw [total_apply]

end Shape

/-- The dense part of a described family has a quasi-polynomial count. -/
theorem family_quasi {S : ℕ → Set ℕ} {α : ℝ} {H : ℕ} {𝓕 : ∀ h, Set (Finset (Finset (Fin h)))}
    {𝓖 : ∀ h, Set (Kind h)} (fin : ∀ k, (S k).Finite)
    (e : ∀ k n, n ∈ S k ↔ n ∈ family H 𝓕 𝓖 k ∧ α*2^k ≤ (n:ℝ)) :
    IsQuasi fun k => ((S k).ncard : ℚ) := by
  let D := Σ h : Fin (H+1), {d : Finset (Finset (Fin h)) × Finset (Kind h) //
    d.1 ∈ 𝓕 h ∧ ∀ τ ∈ d.2, τ ∈ 𝓖 h}
  have eq : S = fun k => ⋃ d : D, piece d.2.1.1 d.2.1.2 α k := by
    ext k n
    rw [e,Set.mem_iUnion]
    constructor
    · rintro ⟨⟨h,hh,Φ,hΦ,μ,hμ,hk,hn⟩,hα⟩
      refine ⟨⟨⟨h,by omega⟩,⟨(Φ,univ.filter fun τ => μ τ ≠ 0),hΦ,?_⟩⟩,?_⟩
      · intro τ hτ
        exact hμ τ (mem_filter.mp hτ).2
      · exact (mem_piece _ _).mpr ⟨hα,μ,fun τ => by simp,hk,hn⟩
    · rintro ⟨⟨h,⟨Φ,O⟩,hΦ,hO⟩,hn⟩
      obtain ⟨hα,μ,hμ,hk,hn⟩ := (mem_piece _ _).mp hn
      exact ⟨⟨h,by omega,Φ,hΦ,μ,fun τ hτ => hO τ ((hμ τ).mp hτ),hk,hn⟩,hα⟩
  have := Named.union fun d : D => piece_named d.2.1.1 d.2.1.2 α
  rw [← eq] at this
  exact this.quasi fin

/-- Independent choices for the members of `I`. -/
lemma free_product {I : Type} [Fintype I] (A B : I → Prop) :
    #(univ.filter fun y : Finset I => (∀ i ∈ y, B i) ∧ ∀ i ∉ y, A i) =
      ∏ i, ((if B i then 1 else 0) + if A i then 1 else 0) := by
  rw [prod_add,card_filter,powerset_univ]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_ite_zero,prod_ite_zero]
  simp only [prod_const_one,mem_sdiff,mem_univ,true_and]
  by_cases h1 : ∀ i ∈ y, B i
  · by_cases h2 : ∀ i ∉ y, A i
    · rw [ite_eq_left ⟨h1,h2⟩,ite_eq_left h1,ite_eq_left h2,mul_one]
    · rw [ite_eq_right fun h => h2 h.2,ite_eq_right h2,mul_zero]
  · rw [ite_eq_right fun h => h1 h.1,ite_eq_right h1,zero_mul]

/-- Grouping equal factors. -/
lemma group {h : ℕ} {I : Type} [Fintype I] (t : I → Kind h) (Φ : Finset (Finset (Fin h))) :
    ∑ x ∈ Φ, ∏ i, (t i x : ℕ) = weight Φ (fun τ => #(univ.filter fun i => t i = τ)) := by
  unfold weight
  refine sum_congr rfl fun x _ => ?_
  rw [← prod_fiberwise_of_maps_to (t := univ) (g := t) fun _ _ => mem_univ _]
  refine prod_congr rfl fun τ _ => ?_
  rw [prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2],prod_const]

/-- The type of a bit whose two values are allowed under `A` and `B`. -/
def kind {h : ℕ} (A B : Finset (Fin h) → Prop) : Kind h := fun x =>
  ⟨(if B x then 1 else 0) + (if A x then 1 else 0),by split <;> split <;> decide⟩

end CubeSections.Quasi
