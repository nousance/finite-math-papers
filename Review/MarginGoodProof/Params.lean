module

public import Review.MarginGoodProof.Numbers
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! # The number of choices of short relations and coordinates -/

noncomputable section
namespace MarginGood
open Finset
open scoped Classical

/-- Lists of vectors in the span of k₁ vectors of small support. -/
def Short (m k₁ u : ℕ) : Finset (Fin k₁ → Fin m → ZMod 2) :=
  {w | ∃ τ : Fin k₁ → Fin m → ZMod 2, (∀ a, #{i | τ a i ≠ 0} ≤ u) ∧ ∀ a, w a ∈ Submodule.span (ZMod 2) (Set.range τ)}

lemma short_card (m k₁ u : ℕ) :
    #(Short m k₁ u) ≤ 2 ^ (k₁ * k₁) * #{s : Finset (Fin m) | #s ≤ u} ^ k₁ := by
  let Vs : Finset (Fin m → ZMod 2) := {x | #{i | x i ≠ 0} ≤ u}
  have cV : #Vs ≤ #{s : Finset (Fin m) | #s ≤ u} := by
    apply card_le_card_of_injOn (fun x => univ.filter fun i => x i ≠ 0)
    · intro x hx; exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hx)).2⟩)
    · intro x _ y _ e
      funext i
      have h := Finset.ext_iff.1 e i
      simp only [mem_filter, mem_univ, true_and] at h
      generalize x i = a at h ⊢
      generalize y i = b at h ⊢
      revert a b; decide
  have sub : Short m k₁ u ⊆ ((univ : Finset (Fin k₁ → Fin k₁ → ZMod 2)) ×ˢ Fintype.piFinset fun _ : Fin k₁ => Vs).image
      fun At a => ∑ b, At.1 a b • At.2 b := by
    intro w hw
    obtain ⟨-, τ, h1, h2⟩ := mem_filter.1 hw
    choose A hA using fun a => (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 (h2 a)
    refine mem_image.2 ⟨(A, τ), mem_product.2 ⟨mem_univ _, ?_⟩, funext hA⟩
    rw [Fintype.mem_piFinset]; intro a; exact mem_filter.2 ⟨mem_univ _, h1 a⟩
  calc _ ≤ _ := (card_le_card sub).trans card_image_le
    _ = 2 ^ (k₁ * k₁) * #Vs ^ k₁ := by
        rw [card_product, Fintype.card_piFinset, card_univ]; simp [ZMod.card, pow_mul]
    _ ≤ _ := by gcongr

/-- All parameters of a piece. -/
abbrev Param (m k₁ r : ℕ) := Finset (Fin m) × (Fin k₁ ↪ Fin m) × Fin m × (Fin r ↪ Fin m) ×
  (Fin k₁ → Fin m → ZMod 2) × (Fin k₁ → ZMod 2)

/-- The parameters that occur. -/
def params (m k₁ r u : ℕ) : Finset (Param m k₁ r) :=
  ({s : Finset (Fin m) | #s ≤ u} : Finset _) ×ˢ (univ ×ˢ (univ ×ˢ (univ ×ˢ (Short m k₁ u ×ˢ univ))))

theorem params_card {ε : ℝ} (hε : 0 < ε) {m n k k₁ r u : ℕ} (hk : k₁ + r = k) (k1 : 1 ≤ k) (mn : m ≤ n) (m1 : 1 ≤ m)
    (few : (#{s : Finset (Fin m) | #s ≤ u} : ℝ) ≤ Real.exp (ε * m)) (hkn : (k : ℝ) ≤ ε * n)
    (hl : Real.log m ≤ ε * n) :
    (#(params m k₁ r u) : ℝ) ≤ Real.exp (6 * ε * n * k) := by
  have emb : ∀ j : ℕ, Fintype.card (Fin j ↪ Fin m) ≤ m ^ j := by
    intro j
    refine (Fintype.card_le_of_injective (fun f : Fin j ↪ Fin m => (f : Fin j → Fin m)) DFunLike.coe_injective).trans ?_
    simp
  have m0 : (0 : ℝ) < m := by exact_mod_cast m1
  have nr : (m : ℝ) ≤ n := by exact_mod_cast mn
  have kr : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have kk : (k₁ : ℝ) ≤ k := by exact_mod_cast (by omega : k₁ ≤ k)
  have krr : (k₁ : ℝ) + r = k := by exact_mod_cast hk
  set N := #{s : Finset (Fin m) | #s ≤ u} with hN
  have c : #(params m k₁ r u) ≤ N * (m ^ k₁ * (m * (m ^ r * ((2 ^ (k₁ * k₁) * N ^ k₁) * 2 ^ k₁)))) := by
    unfold params
    simp only [card_product, card_univ, Fintype.card_fin]
    have h1 := emb k₁
    have h2 := emb r
    have h3 := short_card m k₁ u
    have h4 : Fintype.card (Fin k₁ → ZMod 2) = 2 ^ k₁ := by simp [ZMod.card]
    rw [h4]
    gcongr
  have en : (m : ℝ) = Real.exp (Real.log m) := (Real.exp_log m0).symm
  have l0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast m1)
  have e1 : (m : ℝ) ^ k₁ * (m * (m ^ r)) = Real.exp ((k + 1 : ℕ) * Real.log m) := by
    rw [Real.exp_natCast_mul, ← en, ← hk]; ring
  calc (#(params m k₁ r u) : ℝ) ≤ ((N * (m ^ k₁ * (m * (m ^ r * ((2 ^ (k₁ * k₁) * N ^ k₁) * 2 ^ k₁)))) : ℕ) : ℝ) := by exact_mod_cast c
    _ = N * (((m : ℝ) ^ k₁ * (m * (m ^ r))) * ((2 ^ (k₁ * k₁) * N ^ k₁) * 2 ^ k₁)) := by push_cast; ring
    _ ≤ Real.exp (ε * m) * (Real.exp ((k + 1 : ℕ) * Real.log m) *
        ((Real.exp ((k₁ * k₁ : ℕ) : ℝ) * Real.exp (ε * m) ^ k₁) * Real.exp (k₁ : ℝ))) := by
        rw [e1]; gcongr <;> exact pow_two_exp _
    _ = Real.exp (ε * m + (((k + 1 : ℕ) * Real.log m) + ((((k₁ * k₁ : ℕ) : ℝ) + k₁ * (ε * m)) + k₁))) := by
        have : Real.exp (ε * m) ^ k₁ = Real.exp (k₁ * (ε * m)) := (Real.exp_natCast_mul _ _).symm
        rw [this]; simp only [← Real.exp_add]
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        push_cast
        have en0 : 0 ≤ ε * n := by positivity
        have z1 : ε * m ≤ ε * n := by gcongr
        have z2 : ε * n * 1 ≤ ε * n * k := by gcongr
        have z3 : ((k : ℝ) + 1) * Real.log m ≤ (k + 1) * (ε * n) := by gcongr
        have z4 : (k₁ : ℝ) * k₁ ≤ k * (ε * n) := by gcongr; exact kk.trans hkn
        have z5 : (k₁ : ℝ) * (ε * m) ≤ k * (ε * n) := by gcongr
        have z6 : (k₁ : ℝ) ≤ ε * n := kk.trans hkn
        have z7 : (k₁ : ℝ) * 1 ≤ k * (ε * n) := by nlinarith
        nlinarith

end MarginGood
