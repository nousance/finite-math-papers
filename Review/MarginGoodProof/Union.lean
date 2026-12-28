module

public import Review.MarginGoodProof.Ranges

@[expose] public section

/-! # The union bound over a class of arrays

The bound for one system is a hypothesis here, so the ranges of k do not matter. -/

noncomputable section
namespace MarginGood
open Finset MarginCost MarginLowRank
open scoped Classical

variable {m n k₁ r M : ℕ} {t : Fin r → ℕ} {a c : ℕ}

/-- The free rows of U cost their number of values. -/
lemma few_arrays (U : Finset (Fin m)) (P : Fin k₁ ↪ Fin m) (hP : ∀ b, P b ∈ U) (σ : Fin M ≃ {i // i ∉ U})
    (A : (Fin M → Grp t) → Prop) :
    (#{v : Fin m → Grp t | (∀ b, v (P b) = 0) ∧ A fun i => v (σ i)} : ℝ) ≤
      #{u : Fin M → Grp t | A u} * gr t ^ (#U - k₁) := by
  have cE : Fintype.card (Exposed U P) = #U - k₁ := by
    rw [Fintype.card_subtype]
    have : univ.filter (fun i => i ∈ U ∧ ∀ b, i ≠ P b) = U \ univ.map P := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_map, not_exists, ne_eq, eq_comm]
    rw [this, card_sdiff_of_subset, card_map, card_univ, Fintype.card_fin]
    intro i hi
    obtain ⟨b, -, rfl⟩ := mem_map.1 hi
    exact hP b
  have h : #{v : Fin m → Grp t | (∀ b, v (P b) = 0) ∧ A fun i => v (σ i)} ≤
      #(({u : Fin M → Grp t | A u} : Finset (Fin M → Grp t)) ×ˢ (univ : Finset (Exposed U P → Grp t))) := by
    apply card_le_card_of_injOn (fun v => (fun i => v (σ i), fun i => v i))
    · intro v hv
      have := (mem_filter.1 (mem_coe.1 hv)).2.2
      exact mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, this⟩, mem_univ _⟩)
    · intro v hv v' hv' e
      have h1 := (mem_filter.1 (mem_coe.1 hv)).2.1
      have h2 := (mem_filter.1 (mem_coe.1 hv')).2.1
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      funext i
      by_cases hU : i ∈ U
      · by_cases hp : ∀ b, i ≠ P b
        · exact congrFun e2 ⟨i, hU, hp⟩
        · push Not at hp
          obtain ⟨b, rfl⟩ := hp
          rw [h1, h2]
      · have := congrFun e1 (σ.symm ⟨i, hU⟩)
        simpa using this
  rw [card_product, card_univ, Fintype.card_fun, cE] at h
  unfold gr
  exact_mod_cast h

/-- Regular tables with given short relations that satisfy the equations of some array whose
rows outside U belong to the class A. -/
def inClass (a c : ℕ) {U : Finset (Fin m)} (P : Fin k₁ ↪ Fin m) (σ : Fin M ≃ {i // i ∉ U})
    (w : Fin k₁ → Fin m → ZMod 2) (q : Fin k₁ → ZMod 2) (A : (Fin M → Grp t) → Prop) :
    Finset (Fin m → Fin n → Bool) :=
  {X | Reg a c X ∧ (∀ b j, ∑ i, (if X i j then w b i else 0) = q b) ∧
    ∃ v : Fin m → Grp t, (∀ b, v (P b) = 0) ∧ (A fun i => v (σ i)) ∧
      ∃ d, ∀ j, ∑ i, (if X i j then v i else 0) = d}

/-- The union bound for a class of separated good arrays. -/
theorem class_bound (hn : 0 < n) (U : Finset (Fin m)) (P : Fin k₁ ↪ Fin m) (hP : ∀ b, P b ∈ U)
    (σ : Fin M ≃ {i // i ∉ U}) (w : Fin k₁ → Fin m → ZMod 2) (q : Fin k₁ → ZMod 2)
    {Z : ℝ} (Z0 : 0 ≤ Z) (A : (Fin M → Grp t) → Prop)
    (one : ∀ (v : Fin m → Grp t) d, (∀ b, v (P b) = 0) → (A fun i => v (σ i)) →
      gr t ^ n * (#(oneSystem (n := n) a c w q v d) : ℝ) ≤ Z * gr t) :
    gr t ^ n * (#(inClass (n := n) a c P σ w q A) : ℝ) ≤
      Z * gr t * n ^ r * (#{u : Fin M → Grp t | A u} * gr t ^ (#U - k₁)) := by
  have g0 := gr_pos (t := t)
  set V : Finset (Fin m → Grp t) := {v | (∀ b, v (P b) = 0) ∧ A fun i => v (σ i)} with hV
  have sub : inClass (n := n) a c P σ w q A ⊆ V.biUnion fun v => univ.biUnion fun d => oneSystem (n := n) a c w q v d := by
    intro X hX
    obtain ⟨-, h1, h2, v, h3, h4, d, h5⟩ := mem_filter.1 hX
    exact mem_biUnion.2 ⟨v, mem_filter.2 ⟨mem_univ _, h3, h4⟩, mem_biUnion.2 ⟨d, mem_univ _, mem_filter.2 ⟨mem_univ _, h1, h2, h5⟩⟩⟩
  have each : ∀ v ∈ V, (#(univ.biUnion fun d => oneSystem (n := n) a c w q v d) : ℝ) ≤ (n : ℝ) ^ r * (Z * gr t / gr t ^ n) := by
    intro v hv
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hv
    apply all_constants hn w q v (by positivity)
    intro d
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact one v d h1 h2
  have tot : (#(inClass (n := n) a c P σ w q A) : ℝ) ≤ #V * ((n : ℝ) ^ r * (Z * gr t / gr t ^ n)) := by
    calc _ ≤ ∑ v ∈ V, (#(univ.biUnion fun d => oneSystem (n := n) a c w q v d) : ℝ) := by
          exact_mod_cast (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _v ∈ V, (n : ℝ) ^ r * (Z * gr t / gr t ^ n) := sum_le_sum each
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have fa := few_arrays U P hP σ A
  calc _ ≤ gr t ^ n * (#V * ((n : ℝ) ^ r * (Z * gr t / gr t ^ n))) := by gcongr
    _ = Z * gr t * n ^ r * #V := by field_simp
    _ ≤ _ := by gcongr

/-- Arrays with prescribed values on some rows. -/
lemma fixed_count (R : Finset (Fin M)) (u₀ : Fin M → Grp t) :
    (#{u : Fin M → Grp t | ∀ i ∈ R, u i = u₀ i} : ℝ) ≤ gr t ^ (M - #R) := by
  have h : #{u : Fin M → Grp t | ∀ i ∈ R, u i = u₀ i} ≤ #(univ : Finset ({i // i ∉ R} → Grp t)) := by
    apply card_le_card_of_injOn (fun u (i : {i // i ∉ R}) => u i)
    · intro u _; exact mem_coe.2 (mem_univ _)
    · intro u hu u' hu' e
      have h1 := (mem_filter.1 (mem_coe.1 hu)).2
      have h2 := (mem_filter.1 (mem_coe.1 hu')).2
      funext i
      by_cases hi : i ∈ R
      · rw [h1 i hi, h2 i hi]
      · exact congrFun e ⟨i, hi⟩
  rw [card_univ, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe] at h
  unfold gr
  exact_mod_cast h

end MarginGood
