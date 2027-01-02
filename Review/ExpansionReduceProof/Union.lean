module

public import Review.ExpansionReduceProof.Long

@[expose] public section

/-! # Counting the union: witnesses and their intersections -/

noncomputable section
namespace FiniteMath.Verification.ExpansionReduceSquare

open Finset Filter Module Topology Matrix ExpansionTermsReduction ExpansionReduceSteps
open scoped Classical

variable {m n d k : ℕ} {ρ δ : ℕ → ℝ}

theorem mass_nonneg {ρ δ : ℝ} (h : IsLaw ρ δ) (H : Relations m) : 0 ≤ mass ρ δ H := wm_nonneg h _

/-- A witness has probability `h_n(H)^n`. -/
theorem witness_pr (ρ δ : ℝ) (H : Relations m) :
    pr ρ δ {x : Draw m n | Witness H (real x)} = mass ρ δ H ^ n := by
  have h := pr_all_cols ρ δ (univ : Finset (Fin n)) fun _ (y : Fin m → Fin 3) =>
    Satisfies H fun i => letter (y i)
  rw [prod_const, card_univ, Fintype.card_fin] at h
  refine Eq.trans (congrArg (pr ρ δ) ?_) h
  ext x
  exact ⟨fun hx j _ => hx j, fun hx j => hx j (mem_univ j)⟩

theorem witness_pr_transpose (ρ δ : ℝ) (H : Relations n) :
    pr ρ δ {x : Draw m n | Witness H (real x)ᵀ} = mass ρ δ H ^ m := by
  rw [← witness_pr ρ δ H, ← pr_transpose ρ δ {x : Draw n m | Witness H (real x)}]
  rfl

/-- Two witnesses on one side span at least `d + 1` dimensions. -/
theorem same_side_le {ρ δ : ℝ} (h : IsLaw ρ δ) {H H' : Relations m} (hH : finrank ℝ H = d)
    (hH' : finrank ℝ H' = d) (hne : H ≠ H') :
    pr ρ δ {x : Draw m n | Witness H (real x) ∧ Witness H' (real x)} ≤ atom ρ δ ^ ((d + 1) * n) := by
  have h1 : {x : Draw m n | Witness H (real x) ∧ Witness H' (real x)} ⊆
      {x | Witness (H ⊔ H') (real x)} := by
    rintro x ⟨h1, h2⟩
    exact witness_iff.mpr (sup_le (witness_iff.mp h1) (witness_iff.mp h2))
  have h2 : H < H ⊔ H' := by
    refine lt_of_le_of_ne le_sup_left fun hn => hne ?_
    have h3 : H' ≤ H := hn ▸ le_sup_right
    exact (Submodule.eq_of_le_of_finrank_eq h3 (hH'.trans hH.symm)).symm
  have h3 := Submodule.finrank_lt_finrank_of_lt h2
  refine (pr_mono h h1).trans ?_
  rw [witness_pr, pow_mul]
  refine pow_le_pow_left₀ (mass_nonneg h _) ((mass_le h _ rfl).trans ?_) n
  exact pow_le_pow_of_le_one (atom_nonneg h) (atom_le_one h) (by omega)

/-- The number of listed spaces is polynomial in the number of rows. -/
theorem listed_card {θ : ℝ} (hθ : 1/2 ≤ θ) (d : ℕ) :
    ∃ C : ℕ, ∀ m, (listed_finite hθ m d).toFinset.card ≤ C * (m + 1) ^ (8 * d) := by
  refine ⟨∑ s ∈ range (8 * d + 1), (listed_finite hθ s d).toFinset.card, fun m => ?_⟩
  let F : Finset (Relations m) := (range (8 * d + 1)).biUnion fun s =>
    ((listed_finite hθ s d).toFinset ×ˢ (univ : Finset (Fin s ↪ Fin m))).image
      fun q => q.1.map (Function.ExtendByZero.linearMap ℝ ℝ q.2)
  have h1 : (listed_finite hθ m d).toFinset ⊆ F := by
    intro H hH
    obtain ⟨s, hs, K, hK, e, rfl⟩ := listed_type hθ ((Set.Finite.mem_toFinset _).mp hH)
    exact mem_biUnion.mpr ⟨s, mem_range.mpr (by omega), mem_image.mpr ⟨(K, e),
      mem_product.mpr ⟨(Set.Finite.mem_toFinset _).mpr hK, mem_univ _⟩, rfl⟩⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  rw [sum_mul]
  refine sum_le_sum fun s hs => ?_
  refine card_image_le.trans ?_
  rw [card_product, card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  refine Nat.mul_le_mul_left _ ((Nat.descFactorial_le_pow m s).trans ?_)
  have hs' := mem_range.mp hs
  exact (Nat.pow_le_pow_left (Nat.le_succ m) s).trans
    (Nat.pow_le_pow_right (Nat.succ_pos m) (by omega))

/-- Inclusion and exclusion for two events. -/
theorem pr_union_add_inter (ρ δ : ℝ) (E F : Set (Draw m n)) :
    pr ρ δ (E ∪ F) + pr ρ δ (E ∩ F) = pr ρ δ E + pr ρ δ F := by
  simp only [pr_eq_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h1 : x ∈ E <;> by_cases h2 : x ∈ F <;> simp [h1, h2]

/-- The second Bonferroni bound. Each pair of events occurs twice in the double sum. -/
theorem pr_bonferroni {ρ δ : ℝ} (h : IsLaw ρ δ) {ι : Type*} (S : Finset ι) (E : ι → Set (Draw m n)) :
    ∑ i ∈ S, pr ρ δ (E i) -
        (1/2) * ∑ i ∈ S, ∑ j ∈ S, (if i = j then 0 else pr ρ δ (E i ∩ E j)) ≤
      pr ρ δ {x | ∃ i ∈ S, x ∈ E i} := by
  induction S using Finset.induction_on with
  | empty => simp [pr]
  | insert a S ha ih =>
    have h1 : {x : Draw m n | ∃ i ∈ insert a S, x ∈ E i} = E a ∪ {x | ∃ i ∈ S, x ∈ E i} := by
      ext x
      simp
    have h2 : E a ∩ {x : Draw m n | ∃ i ∈ S, x ∈ E i} = {x | ∃ i ∈ S, x ∈ E a ∩ E i} := by
      ext x
      constructor
      · rintro ⟨hx, i, hi, hxi⟩
        exact ⟨i, hi, hx, hxi⟩
      · rintro ⟨i, hi, hx, hxi⟩
        exact ⟨hx, i, hi, hxi⟩
    have h3 := pr_union_add_inter ρ δ (E a) {x | ∃ i ∈ S, x ∈ E i}
    have h4 : pr ρ δ (E a ∩ {x | ∃ i ∈ S, x ∈ E i}) ≤ ∑ i ∈ S, pr ρ δ (E a ∩ E i) := by
      rw [h2]
      exact pr_exists_sum h S fun i => E a ∩ E i
    have h6 : ∑ j ∈ S, (if a = j then 0 else pr ρ δ (E a ∩ E j)) = ∑ j ∈ S, pr ρ δ (E a ∩ E j) :=
      sum_congr rfl fun j hj => ite_eq_right fun (hn : a = j) => ha (by rw [hn]; exact hj)
    have h7 : ∑ i ∈ S, ∑ j ∈ insert a S, (if i = j then 0 else pr ρ δ (E i ∩ E j)) =
        ∑ i ∈ S, pr ρ δ (E a ∩ E i) +
          ∑ i ∈ S, ∑ j ∈ S, (if i = j then 0 else pr ρ δ (E i ∩ E j)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [sum_insert ha, ite_eq_right fun (hn : i = a) => ha (by rw [← hn]; exact hi), Set.inter_comm]
    have h5 : ∑ i ∈ insert a S, ∑ j ∈ insert a S, (if i = j then 0 else pr ρ δ (E i ∩ E j)) =
        2 * ∑ i ∈ S, pr ρ δ (E a ∩ E i) +
          ∑ i ∈ S, ∑ j ∈ S, (if i = j then 0 else pr ρ δ (E i ∩ E j)) := by
      rw [sum_insert ha, h7, sum_insert ha, ite_eq_left rfl, zero_add, h6]
      ring
    rw [h1, sum_insert ha, h5]
    linarith

/-- The events `E i` lie in `R`, and `R` is covered by them and `Res`. Then the probability of `R` is
the sum of their probabilities, up to `Res` and the pairs. -/
theorem expansion_bound {ρ δ : ℝ} (h : IsLaw ρ δ) {ι : Type*} (S : Finset ι)
    (E : ι → Set (Draw m n)) (R Res : Set (Draw m n)) {β : ℝ} (hβ0 : 0 ≤ β)
    (hsub : ∀ i ∈ S, E i ⊆ R) (hcov : R ⊆ {x | ∃ i ∈ S, x ∈ E i} ∪ Res)
    (hβ : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → pr ρ δ (E i ∩ E j) ≤ β) :
    |pr ρ δ R - ∑ i ∈ S, pr ρ δ (E i)| ≤ pr ρ δ Res + (S.card : ℝ) ^ 2 * β := by
  have h1 := pr_bonferroni h S E
  have h2 : pr ρ δ {x | ∃ i ∈ S, x ∈ E i} ≤ pr ρ δ R :=
    pr_mono h fun x ⟨i, hi, hx⟩ => hsub i hi hx
  have h3 := (pr_mono h hcov).trans (pr_union h _ _)
  have h4 := pr_exists_sum h S E
  have h5 : ∑ i ∈ S, ∑ j ∈ S, (if i = j then 0 else pr ρ δ (E i ∩ E j)) ≤ (S.card : ℝ) ^ 2 * β := by
    calc ∑ i ∈ S, ∑ j ∈ S, (if i = j then 0 else pr ρ δ (E i ∩ E j)) ≤ ∑ i ∈ S, ∑ j ∈ S, β :=
          sum_le_sum fun i hi => sum_le_sum fun j hj => by
            by_cases hij : i = j
            · rw [ite_eq_left hij]
              exact hβ0
            · rw [ite_eq_right hij]
              exact hβ i hi j hj hij
      _ = _ := by
          simp only [sum_const, nsmul_eq_mul]
          ring
  have h6 := pr_nonneg h Res
  have h7 : 0 ≤ (S.card : ℝ) ^ 2 * β := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- Two witnesses on opposite sides. The left one is tested on the columns outside the active set of
the right one, the right one on the rows outside the active set of the left one. These tests use
disjoint strips. -/
theorem opposite_cell {ρ δ : ℝ} (h : IsLaw ρ δ) {H H' : Relations n} (hH : finrank ℝ H = d)
    (hH' : finrank ℝ H' = d) :
    pr ρ δ {x : Draw n n | Witness H (real x) ∧ Witness H' (real x)ᵀ} ≤
      (atom ρ δ ^ d) ^ (n - (active H').card) * (atom ρ δ ^ d) ^ (n - (active H).card) := by
  let B : Fin n → Fin n → Prop := fun i _ => i ∉ active H
  let E : Set (Draw n n) := {x | ∀ j ∈ (active H')ᶜ, Satisfies H fun i => letter (x i j)}
  let F : Set (Draw n n) := {x | ∀ i ∈ (active H)ᶜ, Satisfies H' fun j => letter (x i j)}
  have hsub : {x : Draw n n | Witness H (real x) ∧ Witness H' (real x)ᵀ} ⊆ E ∩ F :=
    fun x hx => ⟨fun j _ => hx.1 j, fun i _ => hx.2 i⟩
  have hE : ∀ x y : Draw n n, (∀ i j, ¬ B i j → x i j = y i j) → (x ∈ E ↔ y ∈ E) := by
    have key (x y : Draw n n) (hxy : ∀ i j, ¬ B i j → x i j = y i j) (hx : x ∈ E) : y ∈ E := by
      intro j hj u hu
      refine Eq.trans (sum_congr rfl fun i _ => ?_) (hx j hj u hu)
      by_cases hi : i ∈ active H
      · exact congrArg (fun a => u i * letter a) (hxy i j (not_not.mpr hi)).symm
      · have h0 : u i = 0 := by
          by_contra hn
          exact hi (mem_filter.mpr ⟨mem_univ _, u, hu, hn⟩)
        change u i * letter (y i j) = u i * letter (x i j)
        rw [h0, zero_mul, zero_mul]
    exact fun x y hxy => ⟨key x y hxy, key y x fun i j hB => (hxy i j hB).symm⟩
  have hF : ∀ x y : Draw n n, (∀ i j, B i j → x i j = y i j) → (x ∈ F ↔ y ∈ F) := by
    have key (x y : Draw n n) (hxy : ∀ i j, B i j → x i j = y i j) (hx : x ∈ F) : y ∈ F := by
      intro i hi
      have h0 : (fun j => letter (y i j)) = fun j => letter (x i j) :=
        funext fun j => congrArg letter (hxy i j (mem_compl.mp hi)).symm
      change Satisfies H' fun j => letter (y i j)
      rw [h0]
      exact hx i hi
    exact fun x y hxy => ⟨key x y hxy, key y x fun i j hB => (hxy i j hB).symm⟩
  refine (pr_mono h hsub).trans ?_
  rw [pr_places ρ δ B E F hE hF]
  have h1 : pr ρ δ E = mass ρ δ H ^ (n - (active H').card) := by
    have h3 := pr_all_cols ρ δ (active H')ᶜ fun _ (y : Fin n → Fin 3) =>
      Satisfies H fun i => letter (y i)
    rw [prod_const, card_compl, Fintype.card_fin] at h3
    exact h3
  have h2 : pr ρ δ F = mass ρ δ H' ^ (n - (active H).card) := by
    have h3 := pr_all_rows ρ δ (active H)ᶜ fun _ (y : Fin n → Fin 3) =>
      Satisfies H' fun j => letter (y j)
    rw [prod_const, card_compl, Fintype.card_fin] at h3
    exact h3
  rw [h1, h2]
  exact mul_le_mul (pow_le_pow_left₀ (mass_nonneg h H) (mass_le h H hH) _)
    (pow_le_pow_left₀ (mass_nonneg h H') (mass_le h H' hH') _)
    (pow_nonneg (mass_nonneg h H') _) (pow_nonneg (pow_nonneg (atom_nonneg h) d) _)

end FiniteMath.Verification.ExpansionReduceSquare
end
