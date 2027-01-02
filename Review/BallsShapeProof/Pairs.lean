module

public import Review.BallsShapeProof.Count

@[expose] public section

/-! Different fibers have small intersections. -/

noncomputable section
namespace BallsShape
open Finset Module
open scoped Classical
open BallsFill BallsEnt

variable {n r : ℕ}

/-- All zero-sum vectors supported on A. -/
def allOn (A : Finset (Fin n)) : Submodule ℝ (Fin n → ℝ) where
  carrier := {u | (∑ i, u i = 0) ∧ ∀ i, i ∉ A → u i = 0}
  add_mem' := fun {a b} ha hb => ⟨by simp only [Pi.add_apply, Finset.sum_add_distrib, ha.1, hb.1, add_zero], fun i hi => by simp [ha.2 i hi, hb.2 i hi]⟩
  zero_mem' := ⟨by simp, fun _ _ => rfl⟩
  smul_mem' := fun c a ha => ⟨by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ha.1, mul_zero], fun i hi => by simp [ha.2 i hi]⟩

lemma allOn_full (A : Finset (Fin n)) : Full (allOn A) A := fun _ => Iff.rfl

lemma row_pair {k d : ℕ} {γ p : ℝ} (hγ : 0 ≤ γ) {X : Table n} (hXr : Pat k γ p X) (hX : Regular X d) (A : Finset (Fin n)) (hA : #A ≤ k)
    (O : Finset (Table n)) (hO : ∀ Y ∈ O, Regular Y d ∧ ∀ i, i ∉ A → ∀ j, Y i j = X i j) :
    (#O : ℝ) ≤ Real.exp (n * (mean (#A) p + 2 ^ k * γ * (k * Real.log 2))) := by
  have h1 : O ⊆ strip X univ ∅ (allOn A) ⊥ 0 := by
    intro Y hY
    obtain ⟨h2, h3⟩ := hO Y hY
    refine mem_filter.2 ⟨mem_univ _, fun j _ => ⟨diff_colsum hX h2 j, fun i hi => dif_eq_zero.2 (h3 i hi j)⟩, fun i hi => absurd (mem_univ i) hi,
      fun i _ j hj => absurd hj (notMem_empty j)⟩
  have h2 := (Finset.card_le_card h1).trans (strip_card X univ ∅ (allOn A) ⊥ 0)
  simp only [num_bot', prod_const_one, mul_one] at h2
  refine le_trans (by exact_mod_cast h2) ((product_bound (U := allOn A) hγ hXr hA (fun u hu => hu.2)).trans ?_)
  rw [full_mean (allOn_full A)]

lemma col_pair {k d : ℕ} {γ p : ℝ} (hγ : 0 ≤ γ) {X : Table n} (hXc : Pat k γ p (transpose X)) (hX : Regular X d) (A : Finset (Fin n)) (hA : #A ≤ k)
    (O : Finset (Table n)) (hO : ∀ Y ∈ O, Regular Y d ∧ ∀ j, j ∉ A → ∀ i, Y i j = X i j) :
    (#O : ℝ) ≤ Real.exp (n * (mean (#A) p + 2 ^ k * γ * (k * Real.log 2))) := by
  have h := row_pair hγ hXc (regular_transpose hX) A hA (O.image transpose) (by
    intro Y hY
    obtain ⟨Z, hZ, rfl⟩ := mem_image.1 hY
    exact ⟨regular_transpose (hO Z hZ).1, fun i hi j => (hO Z hZ).2 i hi j⟩)
  rwa [card_image_of_injective _ (fun Y Z h => by have := congrArg transpose h; exact this)] at h

lemma cross_pair (X : Table n) (I J : Finset (Fin n)) (O : Finset (Table n))
    (hO : ∀ Y ∈ O, (∀ i, i ∉ I → ∀ j, Y i j = X i j) ∧ ∀ j, j ∉ J → ∀ i, Y i j = X i j) : #O ≤ 2 ^ (#I * #J) := by
  have : 2 ^ (#I * #J) = #(univ : Finset (↥I × ↥J → Bool)) := by simp
  rw [this]
  refine Finset.card_le_card_of_injOn (fun Y q => Y q.1.1 q.2.1) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
  intro Y hY Z hZ h
  have hY := hO Y hY
  have hZ := hO Z hZ
  funext i j
  by_cases hi : i ∈ I
  · by_cases hj : j ∈ J
    · exact congrFun h (⟨i, hi⟩, ⟨j, hj⟩)
    · rw [hY.2 j hj, hZ.2 j hj]
  · rw [hY.1 i hi, hZ.1 i hi]

lemma overcount {α β : Type} [DecidableEq α] [DecidableEq β] (S : Finset α) (F : α → Finset β) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → (#(F s ∩ F t) : ℝ) ≤ c) : ∑ s ∈ S, (#(F s) : ℝ) ≤ #(S.biUnion F) + (#S : ℝ) ^ 2 * c := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have ih := ih fun s hs t ht => h s (mem_insert_of_mem hs) t (mem_insert_of_mem ht)
    rw [Finset.sum_insert ha, biUnion_insert, card_insert_of_notMem ha]
    have h1 := card_union_add_card_inter (F a) (S.biUnion F)
    have h2 : (#(F a ∩ S.biUnion F) : ℝ) ≤ #S * c := by
      rw [Finset.inter_biUnion]
      refine card_biUnion_real _ _ fun t ht => h a (mem_insert_self _ _) t (mem_insert_of_mem ht) fun h => ha (h ▸ ht)
    have h3 : (#(F a ∪ S.biUnion F) : ℝ) + #(F a ∩ S.biUnion F) = #(F a) + #(S.biUnion F) := by exact_mod_cast h1
    push_cast
    have h4 : (0 : ℝ) ≤ #S * c := by positivity
    nlinarith

/-- The row fibers and the column fibers, indexed together. -/
def fib (d : ℕ) (X : Table n) (s : Bool × Finset (Fin n)) : Finset (Table n) := if s.1 then colFiber d s.2 X else rowFiber d s.2 X

def idx (r n : ℕ) : Finset (Bool × Finset (Fin n)) := univ ×ˢ powersetCard (r + 1) univ

lemma mem_fib_col {d : ℕ} {X Y : Table n} {I : Finset (Fin n)} : Y ∈ colFiber d I X ↔ Regular Y d ∧ ∀ j, j ∉ I → ∀ i, Y i j = X i j := by
  simp [colFiber, mem_tables]

lemma idx_card (r n : ℕ) : (#(idx r n) : ℝ) ≤ 2 * (n : ℝ) ^ (r + 1) := by
  unfold idx
  rw [card_product, card_powersetCard, card_univ, card_univ, Fintype.card_fin, Fintype.card_bool]
  push_cast
  have : n.choose (r + 1) ≤ n ^ (r + 1) := by
    refine le_trans ?_ (Nat.descFactorial_le_pow n (r + 1))
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  have : (n.choose (r + 1) : ℝ) ≤ (n : ℝ) ^ (r + 1) := by exact_mod_cast this
  linarith

lemma pair_bound {k d : ℕ} {γ p : ℝ} (p0 : 0 < p) (p1 : p < 1) (hγ : 0 ≤ γ) (hk : r ≤ k) {X : Table n} (hXr : Pat k γ p X)
    (hXc : Pat k γ p (transpose X)) (hX : Regular X d) :
    ∀ s ∈ idx r n, ∀ t ∈ idx r n, s ≠ t → (#(fib d X s ∩ fib d X t) : ℝ) ≤
      2 ^ ((r + 1) * (r + 1)) * Real.exp (n * (mean r p + 2 ^ k * γ * (k * Real.log 2))) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm0 : ∀ j, 0 ≤ mean j p := fun j => by
    have := mean_mono p0 p1 (Nat.zero_le j); rwa [mean_zero] at this
  have hE : 1 ≤ Real.exp (n * (mean r p + 2 ^ k * γ * (k * Real.log 2))) := Real.one_le_exp (by have := hm0 r; positivity)
  have h2 : (1 : ℝ) ≤ 2 ^ ((r + 1) * (r + 1)) := one_le_pow₀ (by norm_num)
  have small : ∀ I I' : Finset (Fin n), #I = r + 1 → #I' = r + 1 → I ≠ I' → #(I ∩ I') ≤ r := by
    intro I I' h h' hne
    by_contra hcon
    have h3 : I ∩ I' = I := Finset.eq_of_subset_of_card_le inter_subset_left (by omega)
    have h4 : I ∩ I' = I' := Finset.eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hne (h3.symm.trans h4)
  have grow : ∀ A : Finset (Fin n), #A ≤ r → Real.exp (n * (mean (#A) p + 2 ^ k * γ * (k * Real.log 2))) ≤
      2 ^ ((r + 1) * (r + 1)) * Real.exp (n * (mean r p + 2 ^ k * γ * (k * Real.log 2))) := by
    intro A hA
    refine le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))) (le_mul_of_one_le_left (Real.exp_pos _).le h2)
    have := mean_mono p0 p1 hA; linarith
  have cross : ∀ I J : Finset (Fin n), #I = r + 1 → #J = r + 1 → (#(rowFiber d I X ∩ colFiber d J X) : ℝ) ≤
      2 ^ ((r + 1) * (r + 1)) * Real.exp (n * (mean r p + 2 ^ k * γ * (k * Real.log 2))) := by
    intro I J hI hJ
    have h3 := cross_pair X I J (rowFiber d I X ∩ colFiber d J X) (fun Y hY => by
      have h := mem_inter.1 hY
      exact ⟨(mem_rowFiber.1 h.1).2, (mem_fib_col.1 h.2).2⟩)
    rw [hI, hJ] at h3
    refine le_trans (b := (2 : ℝ) ^ ((r + 1) * (r + 1))) (by exact_mod_cast h3) (le_mul_of_one_le_right (by positivity) hE)
  rintro ⟨a, I⟩ hs ⟨b, I'⟩ ht hne
  have hI := (mem_powersetCard.1 (mem_product.1 hs).2).2
  have hI' := (mem_powersetCard.1 (mem_product.1 ht).2).2
  simp only at hI hI'
  cases a <;> cases b
  · have hne' : I ≠ I' := fun h => hne (by rw [h])
    have hc := small I I' hI hI' hne'
    refine (row_pair hγ hXr hX (I ∩ I') (hc.trans hk) _ fun Y hY => ?_).trans (grow _ hc)
    have h := mem_inter.1 hY
    have h3 := mem_rowFiber.1 (show Y ∈ rowFiber d I X from h.1)
    have h4 := mem_rowFiber.1 (show Y ∈ rowFiber d I' X from h.2)
    refine ⟨h3.1, fun i hi j => ?_⟩
    by_cases h5 : i ∈ I
    · exact h4.2 i (fun h6 => hi (mem_inter.2 ⟨h5, h6⟩)) j
    · exact h3.2 i h5 j
  · exact cross I I' hI hI'
  · rw [inter_comm]; exact cross I' I hI' hI
  · have hne' : I ≠ I' := fun h => hne (by rw [h])
    have hc := small I I' hI hI' hne'
    refine (col_pair hγ hXc hX (I ∩ I') (hc.trans hk) _ fun Y hY => ?_).trans (grow _ hc)
    have h := mem_inter.1 hY
    have h3 := mem_fib_col.1 (show Y ∈ colFiber d I X from h.1)
    have h4 := mem_fib_col.1 (show Y ∈ colFiber d I' X from h.2)
    refine ⟨h3.1, fun i hi j => ?_⟩
    by_cases h5 : i ∈ I
    · exact h4.2 i (fun h6 => hi (mem_inter.2 ⟨h5, h6⟩)) j
    · exact h3.2 i h5 j

/-- Powers against exponentials. -/
lemma poly_exp (A : ℝ) (B : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → A * (n : ℝ) ^ B ≤ Real.exp (ε * n) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (A * (B + 1).factorial / ε ^ (B + 1))
  refine ⟨N + 1, by omega, fun n hn => ?_⟩
  have h1 : (N : ℝ) ≤ n := by exact_mod_cast (Nat.le_succ N).trans hn
  have h2 := Real.pow_div_factorial_le_exp (x := ε * n) (by positivity) (B + 1)
  refine le_trans ?_ h2
  have hf : (0 : ℝ) < (B + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [le_div_iff₀ hf, mul_pow]
  have h3 := hN.trans h1
  rw [div_le_iff₀ (by positivity)] at h3
  have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ (n : ℝ) ^ B by positivity)
  calc _ = A * (B + 1).factorial * (n : ℝ) ^ B := by ring
    _ ≤ _ := h4
    _ = _ := by ring

end BallsShape
