module

public import Review.MarginEntropyProof.Step
public import Review.MarginEntropyProof.Super

@[expose] public section

/-! # Growing the pivot square along a path of the grid

Paper 8, Section 11.3, "Choosing a path" and "Summing", for one class of ordered tables. -/

noncomputable section
namespace MarginEntropy
open Finset Matrix
open scoped Classical

/-- The first k lines. -/
def pre {m : ℕ} (k : ℕ) : Finset (Fin m) := {i | i.1 < k}

/-- The group with number a of b consecutive lines. -/
def grp {m : ℕ} (b a : ℕ) : Finset (Fin m) := {i | i.1 / b = a}

lemma mem_pre {m k : ℕ} {i : Fin m} : i ∈ pre k ↔ i.1 < k := by simp [pre]

lemma pre_mono {m k l : ℕ} (h : k ≤ l) : (pre k : Finset (Fin m)) ⊆ pre l := fun _ hi =>
  mem_pre.2 ((mem_pre.1 hi).trans_le h)

lemma card_pre {m k : ℕ} (h : k ≤ m) : #(pre k : Finset (Fin m)) = k := by
  have : (pre k : Finset (Fin m)) = univ.map (Fin.castLEEmb h) := by
    ext i; rw [mem_pre, mem_map]; constructor
    · intro hi; exact ⟨⟨i.1, hi⟩, mem_univ _, rfl⟩
    · rintro ⟨j, -, rfl⟩; exact j.2
  rw [this, card_map, card_univ, Fintype.card_fin]

/-- What is fixed for one class of ordered tables. -/
structure Ordered (ℓ : ℕ) [Fact ℓ.Prime] {m n : ℕ} (b J u v : ℕ) (p ζ δ : ℝ) (ρ : ℕ → ℕ → ℕ)
    (badr : Finset (Fin m)) (badc : Finset (Fin n)) (B : Fin m → Fin n → Bool) : Prop where
  devr : ∀ l ≤ J, ∑ i, |(#{j ∈ pre (l * (v * b)) | B i j = true} : ℝ) - p * #(pre (m := n) (l * (v * b)))| ≤ δ
  devc : ∀ k ≤ J, ∑ j, |(#{i ∈ pre (k * (u * b)) | B i j = true} : ℝ) - p * #(pre (m := m) (k * (u * b)))| ≤ δ
  balr : ∀ a < J * u, grp b a ⊆ badr ∨ ∑ j, |(#{i ∈ grp b a | B i j = true} : ℝ) / b - p| ≤ ζ * n
  balc : ∀ a < J * v, grp b a ⊆ badc ∨ ∑ i, |(#{j ∈ grp b a | B i j = true} : ℝ) / b - p| ≤ ζ * n
  rk : ∀ k ≤ J, ∀ l ≤ J, (rect (pre (k * (u * b))) (pre (l * (v * b))) (toMat ℓ B)).rank = ρ k l

lemma line_lt {m b J u k g l : ℕ} (h : J * (u * b) ≤ m) (hk : k < J) (hg : g < u) (hl : l < b) :
    (k * u + g) * b + l < m := by
  have h1 : (k * u + g) + 1 ≤ J * u := by nlinarith
  have h2 : ((k * u + g) + 1) * b ≤ J * u * b := Nat.mul_le_mul_right _ h1
  nlinarith

/-- The line number l of group g in the grid interval k. -/
def line {m b J u : ℕ} (h : J * (u * b) ≤ m) {k : ℕ} (hk : k < J) (g : Fin u) (l : Fin b) : Fin m :=
  ⟨(k * u + g) * b + l, line_lt h hk g.2 l.2⟩

lemma line_count {m b J u : ℕ} (b0 : 0 < b) (h : J * (u * b) ≤ m) {k : ℕ} (hk : k < J) (g : Fin u) (P : Fin m → Bool) :
    #{l : Fin b | P (line h hk g l) = true} = #{i ∈ grp b (k * u + g) | P i = true} := by
  apply card_bij (fun l _ => line h hk g l)
  · intro l hl
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, (mem_filter.1 hl).2⟩
    change ((k * u + g) * b + l) / b = k * u + g
    rw [mul_comm, Nat.mul_add_div b0, Nat.div_eq_of_lt l.2, add_zero]
  · intro l _ l' _ e
    have := congrArg Fin.val e
    simp only [line] at this
    exact Fin.ext (by omega)
  · intro i hi
    obtain ⟨h1, h2⟩ := mem_filter.1 hi
    have h3 := (mem_filter.1 h1).2
    have e : i = line h hk g ⟨i.1 % b, Nat.mod_lt _ b0⟩ := by
      apply Fin.ext
      simp only [line]
      rw [← h3, mul_comm]; exact (Nat.div_add_mod _ _).symm
    exact ⟨⟨i.1 % b, Nat.mod_lt _ b0⟩, mem_filter.2 ⟨mem_univ _, by rw [← e]; exact h2⟩, e.symm⟩

section
variable {ℓ : ℕ} [Fact ℓ.Prime] {m n b J u v : ℕ} {p ζ δ : ℝ} {ρ : ℕ → ℕ → ℕ}
  {badr : Finset (Fin m)} {badc : Finset (Fin n)}

omit [Fact ℓ.Prime] in
lemma rowPart_rect {F M N : Type*} [Field F] [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N] {X X' : Finset M} (h : X ⊆ X') (Y : Finset N)
    (A : Matrix M N F) : rowPart X (rect X' Y A) = rect X Y A := by
  ext i j; simp only [rect, rowPart, of_apply]
  by_cases h1 : i ∈ X
  · by_cases h2 : j ∈ Y
    · rw [ite_eq_left h1, ite_eq_left ⟨h h1, h2⟩, ite_eq_left ⟨h1, h2⟩]
    · rw [ite_eq_left h1, ite_eq_right (fun h => h2 h.2), ite_eq_right (fun h => h2 h.2)]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]

omit [Fact ℓ.Prime] in
lemma rowPart_rectT {F M N : Type*} [Field F] [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N] (X : Finset M) {Y Y' : Finset N} (h : Y ⊆ Y')
    (A : Matrix M N F) : rowPart Y (rect X Y' A)ᵀ = (rect X Y A)ᵀ := by
  ext j i; simp only [rect, rowPart, of_apply, transpose_apply]
  by_cases h1 : j ∈ Y
  · by_cases h2 : i ∈ X
    · rw [ite_eq_left h1, ite_eq_left ⟨h2, h h1⟩, ite_eq_left ⟨h2, h1⟩]
    · rw [ite_eq_left h1, ite_eq_right (fun h => h2 h.1), ite_eq_right (fun h => h2 h.1)]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.2)]

lemma toMat_mask (X : Finset (Fin m)) (Y : Finset (Fin n)) (B : Fin m → Fin n → Bool) :
    toMat ℓ (mask X Y B) = rect X Y (toMat ℓ B) := by
  ext i j; simp only [toMat, mask, rect, of_apply]
  by_cases h : i ∈ X ∧ j ∈ Y <;> simp [h]

lemma cells_row (A : Fin m → Fin n → Bool) (S : Finset (Fin m)) (Y : Finset (Fin n)) :
    #(cells A S Y) = ∑ i ∈ S, #{j ∈ Y | A i j = true} := by
  unfold cells; rw [card_filter, sum_product]; simp_rw [card_filter]

lemma cells_col (A : Fin m → Fin n → Bool) (X : Finset (Fin m)) (S : Finset (Fin n)) :
    #(cells A X S) = ∑ j ∈ S, #{i ∈ X | A i j = true} := by
  unfold cells; rw [card_filter, sum_product_right]; simp_rw [card_filter]

/-- The structure of one step, from the structure of the class. -/
lemma ordered_step (b0 : 0 < b) (hm : J * (u * b) ≤ m) (hn : J * (v * b) ≤ n) {B : Fin m → Fin n → Bool}
    (hB : Ordered ℓ b J u v p ζ δ ρ badr badc B) {k l : ℕ} (hk : k < J) (hl : l < J)
    {u' v' : ℕ} (er : Fin u' → Fin u) (ec : Fin v' → Fin v)
    (her : ∀ g, ¬ grp b (k * u + er g) ⊆ badr) (hec : ∀ g, ¬ grp b (l * v + ec g) ⊆ badc)
    {A₀ : Fin m → Fin n → Bool}
    (h0 : mask (pre (k * (u * b))) (pre (l * (v * b)))
      (mask (pre ((k + 1) * (u * b))) (pre ((l + 1) * (v * b))) B) = A₀) :
    Step ℓ b n p ζ δ (pre (k * (u * b))) (pre ((k + 1) * (u * b))) (pre (l * (v * b))) (pre ((l + 1) * (v * b)))
      (ρ (k + 1) (l + 1)) (ρ (k + 1) l) (ρ k (l + 1)) (fun g => line hm hk (er g)) (fun g => line hn hl (ec g)) A₀
      (mask (pre ((k + 1) * (u * b))) (pre ((l + 1) * (v * b))) B) := by
  set X : Finset (Fin m) := pre (k * (u * b)) with hX
  set X' : Finset (Fin m) := pre ((k + 1) * (u * b)) with hX'
  set Y : Finset (Fin n) := pre (l * (v * b)) with hY
  set Y' : Finset (Fin n) := pre ((l + 1) * (v * b)) with hY'
  have XX : X ⊆ X' := pre_mono (Nat.mul_le_mul_right _ (by omega))
  have YY : Y ⊆ Y' := pre_mono (Nat.mul_le_mul_right _ (by omega))
  have inside : ∀ {i j}, i ∈ X' → j ∈ Y' → mask X' Y' B i j = B i j := by
    intro i j hi hj; simp [mask, hi, hj]
  have M' : toMat ℓ (mask X' Y' B) = rect X' Y' (toMat ℓ B) := toMat_mask _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h; simp only [mask, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
  · intro i hi j hj; rw [← h0]; simp [mask, hi, hj]
  · rw [M']; exact hB.rk _ hk _ hl
  · rw [M', rowPart_rect XX]; exact hB.rk k hk.le (l + 1) hl
  · rw [M', rowPart_rectT X' YY, rank_transpose]; exact hB.rk (k + 1) hk l hl.le
  · intro S hS
    have e : ((#(cells (mask X' Y' B) S Y) : ℕ) : ℝ) - p * #(S ×ˢ Y) =
        ∑ i ∈ S, ((#{j ∈ Y | B i j = true} : ℝ) - p * #Y) := by
      rw [cells_row, sum_sub_distrib, sum_const, card_product, nsmul_eq_mul]
      push_cast
      congr 1
      · refine sum_congr rfl fun i hi => ?_
        congr 2
        apply filter_congr; intro j hj
        rw [inside (mem_sdiff.1 (hS hi)).1 (YY hj)]
      · ring
    rw [e]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ => abs_nonneg _).trans (hB.devr l hl.le))
  · intro S hS
    have e : ((#(cells (mask X' Y' B) X S) : ℕ) : ℝ) - p * #(X ×ˢ S) =
        ∑ j ∈ S, ((#{i ∈ X | B i j = true} : ℝ) - p * #X) := by
      rw [cells_col, sum_sub_distrib, sum_const, card_product, nsmul_eq_mul]
      push_cast
      congr 1
      · refine sum_congr rfl fun j hj => ?_
        congr 2
        apply filter_congr; intro i hi
        rw [inside (XX hi) (mem_sdiff.1 (hS hj)).1]
      · ring
    rw [e]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ => abs_nonneg _).trans (hB.devc k hk.le))
  · intro g
    have ha : k * u + (er g : ℕ) < J * u := by have := (er g).2; nlinarith
    refine le_trans ?_ ((hB.balr _ ha).resolve_left (her g))
    refine le_trans (sum_le_sum fun j hj => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ Y')
      fun _ _ _ => abs_nonneg _)
    rw [← line_count b0 hm hk (er g) (fun i => B i j)]
    apply le_of_eq; congr 5
    apply filter_congr; intro i _
    rw [inside _ hj]
    rw [hX', mem_pre]; change (k * u + er g) * b + i < _
    have h1 := i.2
    have h2 : k * u + (er g : ℕ) + 1 ≤ (k + 1) * u := by have := (er g).2; nlinarith
    have h3 := Nat.mul_le_mul_right b h2
    nlinarith
  · intro g
    have ha : l * v + (ec g : ℕ) < J * v := by have := (ec g).2; nlinarith
    refine le_trans ?_ ((hB.balc _ ha).resolve_left (hec g))
    refine le_trans (sum_le_sum fun j hj => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ X')
      fun _ _ _ => abs_nonneg _)
    rw [← line_count b0 hn hl (ec g) (fun i => B j i)]
    apply le_of_eq; congr 5
    apply filter_congr; intro i _
    rw [inside hj _]
    rw [hY', mem_pre]; change (l * v + ec g) * b + i < _
    have h1 := i.2
    have h2 : l * v + (ec g : ℕ) + 1 ≤ (l + 1) * v := by have := (ec g).2; nlinarith
    have h3 := Nat.mul_le_mul_right b h2
    nlinarith

end
end MarginEntropy
