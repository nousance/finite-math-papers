module

public import Review.BallsAlgorithmProof.Cases

@[expose] public section

/-! The program counts the tables of each rank. -/

noncomputable section
namespace BallsAlg
open Finset
open scoped Classical

variable {m n a b : ℕ}

def diff (Y X : Table m n) : Fin m → Fin n → SignType :=
  fun i j => if Y i j = X i j then 0 else if Y i j then 1 else -1

lemma diff_cast (Y X : Table m n) (i : Fin m) (j : Fin n) : (diff Y X i j : ℚ) = difference Y X i j := by
  unfold diff difference
  cases Y i j <;> cases X i j <;> simp

lemma cast_inj {v w : SignType} (h : (v : ℚ) = w) : v = w := by
  rcases SignType.trichotomy v with rfl | rfl | rfl <;> rcases SignType.trichotomy w with rfl | rfl | rfl <;> first | rfl | (exfalso; norm_num at h)

lemma diff_inj {Y Y' X : Table m n} (h : diff Y X = diff Y' X) : Y = Y' := by
  funext i j
  have := congrFun (congrFun h i) j
  unfold diff at this
  revert this
  cases Y i j <;> cases Y' i j <;> cases X i j <;> simp

lemma margins_iff (Y X : Table m n) :
    SameMargins Y X ↔ (∀ i, ∑ j, difference Y X i j = 0) ∧ ∀ j, ∑ i, difference Y X i j = 0 := by
  have h : ∀ (l : ℕ) (x y : Fin l → Bool),
      (∑ j, ((if y j then 1 else 0 : ℚ) - if x j then 1 else 0) = 0 ↔ #{j | y j = true} = #{j | x j = true}) := by
    intro l x y
    rw [sum_sub_distrib, sub_eq_zero, sum_boole, sum_boole, Nat.cast_inj]
  unfold SameMargins difference
  exact and_congr (forall_congr' fun i => (h _ _ _).symm) (forall_congr' fun j => (h _ _ _).symm)

lemma rank_types (W : Fin a → Fin b → SignType) (τ : Fin m → Fin a) (κ : Fin n → Fin b) (hτ : Function.Surjective τ)
    (hκ : Function.Surjective κ) {D : Matrix (Fin m) (Fin n) ℚ} (hD : ∀ i j, D i j = W (τ i) (κ j)) :
    D.rank = (Matrix.of fun s t => (W s t : ℚ)).rank := by
  obtain ⟨g, hg⟩ := hτ.hasRightInverse
  obtain ⟨g', hg'⟩ := hκ.hasRightInverse
  refine le_antisymm ?_ ?_
  · have : D = (Matrix.of fun s t => (W s t : ℚ)).submatrix τ κ := by ext i j; simp [hD]
    rw [this]; exact Matrix.rank_submatrix_le _ _ _
  · have : (Matrix.of fun s t => (W s t : ℚ)) = D.submatrix g g' := by ext i j; simp [hD, hg i, hg' j]
    rw [this]; exact Matrix.rank_submatrix_le _ _ _

lemma good_iff (X : Table m n) (ρ : ℕ) (q : Prescription m n) (p : Lab m n a b) :
    p ∈ goodLabels X ρ q a b ↔ ∃ Y ∈ sphere X ρ q, p ∈ labels (diff Y X) a b := by
  constructor
  · intro hp
    obtain ⟨hW, hr, hτ, hκ, hf, h1, h2⟩ := (mem_filter.1 hp).2
    choose Y hY hY2 using hf
    have e : ∀ i j, difference Y X i j = p.1 (p.2.1 i) (p.2.2 j) := by
      intro i j; unfold difference; rw [hY]; ring
    refine ⟨Y, mem_filter.2 ⟨mem_univ _, (margins_iff Y X).2 ⟨fun i => ?_, fun j => ?_⟩, ?_, fun i j b hb => hY2 i j b hb⟩,
      mem_filter.2 ⟨mem_univ _, hW, hτ, hκ, fun i j => cast_inj ?_⟩⟩
    · rw [← h1 i]; exact sum_congr rfl fun j _ => e i j
    · rw [← h2 j]; exact sum_congr rfl fun i _ => e i j
    · rw [rank_types p.1 p.2.1 p.2.2 hτ hκ e, hr]
    · rw [diff_cast, e]
  · rintro ⟨Y, hY, hp⟩
    obtain ⟨-, hm, hr, hq⟩ := mem_filter.1 hY
    obtain ⟨-, hW, hτ, hκ, hd⟩ := mem_filter.1 hp
    have e : ∀ i j, difference Y X i j = p.1 (p.2.1 i) (p.2.2 j) := fun i j => by rw [← diff_cast, hd]
    have hm := (margins_iff Y X).1 hm
    refine mem_filter.2 ⟨mem_univ _, hW, ?_, hτ, hκ, fun i j => ⟨Y i j, ?_, fun b hb => hq i j b hb⟩, fun i => ?_, fun j => ?_⟩
    · rw [← hr, rank_types p.1 p.2.1 p.2.2 hτ hκ e]
    · rw [← e]; unfold difference; ring
    · rw [← hm.1 i]; exact sum_congr rfl fun j _ => (e i j).symm
    · rw [← hm.2 j]; exact sum_congr rfl fun i _ => (e i j).symm

lemma card_good (X : Table m n) (ρ : ℕ) (q : Prescription m n) (a b : ℕ) :
    #(goodLabels X ρ q a b) =
      #{Y ∈ sphere X ρ q | #(rowsOf (diff Y X)) = a ∧ #(colsOf (diff Y X)) = b} * (a.factorial * b.factorial) := by
  have h : goodLabels X ρ q a b = (sphere X ρ q).biUnion fun Y => labels (diff Y X) a b := by
    ext p; rw [good_iff, mem_biUnion]
  rw [h, card_biUnion]
  · simp only [card_labels]
    rw [← sum_filter, sum_const, smul_eq_mul]
  · intro Y _ Y' _ hne
    refine disjoint_left.2 fun p hp hp' => hne (diff_inj (X := X) ?_)
    funext i j
    rw [(mem_filter.1 hp).2.2.2.2 i j, (mem_filter.1 hp').2.2.2.2 i j]

/-- A ternary matrix of rank ρ has at most 3^ρ kinds of rows. -/
lemma few_rows (d : Fin m → Fin n → SignType) (D : Matrix (Fin m) (Fin n) ℚ) (hD : ∀ i j, D i j = d i j) :
    #(rowsOf d) ≤ 3 ^ D.rank := by
  obtain ⟨κ, g, hg, hs, hl⟩ := exists_linearIndependent' ℚ D.col
  have : Finite κ := Finite.of_injective g hg
  have : Fintype κ := Fintype.ofFinite κ
  have hk : Fintype.card κ = D.rank := by
    rw [← Matrix.finrank_span_range_col, ← hs, finrank_span_eq_card hl]
  have key : ∀ i i', (∀ x, d i (g x) = d i' (g x)) → d i = d i' := by
    intro i i' h
    have h1 : ∀ v ∈ Submodule.span ℚ (Set.range D.col), v i = v i' := by
      rw [← hs]
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv => obtain ⟨x, rfl⟩ := hv; change D i (g x) = D i' (g x); rw [hD, hD, h x]
      | zero => rfl
      | add u v _ _ hu hv => simp [hu, hv]
      | smul c v _ hv => simp [hv]
    funext j
    refine cast_inj ?_
    rw [← hD, ← hD]
    exact h1 (D.col j) (Submodule.subset_span ⟨j, rfl⟩)
  have hc : Fintype.card (κ → SignType) = 3 ^ D.rank := by
    rw [Fintype.card_fun, hk]; rfl
  rw [← hc, ← card_univ]
  refine card_le_card_of_injOn (fun v x => v (g x)) (fun _ _ => mem_univ _) ?_
  intro v hv w hw h
  obtain ⟨i, -, rfl⟩ := mem_image.1 hv
  obtain ⟨i', -, rfl⟩ := mem_image.1 hw
  exact key i i' fun x => congrFun h x

lemma few_cols (d : Fin m → Fin n → SignType) (D : Matrix (Fin m) (Fin n) ℚ) (hD : ∀ i j, D i j = d i j) :
    #(colsOf d) ≤ 3 ^ D.rank := by
  rw [← Matrix.rank_transpose]
  exact few_rows (fun j i => d i j) D.transpose fun j i => hD i j

theorem count_eq (X : Table m n) (ρ : ℕ) (q : Prescription m n) : count X ρ q = #(sphere X ρ q) := by
  unfold count
  have h : ∀ a b, (∑ c ∈ listed m n a b (least X) with Passes X ρ q (least X) c, caseCount X q (least X) c) / (a.factorial * b.factorial) =
      #{Y ∈ sphere X ρ q | #(rowsOf (diff Y X)) = a ∧ #(colsOf (diff Y X)) = b} := by
    intro a b
    rw [cases_eq, card_good, Nat.mul_div_cancel _ (Nat.mul_pos a.factorial_pos b.factorial_pos)]
  simp only [h]
  rw [← sum_product']
  rw [card_eq_sum_card_fiberwise (f := fun Y => (#(rowsOf (diff Y X)), #(colsOf (diff Y X))))
    (t := range (3 ^ ρ + 1) ×ˢ range (3 ^ ρ + 1))]
  · refine sum_congr rfl fun p _ => ?_
    first | rfl | (congr 1; done) | (congr 1; ext Y; simp [Prod.ext_iff])
  · intro Y hY
    have hr := (mem_filter.1 hY).2.2.1
    have h1 := few_rows (diff Y X) _ fun i j => (diff_cast Y X i j).symm
    have h2 := few_cols (diff Y X) _ fun i j => (diff_cast Y X i j).symm
    rw [hr] at h1 h2
    exact mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le h1), mem_range.2 (Nat.lt_succ_of_le h2)⟩

end BallsAlg
