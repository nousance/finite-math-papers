module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

/-! # A bound on all principal nullities in a random symmetric matrix

Fix the diagonal and take independent Boolean entries above the diagonal.
The distributions may depend on the positions. A choice of a principal
square and a basis within it colours each index in one of three ways.
The basis rows determine the missing triangle, whose entries each cost
at most `q`. Summing gives the finite bound used at end zero in Paper 11.
-/

noncomputable section
namespace FiniteMath.Verification.SymmNullity
open Finset
open scoped Classical

section
variable {ι K : Type} [Field K]

/-- Rank of a principal submatrix. -/
def rankOn (M : Matrix ι ι K) (S : Finset ι) : ℕ :=
  (M.submatrix (fun i : S => i.val) (fun i : S => i.val)).rank

/-- The rows in P span the principal square on S, and their number is its rank. -/
def Covers (M : Matrix ι ι K) (S P : Finset ι) : Prop :=
  P ⊆ S ∧ P.card = rankOn M S ∧
    ∀ i ∈ S, ∃ c : P → K, ∀ j ∈ S, M i j = ∑ a : P, c a * M a.val j

end

/-- The probability of E under independent draws with individual masses w. -/
def mass {I X : Type} [Fintype I] [Fintype X] (w : I → X → ℝ) (E : (I → X) → Prop) : ℝ :=
  ∑ ξ : I → X, if E ξ then ∏ i, w i (ξ i) else 0

/-- Orient each strict off-diagonal pair upwards. The diagonal is fixed. -/
def table {n : ℕ} (a : Fin n → Bool) (ξ : Fin n × Fin n → Bool) :
    Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if (if i < j then ξ (i,j) else if j < i then ξ (j,i) else a i) then 1 else 0

/-- Positions of the free bits within a principal square. -/
def pairs {n : ℕ} (D : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (D ×ˢ D).filter fun x => x.1 < x.2

/-- A basis selected from the rows of the principal submatrix gives a cover. -/
theorem exists_cover {ι K : Type} [Field K] (M : Matrix ι ι K) (S : Finset ι) :
    ∃ P : Finset ι, Covers M S P := by
  let A := M.submatrix (fun i : S => i.val) (fun i : S => i.val)
  obtain ⟨κ, f, hf, hspan, hlin⟩ := exists_linearIndependent' K A.row
  let := Fintype.ofInjective f hf
  let e : κ ↪ ι := ⟨fun a => (f a).val, Subtype.val_injective.comp hf⟩
  let P := univ.map e
  refine ⟨P, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨a, _, rfl⟩ := mem_map.mp hi
    exact (f a).property
  · change (univ.map e).card = A.rank
    rw [card_map, card_univ, ← finrank_span_eq_card hlin, hspan, A.finrank_span_range_row]
  · let g : κ ≃ P :=
      (Equiv.subtypeUnivEquiv (fun a : κ => mem_univ a)).symm.trans (equivMap e univ)
    intro i hi
    have hrow : A.row ⟨i, hi⟩ ∈ Submodule.span K (Set.range (A.row ∘ f)) := by
      rw [hspan]
      exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hrow
    refine ⟨c ∘ g.symm, fun j hj => ?_⟩
    have h := congrFun hc.symm (⟨j, hj⟩ : S)
    rw [Finset.sum_apply] at h
    refine h.trans (Fintype.sum_equiv g _ _ ?_)
    intro a
    simp only [Function.comp_apply, g.symm_apply_apply]
    rfl

/-- Two symmetric principal squares agreeing on a common row cover agree everywhere. -/
theorem cover_determines {ι K : Type} [Field K] (M N : Matrix ι ι K)
    (hM : M.IsSymm) (hN : N.IsSymm) {S P : Finset ι}
    (u : Covers M S P) (v : Covers N S P)
    (same : ∀ i ∈ P, ∀ j ∈ S, M i j = N i j) :
    ∀ i ∈ S, ∀ j ∈ S, M i j = N i j := by
  intro i hi j hj
  obtain ⟨c, hc⟩ := u.2.2 i hi
  obtain ⟨d, hd⟩ := v.2.2 j hj
  -- The expansion of row i in M also holds on the covered columns of N.
  have hcol (b : P) : N b.val i = ∑ a : P, c a * N b.val a.val := by
    rw [← same b b.property i hi, hM.apply i b, hc b (u.1 b.property)]
    refine sum_congr rfl fun a _ => ?_
    rw [hM.apply b a, same b b.property a (u.1 a.property)]
  calc
    M i j = ∑ a : P, c a * ∑ b : P, d b * N b.val a.val := by
      rw [hc j hj]
      refine sum_congr rfl fun a _ => ?_
      rw [same a a.property j hj, hN.apply j a, hd a (v.1 a.property)]
    _ = ∑ b : P, d b * ∑ a : P, c a * N b.val a.val := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => mul_left_comm _ _ _
    _ = N i j := by
      rw [hN.apply j i, hd i hi]
      exact sum_congr rfl fun b _ => congrArg (d b * ·) (hcol b).symm

/-- If fixing the coordinates outside `T` leaves at most one admissible assignment,
the event has mass at most the product of the coordinate bounds on `T`. -/
theorem mass_le_of_unique {I X : Type} [Fintype I] [Fintype X]
    (w : I → X → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hnorm : ∀ i, ∑ x, w i x = 1)
    (E : (I → X) → Prop) (T : Finset I) (q : ℝ) (hq : 0 ≤ q)
    (hmax : ∀ i ∈ T, ∀ x, w i x ≤ q)
    (uniq : ∀ ξ η : I → X, E ξ → E η → (∀ i ∉ T, ξ i = η i) → ξ = η) :
    mass w E ≤ q ^ T.card := by
  classical
  let restrict (ξ : I → X) (i : {i // i ∉ T}) := ξ i
  unfold mass
  rw [← sum_filter]
  calc
    _ ≤ ∑ η : {i // i ∉ T} → X, q ^ T.card * ∏ i, w i.val (η i) := by
      refine sum_le_sum_of_injOn restrict ?_ (subset_univ _) ?_ ?_
      · intro ξ hξ η hη he
        exact uniq ξ η (mem_filter.mp hξ).2 (mem_filter.mp hη).2
          fun i hi => congrFun he ⟨i, hi⟩
      · intro ξ _
        rw [← prod_mul_prod_compl T, prod_subtype Tᶜ (fun _ => mem_compl)]
        apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => hw _ _)
        rw [← prod_const]
        exact prod_le_prod₀ (fun _ _ => hw _ _) (fun i hi => hmax i hi _)
      · exact fun _ _ _ => mul_nonneg (pow_nonneg hq _) (prod_nonneg fun _ _ => hw _ _)
    _ = q ^ T.card := by
      rw [← mul_sum, ← Fintype.prod_sum (fun (i : {i // i ∉ T}) x => w i.val x)]
      simp [hnorm]

open scoped Classical

theorem pairs_card {n : ℕ} (D : Finset (Fin n)) : (pairs D).card = D.card.choose 2 :=
  Finset.card_product_filter_lt

/-- The three colours mark the complement of S, S outside P, and P, respectively. -/
private theorem nested_pairs (n : ℕ) :
    ∃ t : Finset (Finset (Fin n) × Finset (Fin n)),
      t.card ≤ 3 ^ n ∧ ∀ S P, (S, P) ∈ t ↔ P ⊆ S := by
  let decode (c : Fin n → Fin 3) :=
    (univ.filter fun i => c i ≠ 0, univ.filter fun i => c i = 2)
  refine ⟨univ.image decode, card_image_le.trans ?_, ?_⟩
  · simp
  intro S P
  constructor
  · intro h
    obtain ⟨c, _, heq⟩ := mem_image.mp h
    have hsub : (decode c).2 ⊆ (decode c).1 := by
      intro i hi
      have hc := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _, by rw [hc]; decide⟩
    rwa [heq] at hsub
  · intro h
    refine mem_image.mpr ⟨fun i => if i ∈ P then 2 else if i ∈ S then 1 else 0,
      mem_univ _, Prod.ext ?_ ?_⟩
    · ext i
      by_cases hi : i ∈ P
      · simp [decode, hi, h hi]
      · by_cases hs : i ∈ S <;> simp [decode, hi, hs]
    · ext i
      by_cases hi : i ∈ P <;> by_cases hs : i ∈ S <;> simp [decode, hi, hs]

/-- A point in the covered event contributes its full weight to at least one summand. -/
private theorem mass_le_sum {I X T : Type} [Fintype I] [Fintype X]
    (w : I → X → ℝ) (hw : ∀ i x, 0 ≤ w i x)
    (E : (I → X) → Prop) (G : T → (I → X) → Prop) (t : Finset T)
    (cover : ∀ ξ, E ξ → ∃ a ∈ t, G a ξ) :
    mass w E ≤ ∑ a ∈ t, mass w (G a) := by
  unfold mass
  rw [sum_comm]
  apply sum_le_sum
  intro ξ _
  have hnonneg : ∀ a ∈ t, 0 ≤ if G a ξ then ∏ i, w i (ξ i) else 0 := by
    intro a _
    split
    · exact prod_nonneg fun i _ => hw i _
    · exact le_rfl
  by_cases h : E ξ
  · obtain ⟨a, ha, hG⟩ := cover ξ h
    simpa only [ite_eq_left h, ite_eq_left hG] using single_le_sum hnonneg ha
  · rw [ite_eq_right h]
    exact sum_nonneg hnonneg

theorem mass_union_cover {I X : Type} [Fintype I] [Fintype X] {n : ℕ}
    (w : I → X → ℝ) (hw : ∀ i x, 0 ≤ w i x)
    (E : (I → X) → Prop) (F : Finset (Fin n) → Finset (Fin n) → (I → X) → Prop)
    (B : ℝ) (hB : 0 ≤ B)
    (covered : ∀ ξ, E ξ → ∃ S P : Finset (Fin n), P ⊆ S ∧ F S P ξ)
    (cost : ∀ S P : Finset (Fin n), P ⊆ S → mass w (F S P) ≤ B) :
    mass w E ≤ (3:ℝ)^n * B := by
  obtain ⟨t, ht, hmem⟩ := nested_pairs n
  calc
    mass w E ≤ ∑ a ∈ t, mass w (F a.1 a.2) := by
      apply mass_le_sum w hw E (fun a => F a.1 a.2) t
      intro ξ h
      obtain ⟨S, P, hsub, hF⟩ := covered ξ h
      exact ⟨(S, P), (hmem S P).mpr hsub, hF⟩
    _ ≤ ∑ _a ∈ t, B := sum_le_sum fun a ha => cost _ _ ((hmem _ _).mp ha)
    _ = (t.card : ℝ) * B := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (3 : ℝ) ^ n * B := mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hB

variable {n : ℕ} (a : Fin n → Bool)

private theorem table_symm (ξ : Fin n × Fin n → Bool) : (table a ξ).IsSymm := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [table, h, h.not_gt]
  · rfl
  · simp [table, h, h.not_gt]

/-- Fixing all bits except the pairs off a row basis leaves at most one table. -/
theorem unique_off_cover (S P : Finset (Fin n)) (ξ η : Fin n × Fin n → Bool)
    (u : Covers (table a ξ) S P) (v : Covers (table a η) S P)
    (agree : ∀ e ∉ pairs (S \ P), ξ e = η e) : ξ = η := by
  have hs : ∀ i ∈ P, ∀ j ∈ S, table a ξ i j = table a η i j := by
    intro i hi j _
    have hi' : i ∉ S \ P := by simp [hi]
    have h₁ := agree (i, j) (by simp [pairs, hi'])
    have h₂ := agree (j, i) (by simp [pairs, hi'])
    simp only [table, Matrix.of_apply, h₁, h₂]
  have he := cover_determines _ _ (table_symm a ξ) (table_symm a η) u v hs
  funext e
  by_cases h : e ∈ pairs (S \ P)
  · obtain ⟨he', hij⟩ := mem_filter.mp h
    obtain ⟨hi, hj⟩ := mem_product.mp he'
    have hval := he e.1 (mem_sdiff.mp hi).1 e.2 (mem_sdiff.mp hj).1
    cases hξ : ξ e <;> cases hη : η e <;> simp [table, hij, hξ, hη] at hval ⊢
  · exact agree e h

/-- Every principal nullity is below v, except on an event of the indicated
mass. Only strict upper entries need an atom bound. The diagonal is arbitrary. -/
theorem simultaneous_nullity (w : Fin n × Fin n → Bool → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hnorm : ∀ i, ∑ x, w i x = 1)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hmax : ∀ i j : Fin n, i < j → ∀ x, w (i, j) x ≤ q) (v : ℕ) :
    mass w (fun ξ => ∃ S : Finset (Fin n), v ≤ S.card - rankOn (table a ξ) S) ≤
      (3 : ℝ)^n * q ^ (v.choose 2) := by
  let F := fun S P ξ => v ≤ (S \ P : Finset (Fin n)).card ∧ Covers (table a ξ) S P
  apply mass_union_cover w hw _ F _ (pow_nonneg hq _)
  · rintro ξ ⟨S, hS⟩
    obtain ⟨P, hP⟩ := exists_cover (table a ξ) S
    refine ⟨S, P, hP.1, ?_, hP⟩
    rwa [card_sdiff_of_subset hP.1, hP.2.1]
  · intro S P _
    by_cases h : v ≤ (S \ P).card
    · refine (mass_le_of_unique w hw hnorm (F S P) (pairs (S \ P)) q hq ?_ ?_).trans ?_
      · exact fun e he => hmax e.1 e.2 (mem_filter.mp he).2
      · exact fun ξ η u u' => unique_off_cover a S P ξ η u.2 u'.2
      · rw [pairs_card]
        exact pow_le_pow_of_le_one hq hq' (Nat.choose_le_choose _ h)
    · simpa [mass, F, h] using pow_nonneg hq (v.choose 2)

end FiniteMath.Verification.SymmNullity
end
