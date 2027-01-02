module

public import Review.NearFair.CopyOverlap

@[expose] public section

/-!
# Intersections between row and column labels

Each label determines two dependent rows or columns from retained ones.
Their intersection therefore determines `4*n-4` entries from the remaining
submatrix. The generic product-law fiber bound supplies the probability.
-/

namespace NearFair

open Finset Tikhomirov
open scoped Classical

noncomputable section

def copy2Deleted {n : ℕ} : Copy2Label n → Finset (Fin n)
  | Sum.inl (s, _, _) => ({1, 2} : Finset (Fin 3)).image (selectedRows s)
  | Sum.inr (s, t, _, _) => (univ.filter (pairDependent t)).image (selectedRows s)

theorem mem_image_embedding {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : κ ↪ ι) (s : Finset κ) (i : κ) : e i ∈ s.image e ↔ i ∈ s := by
  simp [Finset.mem_image, e.injective.eq_iff]

theorem copy2Deleted_card {n : ℕ} (l : Copy2Label n) : (copy2Deleted l).card = 2 := by
  rcases l with ⟨s, a, b⟩ | ⟨s, t, a, b⟩
  · simp [copy2Deleted]
  · rw [copy2Deleted, Finset.card_image_of_injective _ (selectedRows s).injective]
    simpa [Fintype.card_subtype] using pairDependent_card t

theorem copy2Pattern_unique_outside_deleted {n : ℕ} (l : Copy2Label n)
    (x y : Fin n → Bool) (hx : copy2Pattern l x) (hy : copy2Pattern l y)
    (hkeep : ∀ i, i ∉ copy2Deleted l → x i = y i) : x = y := by
  rcases l with ⟨s, a, b⟩ | ⟨s, t, a, b⟩
  · have h0 : x (selectedRows s 0) = y (selectedRows s 0) := by
      apply hkeep
      change selectedRows s 0 ∉ ({1, 2} : Finset (Fin 3)).image (selectedRows s)
      rw [mem_image_embedding]
      decide
    have he := triplePattern_unique a b (fun i => x (selectedRows s i))
      (fun i => y (selectedRows s i)) hx hy h0
    funext i
    by_cases hi : i ∈ copy2Deleted (Sum.inl (s, a, b))
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact congrFun he j
    · exact hkeep i hi
  · have he := pairPattern_unique t a b (fun i => x (selectedRows s i))
        (fun i => y (selectedRows s i)) hx hy (fun i hi => by
          apply hkeep
          change selectedRows s i ∉ (univ.filter (pairDependent t)).image (selectedRows s)
          rw [mem_image_embedding]
          simpa using hi)
    funext i
    by_cases hi : i ∈ copy2Deleted (Sum.inr (s, t, a, b))
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact congrFun he j
    · exact hkeep i hi

def copy2CrossEvent {n : ℕ} (l l' : Copy2Label n) (M : Fin n → Fin n → Bool) : Prop :=
  columnEvent (copy2Pattern l) M ∧ columnEvent (copy2Pattern l') (transposeEquiv (Fin n) (Fin n) M)

theorem copy2Cross_unique {n : ℕ} (l l' : Copy2Label n)
    (M N : Fin n → Fin n → Bool) (hM : copy2CrossEvent l l' M) (hN : copy2CrossEvent l l' N)
    (hkeep : ∀ i j, i ∉ copy2Deleted l → j ∉ copy2Deleted l' → M i j = N i j) : M = N := by
  have hrows (i : Fin n) (hi : i ∉ copy2Deleted l) : M i = N i :=
    copy2Pattern_unique_outside_deleted l' (M i) (N i) (hM.2 i) (hN.2 i)
      (fun j hj => hkeep i j hi hj)
  funext i j
  have hcols : (fun i => M i j) = (fun i => N i j) :=
    copy2Pattern_unique_outside_deleted l (fun i => M i j) (fun i => N i j) (hM.1 j) (hN.1 j)
      (fun i hi => congrFun (hrows i hi) j)
  exact congrFun hcols i

def matrixCurryEquiv (ι κ : Type*) : (ι × κ → Bool) ≃ (ι → κ → Bool) where
  toFun := Function.curry
  invFun := Function.uncurry
  left_inv _ := rfl
  right_inv _ := rfl

theorem prob_bernVec_curry {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (p : ℝ) (E : (ι → κ → Bool) → Prop) :
    prob (bernVec p (ι × κ)) (fun x => E (Function.curry x)) = prob (bernMat p ι κ) E := by
  apply Tikhomirov.Reduction.prob_comp_equiv (matrixCurryEquiv ι κ)
  intro x
  unfold bernVec bernMat piW
  exact (Fintype.prod_prod_type (fun z : ι × κ => bern p (x z))).symm

theorem card_cross_deleted {n : ℕ} (D E : Finset (Fin n)) (hD : D.card = 2) (hE : E.card = 2) :
    Fintype.card {z : Fin n × Fin n // z.1 ∈ D ∨ z.2 ∈ E} = 4 * n - 4 := by
  let U := (D.product univ) ∪ (univ.product E)
  have hinter : (D.product (univ : Finset (Fin n))) ∩ (univ.product E) = D.product E := by
    ext z
    simp only [Finset.product_eq_sprod, mem_inter, mem_product, mem_univ, and_true, true_and]
  have hcard := card_union_add_card_inter (D.product (univ : Finset (Fin n))) (univ.product E)
  rw [hinter] at hcard
  simp only [Finset.product_eq_sprod, card_product, hD, hE, card_univ, Fintype.card_fin] at hcard
  have hfilter : ((univ : Finset (Fin n × Fin n)).filter (fun z => z.1 ∈ D ∨ z.2 ∈ E)) = U := by
    ext z
    simp [U, Finset.product_eq_sprod]
  rw [Fintype.card_subtype, hfilter]
  change U.card = _
  change U.card + 2 * 2 = 2 * n + n * 2 at hcard
  omega

/-- Exact finite-dimensional cross-intersection estimate, with no
restriction on the relative bias except the displayed largest-atom bound. -/
theorem prob_copy2Cross_le {n : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (l l' : Copy2Label n) :
    prob (bernMat p (Fin n) (Fin n)) (copy2CrossEvent l l') ≤ h ^ (4 * n - 4) := by
  rw [← prob_bernVec_curry]
  have hc := card_cross_deleted (copy2Deleted l) (copy2Deleted l')
    (copy2Deleted_card l) (copy2Deleted_card l')
  rw [← hc]
  apply columnMass_le_of_unique_fibers hp0 hp1 hh hp hpc
    (fun z : Fin n × Fin n => z.1 ∈ copy2Deleted l ∨ z.2 ∈ copy2Deleted l')
  intro x y hx hy hkeep
  have he := copy2Cross_unique l l' (Function.curry x) (Function.curry y) hx hy
    (fun i j hi hj => hkeep (i, j) (by simp [hi, hj]))
  funext z
  exact congrFun (congrFun he z.1) z.2

end

end NearFair
