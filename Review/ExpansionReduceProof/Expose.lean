module

public import Review.ExpansionReduceProof.Defs
public import Review.ExpansionTermsProof.ReductionNets

@[expose] public section

/-! # Exposing part of a random matrix -/

noncomputable section
namespace FiniteMath.Verification.ExpansionReduceSteps

open Finset Filter Module Topology Matrix ExpansionTermsReduction
open scoped Classical

variable {m n d k l N : ℕ} {ρ δ : ℝ}

/-- As `if_congr`, for all instances of decidability. -/
theorem ite_iff {α : Type*} {p q : Prop} {_ : Decidable p} {_ : Decidable q} {a b c : α} (h : p ↔ q)
    (hab : p → a = b) : (if p then a else c) = if q then b else c := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp), hab hp]
  · rw [ite_eq_right hp, ite_eq_right fun hq => hp (h.mpr hq)]

/-- The product weight of an array. -/
def wt (ρ δ : ℝ) (x : Draw m n) : ℝ := ∏ i, ∏ j, entry ρ δ (x i j)

theorem pr_eq_sum (ρ δ : ℝ) (E : Set (Draw m n)) : pr ρ δ E = ∑ x, if x ∈ E then wt ρ δ x else 0 := rfl

theorem wt_nonneg (h : IsLaw ρ δ) (x : Draw m n) : 0 ≤ wt ρ δ x := law_nonneg h x

/-- The entries of `y` at the places in `B`, and those of `x` elsewhere. -/
def graft (B : Fin m → Fin n → Prop) (x y : Draw m n) : Draw m n := fun i j => if B i j then y i j else x i j

theorem graft_new {B : Fin m → Fin n → Prop} {i : Fin m} {j : Fin n} (h : B i j) (x y : Draw m n) :
    graft B x y i j = y i j := ite_eq_left h

theorem graft_old {B : Fin m → Fin n → Prop} {i : Fin m} {j : Fin n} (h : ¬ B i j) (x y : Draw m n) :
    graft B x y i j = x i j := ite_eq_right h

theorem graft_graft (B : Fin m → Fin n → Prop) (x y : Draw m n) :
    graft B (graft B x y) (graft B y x) = x := by
  funext i j
  by_cases h : B i j <;> simp [graft, h]

theorem wt_graft (B : Fin m → Fin n → Prop) (x y : Draw m n) :
    wt ρ δ (graft B x y) * wt ρ δ (graft B y x) = wt ρ δ x * wt ρ δ y := by
  simp only [wt, ← prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases h : B i j <;> simp [graft, h, mul_comm]

/-- The entries at the places in `B` may be drawn again. -/
theorem pr_expose (ρ δ : ℝ) (B : Fin m → Fin n → Prop) (E : Set (Draw m n)) :
    pr ρ δ E = ∑ x, wt ρ δ x * pr ρ δ {y | graft B x y ∈ E} := by
  let e : Draw m n × Draw m n ≃ Draw m n × Draw m n :=
    ⟨fun q => (graft B q.1 q.2, graft B q.2 q.1), fun q => (graft B q.1 q.2, graft B q.2 q.1),
      fun q => by simp only [graft_graft], fun q => by simp only [graft_graft]⟩
  calc pr ρ δ E = ∑ q : Draw m n × Draw m n, if q.1 ∈ E then wt ρ δ q.1 * wt ρ δ q.2 else 0 := by
        rw [Fintype.sum_prod_type, pr_eq_sum]
        refine sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ E
        · simp only [ite_eq_left hx]
          rw [← mul_sum, show ∑ y : Draw m n, wt ρ δ y = 1 from draw_sum ρ δ m n, mul_one]
        · simp only [ite_eq_right hx, sum_const_zero]
    _ = ∑ q : Draw m n × Draw m n, if (e q).1 ∈ E then wt ρ δ (e q).1 * wt ρ δ (e q).2 else 0 :=
        (e.sum_comp fun q => if q.1 ∈ E then wt ρ δ q.1 * wt ρ δ q.2 else 0).symm
    _ = ∑ q : Draw m n × Draw m n, if graft B q.1 q.2 ∈ E then wt ρ δ q.1 * wt ρ δ q.2 else 0 := by
        refine sum_congr rfl fun q _ => ?_
        rw [show wt ρ δ (e q).1 * wt ρ δ (e q).2 = wt ρ δ q.1 * wt ρ δ q.2 from wt_graft B _ _]
        rfl
    _ = _ := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun x _ => ?_
        rw [pr_eq_sum, mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [mul_ite, mul_zero]
        rfl

/-- An event inside `A`, where `A` is visible from the exposed entries and the fresh entries pay `b`. -/
theorem pr_fresh (h : IsLaw ρ δ) (B : Fin m → Fin n → Prop) {A E : Set (Draw m n)} {b : ℝ}
    (hEA : E ⊆ A) (hA : ∀ x y, graft B x y ∈ A → x ∈ A)
    (hb : ∀ x ∈ A, pr ρ δ {y | graft B x y ∈ E} ≤ b) : pr ρ δ E ≤ b * pr ρ δ A := by
  rw [pr_expose ρ δ B E, pr_eq_sum, mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ A
  · rw [ite_eq_left hx, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb x hx) (wt_nonneg h x)
  · rw [ite_eq_right hx, mul_zero]
    have : {y | graft B x y ∈ E} = (∅ : Set (Draw m n)) :=
      Set.eq_empty_of_forall_notMem fun y hy => hx (hA x y (hEA hy))
    rw [this]
    simp [pr]

/-- Events at disjoint places are independent. -/
theorem pr_places (ρ δ : ℝ) (B : Fin m → Fin n → Prop) (E F : Set (Draw m n))
    (hE : ∀ x y : Draw m n, (∀ i j, ¬ B i j → x i j = y i j) → (x ∈ E ↔ y ∈ E))
    (hF : ∀ x y : Draw m n, (∀ i j, B i j → x i j = y i j) → (x ∈ F ↔ y ∈ F)) :
    pr ρ δ (E ∩ F) = pr ρ δ E * pr ρ δ F := by
  rw [pr_expose ρ δ B, pr_eq_sum ρ δ E, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  have hEx (y : Draw m n) : graft B x y ∈ E ↔ x ∈ E := hE _ _ fun i j h => graft_old h x y
  have hFy (y : Draw m n) : graft B x y ∈ F ↔ y ∈ F := hF _ _ fun i j h => graft_new h x y
  by_cases hx : x ∈ E
  · rw [ite_eq_left hx]
    congr 2
    ext y
    simp [Set.mem_inter_iff, hEx, hFy, hx]
  · rw [ite_eq_right hx, zero_mul]
    have : {y | graft B x y ∈ E ∩ F} = (∅ : Set (Draw m n)) :=
      Set.eq_empty_of_forall_notMem fun y hy => hx ((hEx y).mp hy.1)
    rw [this]
    simp [pr]

/-- A selected set of rows is a smaller random matrix. -/
theorem pr_rows (ρ δ : ℝ) (e : Fin k ↪ Fin m) (E : Set (Draw k n)) :
    pr ρ δ {x : Draw m n | (fun i => x (e i)) ∈ E} = pr ρ δ E := by
  have h := FiniteMath.NearFair.Analytic.expect_piW_embedding
    (fun (_ : Fin m) (y : Fin n → Fin 3) => ∏ j, entry ρ δ (y j)) (fun _ => words_sum ρ δ (Fin n)) e
    (fun z => if (z : Draw k n) ∈ E then 1 else 0)
  simp only [Tikhomirov.piW, mul_ite, mul_one, mul_zero] at h
  exact h

/-- The same for columns. -/
theorem pr_cols (ρ δ : ℝ) (e : Fin k ↪ Fin n) (E : Set (Draw m k)) :
    pr ρ δ {x : Draw m n | (fun i j => x i (e j)) ∈ E} = pr ρ δ E := by
  rw [← pr_transpose ρ δ {x : Draw m n | (fun i j => x i (e j)) ∈ E}, ← pr_transpose ρ δ E]
  exact pr_rows ρ δ e {x : Draw k m | xᵀ ∈ E}

/-- Independent rows. -/
theorem pr_all_rows (ρ δ : ℝ) (J : Finset (Fin m)) (P : Fin m → (Fin n → Fin 3) → Prop) :
    pr ρ δ {x : Draw m n | ∀ i ∈ J, P i (x i)} = ∏ i ∈ J, wm ρ δ (P i) := by
  let F : Fin m → (Fin n → Fin 3) → ℝ := fun i y =>
    if i ∈ J → P i y then ∏ j, entry ρ δ (y j) else 0
  have h1 : pr ρ δ {x : Draw m n | ∀ i ∈ J, P i (x i)} = ∑ x : Fin m → Fin n → Fin 3, ∏ i, F i (x i) := by
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : ∀ i ∈ J, P i (x i)
    · rw [ite_eq_left (show x ∈ {x : Draw m n | ∀ i ∈ J, P i (x i)} from hx)]
      exact Finset.prod_congr rfl fun i _ => (ite_eq_left (hx i)).symm
    · rw [ite_eq_right (show x ∉ {x : Draw m n | ∀ i ∈ J, P i (x i)} from hx)]
      push Not at hx
      obtain ⟨i, hi, hP⟩ := hx
      refine (prod_eq_zero (mem_univ i) ?_).symm
      exact ite_eq_right fun hn => hP (hn hi)
  rw [h1, ← Fintype.prod_sum, ← prod_subset (subset_univ J)]
  · refine Finset.prod_congr rfl fun i hi => sum_congr rfl fun y _ => ?_
    exact if_congr (by simp [hi]) rfl rfl
  · intro i _ hi
    refine Eq.trans (sum_congr rfl fun y _ => ite_eq_left fun hn => absurd hn hi) ?_
    exact words_sum ρ δ (Fin n)

/-- Independent columns. -/
theorem pr_all_cols (ρ δ : ℝ) (J : Finset (Fin n)) (P : Fin n → (Fin m → Fin 3) → Prop) :
    pr ρ δ {x : Draw m n | ∀ j ∈ J, P j fun i => x i j} = ∏ j ∈ J, wm ρ δ (P j) := by
  rw [← pr_all_rows ρ δ J P, ← pr_transpose ρ δ {x : Draw m n | ∀ j ∈ J, P j fun i => x i j}]
  rfl

theorem pr_true (ρ δ : ℝ) : pr ρ δ (Set.univ : Set (Draw m n)) = 1 := by
  simpa [pr] using draw_sum ρ δ m n

theorem pr_le_one (h : IsLaw ρ δ) (E : Set (Draw m n)) : pr ρ δ E ≤ 1 :=
  (pr_mono h (Set.subset_univ E)).trans_eq (pr_true ρ δ)

theorem rowAtom_eq (ρ δ : ℝ) (v : Fin n → ℝ) (z : ℝ) :
    rowAtom ρ δ v z = wm ρ δ fun y => ∑ i, v i * letter (y i) = z := rfl

/-- The rule for adaptive choices. -/
theorem adaptive_rule (ρ δ : ℝ) (A : Set (Draw k n)) (u : Draw k n → Fin n → ℝ) :
    pr ρ δ {x : Draw (k + l) n | x.submatrix (Fin.castAdd l) id ∈ A ∧
        ∀ i, ∑ j, u (x.submatrix (Fin.castAdd l) id) j * real x (Fin.natAdd k i) j = 0} =
      ∑ w : Draw k n, if w ∈ A then
        (∏ i, ∏ j, entry ρ δ (w i j)) * rowAtom ρ δ (u w) 0 ^ l else 0 := by
  let join : Draw k n × Draw l n → Draw (k + l) n := fun q => Fin.append q.1 q.2
  have hl (q) (i : Fin k) (j : Fin n) : join q (Fin.castAdd l i) j = q.1 i j :=
    congrFun (Fin.append_left q.1 q.2 i) j
  have hr (q) (i : Fin l) (j : Fin n) : join q (Fin.natAdd k i) j = q.2 i j :=
    congrFun (Fin.append_right q.1 q.2 i) j
  have hwt (q) : wt ρ δ (join q) = wt ρ δ q.1 * wt ρ δ q.2 := by
    simp only [wt, Fin.prod_univ_add, hl, hr]
  have h1 : pr ρ δ {x : Draw (k + l) n | x.submatrix (Fin.castAdd l) id ∈ A ∧
      ∀ i, ∑ j, u (x.submatrix (Fin.castAdd l) id) j * real x (Fin.natAdd k i) j = 0} =
      ∑ q : Draw k n × Draw l n, if q.1 ∈ A ∧ ∀ i, ∑ j, u q.1 j * real q.2 i j = 0 then
        wt ρ δ q.1 * wt ρ δ q.2 else 0 := by
    rw [pr_eq_sum]
    let e : Draw k n × Draw l n ≃ Draw (k + l) n := Fin.appendEquiv k l
    refine (Fintype.sum_equiv e _ _ fun q => ?_).symm
    have h2 : (join q).submatrix (Fin.castAdd l) id = q.1 := by
      ext i j
      exact congrArg Fin.val (hl q i j)
    have h3 (i : Fin l) (j : Fin n) : real (join q) (Fin.natAdd k i) j = real q.2 i j :=
      congrArg letter (hr q i j)
    refine ite_iff ?_ fun _ => (hwt q).symm
    change _ ↔ (join q).submatrix (Fin.castAdd l) id ∈ A ∧ ∀ i, ∑ j,
      u ((join q).submatrix (Fin.castAdd l) id) j * real (join q) (Fin.natAdd k i) j = 0
    simp only [h2, h3]
  rw [h1, Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : w ∈ A
  · simp only [hw, true_and, ite_true]
    have h2 := pr_all_rows ρ δ (univ : Finset (Fin l)) fun _ (y : Fin n → Fin 3) =>
      ∑ j, u w j * letter (y j) = 0
    rw [prod_const, card_univ, Fintype.card_fin] at h2
    rw [rowAtom_eq, ← h2, pr_eq_sum, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_ite, mul_zero]
    refine ite_iff ?_ fun _ => rfl
    exact ⟨fun h i _ => h i, fun h i => h i (mem_univ i)⟩
  · simp [hw]

end FiniteMath.Verification.ExpansionReduceSteps
end
