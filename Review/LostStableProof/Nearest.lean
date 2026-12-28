module

public import Review.LostStableProof.PartOne

@[expose] public section

/-!
# Sending a law to the nearest atoms
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace LostStable

variable {K : Type*} [TopologicalSpace K] {J : Type*} [Fintype J] {e : J → C(K, ℝ)}

omit [Fintype J] in
theorem Tame.prod {i j : ℕ} {c c' : ℝ} {F G : C(K, ℝ)} (hF : Tame e i c F) (hG : Tame e j c' G) :
    Tame e (i+j) (c*c') (F*G) := fun Λ ε h => by
  rw [mul_assoc]
  refine hF (Λ ∘ₗ LinearMap.mulRight ℝ G) (c'*ε) fun w hw => ?_
  refine hG (Λ ∘ₗ LinearMap.mulLeft ℝ (w.map e).prod) ε fun w' hw' => ?_
  have := h (w ++ w') (by rw [List.length_append]; omega)
  rw [List.map_append, List.prod_append] at this
  exact this

theorem Tame.sum {j : ℕ} {c : ℝ} {I : Type*} (s : Finset I) {F : I → C(K, ℝ)}
    (h : ∀ i, Tame e j c (F i)) : Tame e j (s.card * c) (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Tame.zero j le_rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    refine ((h a).add ih).mono le_rfl (le_of_eq ?_)
    push_cast
    ring

/-- The sum of the squares of the differences of the coordinates. -/
def square (e : J → C(K, ℝ)) (a : K) : C(K, ℝ) :=
  ∑ i, (e i + (-(e i a)) • 1) * (e i + (-(e i a)) • 1)

theorem square_apply (a y : K) : square e a y = ∑ i, (e i y - e i a)^2 := by
  simp only [square, sum_apply, mul_apply, add_apply,
    smul_apply, one_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem square_nonneg (a y : K) : 0 ≤ square e a y := by
  rw [square_apply]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

theorem square_self (a : K) : square e a a = 0 := by simp [square_apply]

theorem far_sq_le (a y : K) : far e y a ^ 2 ≤ square e a y := by
  have h : far e y a ≤ √(square e a y) := by
    refine (dist_pi_le_iff (Real.sqrt_nonneg _)).mpr fun i => ?_
    rw [Real.dist_eq]
    refine Real.abs_le_sqrt ?_
    rw [square_apply]
    exact Finset.single_le_sum (f := fun i => (e i y - e i a)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  calc _ ≤ √(square e a y)^2 := pow_le_pow_left₀ (far_nonneg _ _) h 2
    _ = _ := Real.sq_sqrt (square_nonneg _ _)

theorem square_tame (box : ∀ i x, |e i x| ≤ 1) (a : K) :
    Tame e 2 (Fintype.card J * 4) (square e a) := by
  have h (i) : Tame e 1 2 (e i + (-(e i a)) • 1) := by
    have h1 : Tame e 1 1 (e i) := by simpa using (Tame.one (e := e) 0).mul i
    refine (h1.add ((Tame.one 1).smul (-(e i a)))).mono le_rfl ?_
    rw [abs_neg]
    linarith [box i a]
  exact Tame.sum (e := e) (j := 2) (c := 4) univ fun i =>
    ((h i).prod (h i)).mono le_rfl (by norm_num)

/-- The product over a list of atoms. -/
def squares (e : J → C(K, ℝ)) (L : List K) : C(K, ℝ) := (L.map (square e)).prod

theorem squares_apply (L : List K) (y : K) : squares e L y = (L.map fun a => square e a y).prod := by
  induction L with
  | nil => simp [squares]
  | cons a L ih =>
    have : squares e (a :: L) = square e a * squares e L := by simp [squares]
    rw [this, mul_apply, ih, List.map_cons, List.prod_cons]

theorem squares_nonneg (L : List K) (y : K) : 0 ≤ squares e L y := by
  rw [squares_apply]
  refine List.prod_nonneg fun x hx => ?_
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  exact square_nonneg a y

theorem squares_zero {L : List K} {a : K} (h : a ∈ L) : squares e L a = 0 := by
  rw [squares_apply]
  exact List.prod_eq_zero (List.mem_map.mpr ⟨a, h, square_self a⟩)

theorem squares_tame (box : ∀ i x, |e i x| ≤ 1) (L : List K) :
    Tame e (2*L.length) ((Fintype.card J * 4)^L.length) (squares e L) := by
  induction L with
  | nil => simpa [squares] using Tame.one (e := e) 0
  | cons a L ih =>
    have : squares e (a :: L) = square e a * squares e L := by simp [squares]
    rw [this, List.length_cons, pow_succ', show 2*(L.length+1) = 2 + 2*L.length by ring]
    exact (square_tame box a).prod ih

/-- Twice the product of the distances is at most the product of squares. -/
theorem double_far_le (L : List K) (y : K) :
    ((L.map fun a => far e y a).prod)^2 ≤ squares e L y := by
  rw [squares_apply]
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_pow]
    exact mul_le_mul (far_sq_le a y) ih (sq_nonneg _) (square_nonneg _ _)

theorem far_continuous (a : K) : Continuous fun y => far e y a :=
  (continuous_pi fun i => (e i).continuous).dist continuous_const

/-- A measurable choice of a nearest atom. -/
theorem exists_nearest [MeasurableSpace K] [OpensMeasurableSpace K] {S : Finset K} (hS : S.Nonempty) :
    ∃ near : K → K, (∀ y, near y ∈ S) ∧ (∀ y, ∀ a ∈ S, far e y (near y) ≤ far e y a) ∧
      ∀ A : Set K, MeasurableSet (near ⁻¹' A) := by
  let k := S.card
  have k0 : 0 < k := Finset.card_pos.mpr hS
  let a : Fin k → K := fun i => (S.equivFin.symm i).1
  let good (i : Fin k) (y : K) : Prop := ∀ j, far e y (a i) ≤ far e y (a j)
  have ne (y : K) : (univ.filter fun i => good i y).Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image (univ : Finset (Fin k)) (fun i => far e y (a i))
      ⟨⟨0, k0⟩, Finset.mem_univ _⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => hi j (Finset.mem_univ _)⟩⟩
  let idx (y : K) : Fin k := (univ.filter fun i => good i y).min' (ne y)
  have hidx (y) : good (idx y) y := (Finset.mem_filter.mp (Finset.min'_mem _ (ne y))).2
  have mg (i) : MeasurableSet {y | good i y} := by
    have : {y | good i y} = ⋂ j, {y | far e y (a i) ≤ far e y (a j)} := by
      ext y; simp [good]
    rw [this]
    exact MeasurableSet.iInter fun j =>
      (isClosed_le (far_continuous _) (far_continuous _)).measurableSet
  have cell (i) : MeasurableSet (idx ⁻¹' {i}) := by
    have : idx ⁻¹' {i} = {y | good i y} ∩ ⋂ j : {j // j < i}, {y | good j.1 y}ᶜ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iInter, Set.mem_compl_iff]
      constructor
      · rintro rfl
        refine ⟨hidx y, fun j hj => ?_⟩
        exact absurd (Finset.min'_le _ j.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
          (not_le.mpr j.2)
      · rintro ⟨h1, h2⟩
        refine le_antisymm (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)) ?_
        by_contra! h
        exact h2 ⟨idx y, h⟩ (hidx y)
    rw [this]
    exact (mg i).inter (MeasurableSet.iInter fun j => (mg _).compl)
  refine ⟨fun y => a (idx y), fun y => (S.equivFin.symm _).2, fun y x hx => ?_, fun A => ?_⟩
  · have := hidx y (S.equivFin ⟨x, hx⟩)
    simpa [a] using this
  · have : (fun y => a (idx y)) ⁻¹' A = ⋃ i : {i : Fin k // a i ∈ A}, idx ⁻¹' {i.1} := by
      ext y
      simp
    rw [this]
    exact MeasurableSet.iUnion fun i => cell _

end LostStable
