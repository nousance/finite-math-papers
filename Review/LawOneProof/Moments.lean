module

public import Review.LawSquareProof.Uniform

/-! Corank one. A rare event measurable before adding a row receives
a square-root saving by the second moment. If a normal takes few values
on the alphabet cube, a difference of two fresh rows gives a second
test by collision. Both arguments use only the translated extra-row
bound, even when the normal is chosen after seeing the entire square. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper.SquareProof

open Matrix Finset JSS.Sparse
open scoped Classical

variable {q m n W : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι] {w : ι → ℝ}
  {A : ι → ℤ_[q]} {K : Type*} [Field K] {a : ι → K}

def TestBound (w : ι → ℝ) (A : ι → ℤ_[q]) (W n : ℕ) (B : ℝ) : Prop :=
  ∀ U : Matrix (Fin (n+1)) (Fin n) ℤ_[q],
    mass w (fun X => Sided 0 W 1 (X.map A + U)) ≤ B

def deleteFirst (X : Matrix (Fin (m+1)) (Fin n) ι) := X.submatrix Fin.succ id

@[simp] theorem deleteFirst_addRow (X : Matrix (Fin m) (Fin n) ι) (y : Fin n → ι) :
    deleteFirst (addRow y X) = X := by ext; simp [deleteFirst]

def marked (a : ι → K) (W : ℕ) (b : ι → ZMod q) (R : Matrix (Fin n) (Fin (n+1)) ι → Prop)
    (X : Matrix (Fin (n+1)) (Fin (n+1)) ι) : Prop :=
  R (deleteFirst X) ∧ n ≤ ((deleteFirst X).map a).rank ∧
    (X.map a).rank ≤ n ∧ NoShortRight W (X.map b)

theorem weighted_cs {Ω : Type} [Fintype Ω] {v : Ω → ℝ} (hv : ∀ i, 0 ≤ v i) (P : Ω → Prop) (f : Ω → ℝ) :
    (∑ i, if P i then v i * f i else 0)^2 ≤
      (∑ i, if P i then v i else 0) * ∑ i, v i * (f i)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ
    (fun i => if P i then Real.sqrt (v i) else 0) (fun i => Real.sqrt (v i) * f i)
  simpa only [ite_mul,zero_mul,← mul_assoc,Real.mul_self_sqrt (hv _),ite_pow,
    zero_pow (by decide : 2 ≠ 0),mul_pow,Real.sq_sqrt (hv _)] using h

theorem marked_bound (hw : ∀ i, 0 < w i)
    (ha : ∀ m n (M : Matrix (Fin m) (Fin n) ι),
      (M.map (fun i ↦ (A i : ℚ_[q]))).rank ≤ (M.map a).rank)
    (R : Matrix (Fin n) (Fin (n+1)) ι → Prop) {B : ℝ} (hB : TestBound w A W (n+1) B) :
    mass w (marked a W (fun i => PadicInt.toZMod (A i)) R) ^ 2 ≤ mass w R * B := by
  let P (Y : Matrix (Fin n) (Fin (n+1)) ι) (y : Fin (n+1) → ι) :=
    n ≤ (Y.map a).rank ∧ ((addRow y Y).map a).rank ≤ n ∧
      NoShortRight W ((addRow y Y).map fun i => PadicInt.toZMod (A i))
  have hmass : mass w (marked a W (fun i => PadicInt.toZMod (A i)) R) =
      ∑ Y, if R Y then weight w Y * hit w (P Y) else 0 := by
    rw [mass_addRow]
    apply sum_congr rfl
    intro Y _
    by_cases h : R Y
    · rw [ite_eq_left h]
      congr 2
      funext y
      exact propext (by simp [marked,P,h])
    · simp [marked,h,hit]
  rw [hmass]
  refine (weighted_cs (fun Y => (weight_pos hw Y).le) R _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg hw R)
  refine (two_rows hw P _ ?_).trans (hB 0)
  intro Y x y hx hy
  rw [add_zero]
  refine ⟨?_,noShort_addRow hx.2.2 y,noShort_zero _⟩
  rw [Matrix.map_map]
  exact Nat.add_le_add_right ((ha _ _ _).trans (rank_stack hx.1 hx.2.1 hy.2.1)) 1

theorem rowWeight_sum (hs : ∑ i, w i = 1) : (∑ y : Fin n → ι, rowWeight w y) = 1 := by
  unfold rowWeight
  rw [← Fintype.prod_sum (fun (_ : Fin n) (i : ι) => w i)]
  simp [hs]

/-- Collision lower bound from the number of values. -/
theorem collision {Ω : Type} [Fintype Ω] {H : Type*}
    {v : Ω → ℝ} (hs : ∑ i, v i = 1) (f : Ω → H) :
    1 ≤ (#(univ.image f) : ℝ) * ∑ i, v i * ∑ j, if f j = f i then v j else 0 := by
  let S := univ.image f
  let g (h : H) := ∑ j ∈ univ.filter (fun j => f j = h), v j
  have hg : ∑ h ∈ S, g h = 1 :=
    (sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem f hi) _).trans hs
  have he : ∑ h ∈ S, g h ^ 2 = ∑ i, v i * ∑ j, if f j = f i then v j else 0 := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := S) (g := f)
      (fun i hi => mem_image_of_mem f hi) (fun i => v i * ∑ j, if f j = f i then v j else 0)]
    apply sum_congr rfl
    intro h _
    rw [sq]
    conv_lhs => lhs; unfold g
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
    simp [g,sum_filter]
  rw [← he]
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,hg] using
    sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) g

def few (a : ι → K) (W : ℕ) (b : ι → ZMod q) (L : ℝ)
    (X : Matrix (Fin n) (Fin n) ι) : Prop :=
  NoShortRight W (X.map b) ∧ ∃ x : Fin n → K, x ≠ 0 ∧ X.map a *ᵥ x = 0 ∧
    (#(univ.image fun y : Fin n → ι => (a ∘ y) ⬝ᵥ x) : ℝ) ≤ L

def translation (A : ι → ℤ_[q]) (z : Fin n → ι) : Matrix (Fin (n+1)) (Fin n) ℤ_[q] :=
  addRow (fun i => -A (z i)) 0

theorem diff_test (φ : K →+* ℚ_[q]) (hφ : ∀ i, φ (a i) = A i)
    {X : Matrix (Fin n) (Fin n) ι}
    (hX : NoShortRight W (X.map fun i => PadicInt.toZMod (A i))) {x : Fin n → K}
    (hx : x ≠ 0) (hn : X.map a *ᵥ x = 0)
    {y z : Fin n → ι} (he : (a ∘ y) ⬝ᵥ x = (a ∘ z) ⬝ᵥ x) :
    Sided 0 W 1 ((addRow y X).map A + translation A z) := by
  let Y := (addRow y X).map A + translation A z
  refine ⟨?_,?_,noShort_zero _⟩
  · let u := φ ∘ x
    have hu : u ≠ 0 := by
      intro h
      apply hx
      funext i
      exact φ.injective ((congrFun h i).trans (map_zero φ).symm)
    have huY : Y.map (fun t : ℤ_[q] => (t : ℚ_[q])) *ᵥ u = 0 := by
      funext i
      cases i using Fin.cases with
      | zero =>
        have hz : φ (((a ∘ y) - (a ∘ z)) ⬝ᵥ x) = 0 := by rw [sub_dotProduct,he,sub_self,map_zero]
        simpa [dotProduct,mulVec,map_sum,hφ,sub_eq_add_neg,Y,u,translation,addRow] using hz
      | succ i =>
        have := congrArg φ (congrFun hn i)
        simpa [mulVec,dotProduct,map_sum,hφ,Y,u,translation,addRow] using this
    simpa only [Fintype.card_fin] using rank_lt_of_ker _ hu huY
  · intro v hv h
    apply hX v hv
    funext i
    simpa [mulVec,dotProduct,translation,addRow] using congrFun h i.succ

theorem rowWeight_nonneg (hw : ∀ i, 0 ≤ w i) (y : Fin n → ι) :
    0 ≤ rowWeight w y := prod_nonneg fun _ _ => hw _

theorem few_bound (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (φ : K →+* ℚ_[q]) (hφ : ∀ i, φ (a i) = A i) {B L : ℝ}
    (hL : 0 ≤ L) (hB : TestBound w A W n B) :
    mass w (few (n := n) a W (fun i => PadicInt.toZMod (A i)) L) ≤ L * B := by
  let D (z : Fin n → ι) (X : Matrix (Fin (n+1)) (Fin n) ι) :=
    Sided 0 W 1 (X.map A + translation A z)
  let test (X : Matrix (Fin n) (Fin n) ι) (z : Fin n → ι) := hit w (fun y => D z (addRow y X))
  have pos (X : Matrix (Fin n) (Fin n) ι) (z : Fin n → ι) : 0 ≤ test X z :=
    sum_nonneg fun _ _ => ite_nonneg (rowWeight_nonneg hw _) le_rfl
  have hcost : (∑ X, weight w X * ∑ z, rowWeight w z * test X z) ≤ B := by
    simp only [mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ z : Fin n → ι, rowWeight w z * B := by
        apply sum_le_sum
        intro z _
        have ht : mass w (D z) ≤ B := hB _
        rw [mass_addRow] at ht
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht (rowWeight_nonneg hw z))
        rw [mul_sum]
        exact sum_congr rfl fun X _ => mul_left_comm _ _ _
      _ = B := by rw [← sum_mul,rowWeight_sum hs,one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcost hL)
  rw [mass,mul_sum]
  apply sum_le_sum
  intro X _
  have hn := sum_nonneg (s := univ)
    (fun z _ => mul_nonneg (rowWeight_nonneg hw z) (pos X z))
  split
  · next h =>
      obtain ⟨hX,x,hx,hker,hcard⟩ := h
      have ht := collision (rowWeight_sum hs) (fun y : Fin n → ι => (a ∘ y) ⬝ᵥ x)
      have hl : 1 ≤ L * (∑ z, rowWeight w z * test X z) := by
        refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hcard hn))
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply sum_le_sum
        intro z _
        apply mul_le_mul_of_nonneg_left _ (rowWeight_nonneg hw z)
        unfold test hit
        apply sum_le_sum
        intro y _
        by_cases he : (a ∘ y) ⬝ᵥ x = (a ∘ z) ⬝ᵥ x
        · rw [ite_eq_left he,ite_eq_left (show D z (addRow y X) from diff_test φ hφ hX hx hker he)]
        · rw [ite_eq_right he]
          exact ite_nonneg (rowWeight_nonneg hw _) le_rfl
      rw [mul_left_comm]
      exact le_mul_of_one_le_right (weight_nonneg hw _) hl
  · exact mul_nonneg hL (mul_nonneg (weight_nonneg hw _) hn)

end JSS.Proper.SquareProof
