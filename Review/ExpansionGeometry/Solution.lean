module

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic

public import Review.NearFair.Compressible.SmallBall
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Tactic

@[expose] public section

/-!
# Affine maps on the sign cube

A real affine map that sends strictly more than half the sign cube
back to signs has a totally unimodular linear part. No dimension bound
or rank assumption is imposed on the map.
-/

noncomputable section
namespace FiniteMath.Review.ExpansionGeometry
open Finset Matrix Function
open scoped Classical

variable {d m k : ℕ}

def sign (b : Bool) : ℝ := if b then 1 else -1

def output (A : Matrix (Fin d) (Fin m) ℝ) (t : Fin d → ℝ)
    (x : Fin m → Bool) : Fin d → ℝ :=
  (A *ᵥ (fun i => sign (x i))) + t

def accepted (A : Matrix (Fin d) (Fin m) ℝ) (t : Fin d → ℝ) : Finset (Fin m → Bool) :=
  univ.filter (fun x => ∀ i, output A t x i = 1 ∨ output A t x i = -1)

/-- Changing one sign permutes the cube. -/
def switchAt (i : Fin m) (x : Fin m → Bool) : Fin m → Bool :=
  fun j => if j = i then !(x j) else x j

theorem switch_injective (i : Fin m) : Injective (switchAt i) := by
  have hi : Involutive (switchAt i) := by
    intro x
    funext j
    by_cases h : j = i <;> simp [switchAt, h]
  exact hi.injective

/-- Every coordinate occurs as an oriented edge in a strict majority. -/
theorem edge {S : Finset (Fin m → Bool)} (hS : 2 ^ m < 2 * S.card) (j : Fin m) :
    ∃ x ∈ S, ∃ y ∈ S, x j = true ∧ y j = false ∧ ∀ i, i ≠ j → x i = y i := by
  classical
  have h : ¬ Disjoint S (S.image (switchAt j)) := by
    intro hd
    have hc := card_le_univ (S ∪ S.image (switchAt j))
    rw [card_union_of_disjoint hd, card_image_of_injective _ (switch_injective j),
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hc
    omega
  obtain ⟨x, hx, hy⟩ := not_disjoint_iff.mp h
  obtain ⟨y, hy', rfl⟩ := mem_image.mp hy
  cases hj : y j with
  | false =>
    exact ⟨_, hx, _, hy', by simp [switchAt, hj], hj, fun i hi => by simp [switchAt, hi]⟩
  | true =>
    exact ⟨_, hy', _, hx, hj, by simp [switchAt, hj], fun i hi => by simp [switchAt, hi]⟩

variable (A : Matrix (Fin d) (Fin m) ℝ) (t : Fin d → ℝ)
  (f : Fin k → Fin d) (g : Fin k → Fin m)

theorem signs_of_mem {x : Fin m → Bool} (hx : x ∈ accepted A t) (i : Fin d) :
    output A t x i = 1 ∨ output A t x i = -1 := (mem_filter.mp hx).2 i

/-- Restrict a difference to the coordinates where its support lies. -/
theorem diff_eq {x y : Fin m → Bool} (hg : Injective g)
    (h : ∀ j, j ∉ Set.range g → x j = y j) (i : Fin k) :
    output A t x (f i) - output A t y (f i) =
      ((A.submatrix f g) *ᵥ fun j => sign (x (g j)) - sign (y (g j))) i := by
  simp only [output, Pi.add_apply, add_sub_add_right_eq_sub, mulVec, dotProduct,
    submatrix_apply, ← sum_sub_distrib, ← mul_sub]
  symm
  apply Fintype.sum_of_injective g hg
  · intro j hj
    simp [h j hj]
  · intro j
    rfl

theorem entry_int (hA : 2 ^ m < 2 * (accepted A t).card) (i : Fin d) (j : Fin m) :
    ∃ z : ℤ, (z : ℝ) = A i j := by
  obtain ⟨x, hx, y, hy, hxj, hyj, hxy⟩ := edge hA j
  have hd : output A t x i - output A t y i = 2 * A i j := by
    simp only [output, Pi.add_apply, add_sub_add_right_eq_sub, mulVec, dotProduct, ← sum_sub_distrib]
    rw [sum_eq_single j]
    · simp [sign, hxj, hyj]
      ring
    · intro b _ hb
      rw [hxy b hb, sub_self]
    · simp
  rcases signs_of_mem A t hx i with h | h <;> rcases signs_of_mem A t hy i with l | l
  · exact ⟨0, by norm_num; linarith⟩
  · exact ⟨1, by norm_num; linarith⟩
  · exact ⟨-1, by norm_num; linarith⟩
  · exact ⟨0, by norm_num; linarith⟩

/-- Replace the entries at the selected columns by the selected output signs. -/
def encode (x : Fin m → Bool) (j : Fin m) : Bool :=
  if hj : j ∈ Set.range g then decide (output A t x (f hj.choose) = 1) else x j

theorem encode_mem (hg : Injective g) {x : Fin m → Bool} (hx : x ∈ accepted A t)
    (i : Fin k) : sign (encode A t f g x (g i)) = output A t x (f i) := by
  have h : g i ∈ Set.range g := ⟨i, rfl⟩
  rw [encode, dite_eq_left h, hg h.choose_spec]
  rcases signs_of_mem A t hx (f i) with he | he <;> norm_num [sign, he]

theorem encode_outside {j : Fin m} (hj : j ∉ Set.range g) (x : Fin m → Bool) :
    encode A t f g x j = x j := by simp [encode, hj]

theorem sign_injective : Injective sign := by
  intro x y h
  cases x <;> cases y <;> norm_num [sign] at *

theorem encode_injOn (hg : Injective g) (hd : (A.submatrix f g).det ≠ 0) :
    Set.InjOn (encode A t f g) (accepted A t) := by
  intro x hx y hy he
  have hxy : ∀ j, j ∉ Set.range g → x j = y j := by
    intro j hj
    rw [← encode_outside A t f g hj x, ← encode_outside A t f g hj y, he]
  have hk : (A.submatrix f g) *ᵥ (fun i => sign (x (g i)) - sign (y (g i))) = 0 := by
    funext i
    rw [← diff_eq A t f g hg hxy, ← encode_mem A t f g hg hx,
      ← encode_mem A t f g hg hy, he, sub_self, Pi.zero_apply]
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hd hk
  funext j
  by_cases hj : j ∈ Set.range g
  · obtain ⟨i, rfl⟩ := hj
    exact sign_injective (sub_eq_zero.mp (congrFun hz i))
  exact hxy j hj

def halfGap (a b : Bool) : ℤ := (if a then 1 else 0) - (if b then 1 else 0)

theorem cast_halfGap (a b : Bool) : (halfGap a b : ℝ) = (1 / 2 : ℝ) * (sign a - sign b) := by
  cases a <;> cases b <;> norm_num [halfGap, sign]

/-- In an invertible selection of rows and columns, every coordinate vector
has an integral preimage. Recode the cube, then pull its edges back. -/
theorem integral_preimage (hA : 2 ^ m < 2 * (accepted A t).card) (hg : Injective g)
    (hd : (A.submatrix f g).det ≠ 0) (j : Fin k) :
    ∃ v : Fin k → ℤ, ∀ i : Fin k,
      ((A.submatrix f g) *ᵥ (fun l => (v l : ℝ))) i =
        (1 : Matrix (Fin k) (Fin k) ℝ) i j := by
  have h : 2 ^ m < 2 * ((accepted A t).image (encode A t f g)).card := by
    rw [card_image_of_injOn (encode_injOn A t f g hg hd)]
    exact hA
  obtain ⟨u, hu, v, hv, huj, hvj, huv⟩ := edge h (g j)
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
  have hxy : ∀ l, l ∉ Set.range g → x l = y l := by
    intro l hl
    rw [← encode_outside A t f g hl x, ← encode_outside A t f g hl y]
    exact huv l (fun e => hl ⟨j, e.symm⟩)
  refine ⟨fun l => halfGap (x (g l)) (y (g l)), fun i => ?_⟩
  have he : (fun l => (halfGap (x (g l)) (y (g l)) : ℝ)) =
      (1 / 2 : ℝ) • (fun l => sign (x (g l)) - sign (y (g l))) := by
    funext l
    exact cast_halfGap _ _
  rw [he, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← diff_eq A t f g hg hxy,
    ← encode_mem A t f g hg hx, ← encode_mem A t f g hg hy, Matrix.one_apply]
  by_cases hij : i = j
  · subst i
    norm_num [huj, hvj, sign]
  · rw [huv (g i) (fun h' => hij (hg h'))]
    simp [hij]

theorem det_integral (B : Matrix (Fin k) (Fin k) ℝ)
    (hb : ∀ i j, ∃ a : ℤ, (a : ℝ) = B i j) : ∃ z : ℤ, (z : ℝ) = B.det := by
  choose a ha using hb
  let D : Matrix (Fin k) (Fin k) ℤ := Matrix.of a
  have hD : (Int.castRingHom ℝ).mapMatrix D = B := by
    ext i j
    exact ha i j
  exact ⟨D.det, (RingHom.map_det (Int.castRingHom ℝ) D).trans (congrArg Matrix.det hD)⟩

theorem good_minor (hA : 2 ^ m < 2 * (accepted A t).card) (hg : Injective g) :
    (A.submatrix f g).det ∈ Set.range SignType.cast := by
  let B := A.submatrix f g
  by_cases h : B.det = 0
  · exact ⟨0, by rw [SignType.coe_zero]; exact h.symm⟩
  choose v hv using integral_preimage A t f g hA hg h
  let D : Matrix (Fin k) (Fin k) ℝ := fun i j => v j i
  have hD : B * D = 1 := by
    ext i j
    exact hv j i
  obtain ⟨a, ha⟩ := det_integral B (fun i j => entry_int A t hA (f i) (g j))
  obtain ⟨b, hb⟩ := det_integral D (fun i j => ⟨v j i, rfl⟩)
  have hab : a * b = 1 := by
    have he : (a : ℝ) * b = 1 := by rw [ha, hb, ← det_mul, hD, det_one]
    exact_mod_cast he
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hab with h1 | h1
  · refine ⟨1, ?_⟩
    rw [← ha, h1]
    simp
  · refine ⟨-1, ?_⟩
    rw [← ha, h1]
    simp

open Tikhomirov _root_.NearFair.TailSmallBall

/-- A single extra sign turns membership in a pair of values into one atom. -/
def adjoin (i : Fin d) (x : Fin m → Bool) : Option (Fin m) → Bool
  | none => decide (output A t x i = 1)
  | some j => x j

def weights (i : Fin d) : Option (Fin m) → ℝ
  | none => -1
  | some j => A i j

theorem adjoin_injective (i : Fin d) : Injective (adjoin A t i) := by
  intro x y h
  funext j
  exact congrFun h (some j)

theorem adjoin_eq (i : Fin d) {x : Fin m → Bool} (h : x ∈ accepted A t) :
    signSum (weights A i) (adjoin A t i x) = -t i := by
  have hd : sign (adjoin A t i x none) = output A t x i := by
    rcases signs_of_mem A t h i with he | he <;> norm_num [adjoin, sign, he]
  have he : signSum (weights A i) (adjoin A t i x) =
      -sign (adjoin A t i x none) + (A *ᵥ (fun j => sign (x j))) i := by
    rw [signSum, Fintype.sum_option]
    simp only [weights, adjoin, sign, mul_neg, mul_one, mulVec, dotProduct]
    congr 1
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [he, hd, output, Pi.add_apply]
  ring

theorem fair_weight {ι : Type} [Fintype ι] [DecidableEq ι] (E : (ι → Bool) → Prop) :
    prob (bernVec (1 / 2) ι) E =
      (((univ : Finset (ι → Bool)).filter E).card : ℝ) / (2 : ℝ) ^ Fintype.card ι := by
  classical
  have hw (x : ι → Bool) : bernVec (1 / 2) ι x = (1 / 2 : ℝ) ^ Fintype.card ι := by
    unfold bernVec piW
    rw [← card_univ, ← prod_const]
    apply prod_congr rfl
    intro i _
    cases x i <;> norm_num [bern]
  rw [prob_eq_sum_filter]
  simp_rw [hw]
  simp [div_eq_mul_inv, inv_pow]

theorem nine_exclusion (i : Fin d) (h : 2 ^ m < 2 * (accepted A t).card)
    (S : Finset (Option (Fin m))) (hs : S.card = 9)
    (hw : ∀ j ∈ S, 0 < |weights A i j|) : False := by
  let E := fun x => signSum (weights A i) x = -t i
  have hlaw := isLaw_bernVec (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) (Option (Fin m))
  have h₁ : prob (bernVec (1 / 2) (Option (Fin m))) E ≤
      signLevy (1 / 2) (weights A i) 0 :=
    prob_eq_le_levy hlaw.nonneg _ le_rfl _
  have h₂ := _root_.NearFair.Compressible.signLevy_le_choose
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2) (by norm_num) (weights A i) S
    (card_pos.mp (by omega)) hw
  have h₃ : ((accepted A t).image (adjoin A t i)) ⊆ univ.filter E := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_univ _, adjoin_eq A t i hx⟩
  have hc := card_le_card h₃
  rw [card_image_of_injective _ (adjoin_injective A t i)] at hc
  have hx : (1 / 4 : ℝ) < prob (bernVec (1 / 2) (Option (Fin m))) E := by
    rw [fair_weight, Fintype.card_option, Fintype.card_fin, pow_succ]
    have hc' : (2 : ℝ) ^ m < 2 * ((univ.filter E).card : ℝ) := by
      exact_mod_cast (show 2 ^ m < 2 * (univ.filter E).card by omega)
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hnum : (S.card.choose (S.card / 2) : ℝ) * (1 / 2 : ℝ) ^ S.card ≤ 1 / 4 := by
    rw [hs, show Nat.choose 9 (9 / 2) = 126 by decide]
    norm_num
  exact hx.not_ge (h₁.trans (h₂.trans hnum))

/-- A strict majority of successful cube inputs forces total unimodularity. -/
theorem majority_unimodular (A : Matrix (Fin d) (Fin m) ℝ) (t : Fin d → ℝ)
    (h : 2 ^ m < 2 * (accepted A t).card) : A.IsTotallyUnimodular := by
  intro k f g _ hg
  exact good_minor A t f g h hg

/-- Apply this to the full set of normalized pivot equations. -/
theorem normalized_unimodular (A : Matrix (Fin d) (Fin m) ℝ)
    (h : 2 ^ m < 2 * (accepted A 0).card) :
    (Matrix.fromCols (1 : Matrix (Fin d) (Fin d) ℝ) A).IsTotallyUnimodular := by
  exact (Matrix.one_fromCols_isTotallyUnimodular_iff A).mpr (majority_unimodular A 0 h)

/-- Each output coordinate depends on at most seven free signs. -/
theorem row_support (A : Matrix (Fin d) (Fin m) ℝ) (t : Fin d → ℝ)
    (h : 2 ^ m < 2 * (accepted A t).card) (i : Fin d) :
    (univ.filter fun j => A i j ≠ 0).card ≤ 7 := by
  by_contra! hc
  obtain ⟨U, hU, hu⟩ := exists_subset_card_eq (show 8 ≤
    (univ.filter fun j => A i j ≠ 0).card by omega)
  apply nine_exclusion A t i h (insert none (U.image some))
  · rw [card_insert_of_notMem (by simp), card_image_of_injective _ (Option.some_injective (Fin m)), hu]
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · norm_num [weights]
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
    exact abs_pos.mpr (mem_filter.mp (hU hj)).2

/-- Even a linear map can fail the conclusion at exactly half of the cube. -/
theorem half_counterexample :
    ∃ A : Matrix (Fin 1) (Fin 2) ℝ,
      2 * (accepted A 0).card = 2 ^ 2 ∧ ¬ A.IsTotallyUnimodular := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := fun _ _ => 1 / 2
  have he : accepted A 0 = ({(fun _ => true), (fun _ => false)} :
      Finset (Fin 2 → Bool)) := by
    ext x
    simp only [accepted, mem_filter, mem_univ, true_and, Fin.forall_fin_one, output,
      Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct, A, Fin.sum_univ_two,
      mem_insert, mem_singleton, funext_iff, Fin.forall_fin_two]
    cases h : x 0 <;> cases h' : x 1 <;> norm_num [sign, h, h']
  refine ⟨A, ?_, ?_⟩
  · rw [he, card_insert_of_notMem, card_singleton]
    · decide
    · simp only [mem_singleton]
      intro h
      exact (by decide : true ≠ false) (congrFun h 0)
  · intro h
    obtain ⟨s, hs⟩ := h.apply 0 0
    cases s <;> norm_num [A] at hs

#print axioms majority_unimodular
#print axioms normalized_unimodular
#print axioms row_support
#print axioms half_counterexample
end FiniteMath.Review.ExpansionGeometry
end
