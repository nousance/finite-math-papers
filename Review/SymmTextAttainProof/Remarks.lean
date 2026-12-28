module

public import Review.SymmTextAttainProof.Final
public import Review.SymmCountLevelsProof.Upper
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! # The loss in the form of the paper, and the parity remark -/

noncomputable section
namespace FiniteMath.SymmText
open Finset Matrix
open scoped Classical

/-- The error term dominates `n`. -/
theorem loss {n t : ℕ} (ht : 2 ≤ t) : (n:ℝ) ≤ 2*((n:ℝ)*t*SymmCount.omega t) := by
  have t0 : (0:ℝ) ≤ t := Nat.cast_nonneg _
  have h1 := SymmCount.inv_le_omega t0
  have h2 := SymmCount.scaleT_le (by omega : 1 ≤ t)
  have h3 := SymmCount.one_le_scaleT t0
  have h4 : 1 ≤ SymmCount.omega t * SymmCount.scaleT t := by rwa [div_le_iff₀ (by linarith)] at h1
  have ω0 : 0 ≤ SymmCount.omega t := Real.sqrt_nonneg _
  have h5 : 1 ≤ 2*(t*SymmCount.omega t) := by nlinarith
  calc (n:ℝ) = n*1 := by ring
    _ ≤ n*(2*(t*SymmCount.omega t)) := by gcongr
    _ = _ := by ring

theorem logb_lower {a N : ℕ} (ha : 2 ≤ a) {x : ℝ} (h : (a:ℝ)^x ≤ N) : 0 < N ∧ x ≤ Real.logb a N := by
  have a1 : (1:ℝ) < a := by exact_mod_cast (by omega : 1 < a)
  have N0 : (0:ℝ) < N := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) h
  exact ⟨by exact_mod_cast N0, (Real.le_logb_iff_rpow_le a1 N0).2 h⟩

theorem even_unit {m : ℕ} (hm : Even m) (Z : Matrix (Fin m) (Fin m) (ZMod 2)) (h0 : ∀ i, Z i i = 0)
    (h1 : ∀ i j, i ≠ j → Z i j = 1) : IsUnit Z := by
  have e : Z = Matrix.of (fun _ _ => 1) + 1 := by
    ext i j
    rw [Matrix.add_apply, of_apply]
    by_cases h : i = j
    · subst h; rw [h0, one_apply_eq]; decide
    · rw [h1 i j h, one_apply_ne h, add_zero]
  have s : (Matrix.of (fun _ _ => 1) : Matrix (Fin m) (Fin m) (ZMod 2)) * Matrix.of (fun _ _ => 1) = 0 := by
    ext i j
    have : (m : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff_even).2 hm
    simp [Matrix.mul_apply, this]
  refine IsUnit.of_mul_eq_one Z ?_
  rw [e, add_mul, mul_add, mul_add, s, mul_one, one_mul, mul_one, zero_add, add_comm (Matrix.of _) (1 : Matrix _ _ _),
    ← add_assoc, add_comm (Matrix.of _) (1 : Matrix _ _ _), add_assoc]
  have : (Matrix.of (fun _ _ => 1) + Matrix.of (fun _ _ => 1) : Matrix (Fin m) (Fin m) (ZMod 2)) = 0 := by
    ext i j; simp only [Matrix.add_apply, of_apply, Matrix.zero_apply]; decide
  rw [this, add_zero]

/-- Only `±1` off the diagonal and zeros on it: the rank is at least `n - 1`. -/
theorem signs_rank {K : Type} [Field K] [CharZero K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (h0 : ∀ i, M i i = 0)
    (h1 : ∀ i j, i ≠ j → M i j = 1 ∨ M i j = -1) : n - 1 ≤ M.rank := by
  obtain ⟨m, hm, m1, m2⟩ : ∃ m, Even m ∧ m ≤ n ∧ n - 1 ≤ m := by
    rcases Nat.even_or_odd' n with ⟨k, h | h⟩
    · exact ⟨n, ⟨k, by omega⟩, le_rfl, by omega⟩
    · exact ⟨2*k, even_two_mul k, by omega, by omega⟩
  let f : Fin m → Fin n := Fin.castLE m1
  have fi : Function.Injective f := Fin.castLE_injective m1
  let Z : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => if i = j then 0 else if M (f i) (f j) = 1 then 1 else -1
  have eZ : M.submatrix f f = Z.map (Int.castRingHom K) := by
    ext i j
    simp only [Z, submatrix_apply, map_apply, of_apply]
    by_cases h : i = j
    · subst h; simp [h0]
    · rcases h1 _ _ (fun e => h (fi e)) with e | e
      · simp [h, e]
      · have : (-1:K) ≠ 1 := by
          intro e; have : (2:K) = 0 := by linear_combination -e
          exact two_ne_zero this
        simp [h, e, this]
  have u : IsUnit (Z.map (Int.castRingHom (ZMod 2))) := by
    refine even_unit hm _ (fun i => by simp [Z]) fun i j h => ?_
    simp only [Z, map_apply, of_apply, h, if_false]
    split
    · simp
    · simp only [map_neg, map_one]; decide
  have d : Z.det ≠ 0 := by
    intro e
    have := (isUnit_iff_isUnit_det _).1 u
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, e, map_zero] at this
    exact not_isUnit_zero this
  have v : IsUnit (M.submatrix f f) := by
    rw [eZ, isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero]
    simpa using d
  have := rank_of_isUnit _ v
  rw [Fintype.card_fin] at this
  exact m2.trans (this ▸ rank_submatrix_le M f f)

theorem ternary_lower {n t : ℕ} (ht : 2 ≤ t) (htn : t ≤ n) :
    ((3:ℕ):ℝ)^(lead n t - 4*n) ≤ {M : Matrix (Fin n) (Fin n) ℤ | Mᵀ = -M ∧
      (∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) ∧ (M.map (Int.cast : ℤ → ℂ)).rank ≤ t}.ncard := by
  have h := (attained (K := ℂ) (a := 3) (by norm_num) ht htn (-1) (.inr rfl) (fun _ _ => {-1, 0, 1}) (fun _ => {0})
    (fun _ _ _ => ⟨by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num, by simp⟩) (by simp)).2
  refine h.trans (Nat.cast_le.2 ?_)
  have fin : {M : Matrix (Fin n) (Fin n) ℤ | Mᵀ = -M ∧
      (∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) ∧ (M.map (Int.cast : ℤ → ℂ)).rank ≤ t}.Finite := by
    refine ((Fintype.piFinset fun _ : Fin n => Fintype.piFinset fun _ : Fin n => ({-1,0,1} : Finset ℤ)).finite_toSet.subset
      fun M hM => ?_ : Set.Finite (α := Fin n → Fin n → ℤ) _)
    refine mem_coe.2 (Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => ?_)
    simpa using hM.2.1 i j
  have back : ∀ M ∈ {M ∈ Admissible (-1:ℂ) (fun _ _ : Fin n => {-1, 0, 1}) (fun _ => {0}) | M.rank ≤ t},
      ∃ Z ∈ {M : Matrix (Fin n) (Fin n) ℤ | Mᵀ = -M ∧
        (∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) ∧ (M.map (Int.cast : ℤ → ℂ)).rank ≤ t},
        Z.map (Int.cast : ℤ → ℂ) = M := by
    rintro M ⟨⟨h1, h2, h3⟩, h4⟩
    have e : ∀ i j, M j i = - M i j := fun i j => by
      have := congrFun (congrFun h1 i) j
      simpa using this
    have ex : ∀ i j, ∃ z : ℤ, (z = -1 ∨ z = 0 ∨ z = 1) ∧ (z:ℂ) = M i j := by
      intro i j
      rcases lt_trichotomy i j with h | rfl | h
      · have := h2 i j h
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h | h
        · exact ⟨-1, by simp, by simp [h]⟩
        · exact ⟨0, by simp, by simp [h]⟩
        · exact ⟨1, by simp, by simp [h]⟩
      · exact ⟨0, by simp, by have := h3 i; simp only [Finset.mem_singleton] at this; simp [this]⟩
      · have := h2 j i h
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rw [e j i]
        rcases this with h | h | h
        · exact ⟨1, by simp, by simp [h]⟩
        · exact ⟨0, by simp, by simp [h]⟩
        · exact ⟨-1, by simp, by simp [h]⟩
    choose z z1 z2 using ex
    have eM : (Matrix.of z).map (Int.cast : ℤ → ℂ) = M := by ext i j; exact z2 i j
    refine ⟨Matrix.of z, ⟨?_, z1, by rw [eM]; exact h4⟩, eM⟩
    ext i j
    have : ((z j i : ℤ) : ℂ) = ((-z i j : ℤ) : ℂ) := by rw [z2, Int.cast_neg, z2]; exact e i j
    exact_mod_cast this
  exact (Set.ncard_le_ncard (fun M hM => back M hM) (fin.image _)).trans (Set.ncard_image_le fin)

end FiniteMath.SymmText
