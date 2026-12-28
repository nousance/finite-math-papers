module

public import FiniteMath.Corank.Lift

@[expose] public section

/-! # Dyadic coordinates for the relations of a table

A table of deficiency at least k with equal column sums has k + 1 independent
relations modulo every power of two, with unit pivots, and the constant vector is
one of them. -/

noncomputable section
namespace MarginGood
open Finset Matrix
open scoped Classical

variable {m n k : ℕ}

/-- The binary table with entries in a ring. -/
def tab (R : Type*) [Zero R] [One R] (X : Fin m → Fin n → Bool) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j => if X i j then 1 else 0

lemma tab_map (R : Type*) [Ring R] (X : Fin m → Fin n → Bool) :
    (tab ℤ X).map (Int.castRingHom R) = tab R X := by
  ext i j
  cases h : X i j <;> simp [tab, h]

/-- A square table that contains X. -/
def pad (X : Fin m → Fin n → Bool) : SignRank.Square (m + n) := fun i j =>
  Fin.addCases (fun a => Fin.addCases (fun _ => false) (fun b => X a b) j) (fun _ => false) i

lemma pad_sub (F : Type*) [Field F] (X : Fin m → Fin n → Bool) :
    (SignRank.bits F (pad X)).submatrix (Fin.castAdd n) (Fin.natAdd m) = tab F X := by
  ext i j
  simp [SignRank.bits, pad, tab]

lemma pad_mul (F : Type*) [Field F] (X : Fin m → Fin n → Bool) :
    SignRank.bits F (pad X) =
      (Matrix.of fun (i : Fin (m + n)) (a : Fin m) => if i = Fin.castAdd n a then (1 : F) else 0) * tab F X *
        Matrix.of fun (b : Fin n) (j : Fin (m + n)) => if j = Fin.natAdd m b then (1 : F) else 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, SignRank.bits, pad, tab]
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · refine Fin.addCases (fun b => ?_) (fun b => ?_) j
    · simp [Fin.ext_iff]
      symm
      apply Finset.sum_eq_zero
      intro x _
      rw [ite_eq_right (by omega)]
    · simp [(Fin.castAdd_injective m n).eq_iff, (Fin.natAdd_injective n m).eq_iff]
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hx; simp [hx.symm]
      · simp
  · simp [Fin.ext_iff]
    symm
    apply Finset.sum_eq_zero
    intro x _
    have : ∀ y : Fin m, ¬ (m + (a : ℕ) = y) := fun y => by omega
    simp [this]

lemma rank_rational (X : Fin m → Fin n → Bool) : (tab ℚ X).rank ≤ (tab ℝ X).rank := by
  calc (tab ℚ X).rank ≤ (SignRank.bits ℚ (pad X)).rank := by
        rw [← pad_sub]; exact Matrix.rank_submatrix_le _ _ _
    _ ≤ (SignRank.bits ℝ (pad X)).rank := Corner.reduction_le ℚ ℝ _
    _ ≤ _ := by
        rw [pad_mul]
        exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- The differences of the columns from the first one. -/
def diff (R : Type*) [Ring R] (X : Fin m → Fin (n + 1) → Bool) : Matrix (Fin (n + 1)) (Fin m) R :=
  Matrix.of fun j i => tab R X i j - tab R X i 0

lemma diff_map (R : Type*) [Ring R] (X : Fin m → Fin (n + 1) → Bool) :
    (diff ℤ X).map (Int.castRingHom R) = diff R X := by
  ext j i
  have h1 := congrFun (congrFun (tab_map R X) i) j
  have h2 := congrFun (congrFun (tab_map R X) i) 0
  simp only [Matrix.map_apply] at h1 h2
  simp only [diff, Matrix.map_apply, Matrix.of_apply, map_sub, h1, h2]

lemma diff_mul {R : Type*} [CommRing R] (X : Fin m → Fin (n + 1) → Bool) (v : Fin m → R) (j : Fin (n + 1)) :
    (diff R X *ᵥ v) j = ∑ i, tab R X i j * v i - ∑ i, tab R X i 0 * v i := by
  simp only [Matrix.mulVec, dotProduct, diff, Matrix.of_apply, sub_mul, sum_sub_distrib]

/-- Constant positive column sums give one more relation. -/
lemma diff_rank {c : ℕ} (hc : 0 < c) (X : Fin m → Fin (n + 1) → Bool)
    (col : ∀ j, #{i | X i j = true} = c) (hk : k ≤ m) (hr : (tab ℝ X).rank ≤ m - k) :
    (diff ℚ X).rank + (k + 1) ≤ m := by
  have ones : ∀ j, ∑ i, tab ℚ X i j * 1 = c := by
    intro j
    simp only [tab, Matrix.of_apply, mul_one, sum_boole, col j]
  set A := (tab ℚ X)ᵀ with hA
  have rA : A.rank ≤ m - k := by
    rw [hA, Matrix.rank_transpose]; exact (rank_rational X).trans hr
  have mulA : ∀ v j, (A *ᵥ v) j = ∑ i, tab ℚ X i j * v i := fun v j => rfl
  have kA : k ≤ Module.finrank ℚ (LinearMap.ker A.mulVecLin) := by
    have he := A.mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi, Fintype.card_fin] at he
    omega
  have lt : LinearMap.ker A.mulVecLin < LinearMap.ker (diff ℚ X).mulVecLin := by
    refine lt_of_le_of_ne ?_ ?_
    · intro v hv
      rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
      funext j
      rw [diff_mul, ← mulA, ← mulA, hv]; simp
    · intro e
      have h1 : (fun _ => 1 : Fin m → ℚ) ∈ LinearMap.ker (diff ℚ X).mulVecLin := by
        rw [LinearMap.mem_ker, mulVecLin_apply]
        funext j
        rw [diff_mul, ones, ones]; simp
      rw [← e, LinearMap.mem_ker, mulVecLin_apply] at h1
      have := congrFun h1 0
      rw [mulA, ones] at this
      simp only [Pi.zero_apply, Nat.cast_eq_zero] at this
      omega
  have h2 := Submodule.finrank_lt_finrank_of_lt lt
  have he := (diff ℚ X).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi, Fintype.card_fin] at he
  omega

/-- Pivots over any ring in which the odd integers are units. -/
theorem odd_graph {R : Type*} [CommRing R] (odd : ∀ a : ℤ, ¬(2 : ℤ) ∣ a → IsUnit (a : R)) {n' : ℕ}
    (M : Matrix (Fin n') (Fin m) ℤ) (hk : k ≤ m) (hr : (M.map (Int.castRingHom ℚ)).rank ≤ m - k) :
    Lift.HasGraph (M.map (Int.castRingHom R)) k := by
  induction k generalizing m with
  | zero =>
    refine ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, 0, fun _ i => Fin.elim0 i, ?_⟩
    intro z
    exact Matrix.mulVec_zero _
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨p, w, hw, hp⟩ := Lift.odd_null M (by omega)
      obtain ⟨u, hu⟩ := odd (w p) hp
      have he : M.map (Int.castRingHom R) *ᵥ ((Int.castRingHom R) ∘ w) = 0 := by
        funext i
        rw [← RingHom.map_mulVec, hw, Pi.zero_apply, map_zero]
        rfl
      apply Lift.graph_step _ p ((↑u⁻¹ : R) • ((Int.castRingHom R) ∘ w))
      · simp [← hu]
      · rw [mulVec_smul, he, smul_zero]
      apply ih (M.submatrix id p.succAbove) (by omega)
      exact ((M.map (Int.castRingHom ℚ)).rank_submatrix_le id p.succAbove).trans
        (hr.trans (by omega))

/-- Coordinates for k + 1 relations that contain the constants. -/
theorem dyadic {R : Type*} [CommRing R] (odd : ∀ a : ℤ, ¬(2 : ℤ) ∣ a → IsUnit (a : R)) {c : ℕ} (hc : 0 < c) (X : Fin m → Fin (n + 1) → Bool)
    (col : ∀ j, #{i | X i j = true} = c) (hk : k ≤ m) (hr : (tab ℝ X).rank ≤ m - k) :
    ∃ (I : Fin (k + 1) ↪ Fin m) (V : (Fin (k + 1) → R) →+ (Fin m → R)),
      (∀ z i, V z (I i) = z i) ∧ (V fun _ => 1) = (fun _ => 1) ∧
      ∀ z j, ∑ i, tab (R) X i j * V z i = ∑ i, tab (R) X i 0 * V z i := by
  have dr := diff_rank hc X col hk hr
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have r2 : (((diff ℤ X).submatrix id Fin.succ).map (Int.castRingHom ℚ)).rank ≤ m - k := by
    have h1 := (diff ℚ X).rank_submatrix_le id Fin.succ
    rw [← diff_map] at h1 dr
    exact h1.trans (by omega)
  obtain ⟨I, V, hI, hV⟩ := odd_graph odd ((diff ℤ X).submatrix id Fin.succ) (by omega) r2
  have one0 : diff R X *ᵥ (fun _ => 1) = 0 := by
    funext j
    have : ∀ j, ∑ i, tab R X i j * 1 = c := by
      intro j
      simp only [tab, Matrix.of_apply, mul_one, sum_boole, col j]
    rw [diff_mul, this, this]; simp
  let W : (Fin (k + 1) → R) →+ (Fin (m + 1) → R) :=
    { toFun := fun z i => z 0 + (Fin.cons 0 (V fun a => z a.succ - z 0) : Fin (m + 1) → R) i
      map_zero' := by
        funext i
        have : (fun a : Fin k => (0 : Fin (k + 1) → R) a.succ - (0 : Fin (k + 1) → R) 0) = 0 := by
          funext a; simp
        rw [this, map_zero]
        cases i using Fin.cases <;> simp
      map_add' := by
        intro z z'
        funext i
        have : (fun a : Fin k => (z + z') a.succ - (z + z') 0) =
            (fun a => z a.succ - z 0) + fun a => z' a.succ - z' 0 := by
          funext a; simp only [Pi.add_apply]; ring
        rw [this, map_add]
        cases i using Fin.cases
        · simp
        · simp only [Pi.add_apply, Fin.cons_succ]; ring }
  have Wv : ∀ z i, W z i = z 0 + (Fin.cons 0 (V fun a => z a.succ - z 0) : Fin (m + 1) → R) i := fun _ _ => rfl
  have inj : Function.Injective (Fin.cons 0 (fun a => (I a).succ) : Fin (k + 1) → Fin (m + 1)) := by
    rw [Fin.cons_injective_iff]
    refine ⟨?_, (Fin.succ_injective _).comp I.injective⟩
    rintro ⟨a, ha⟩; exact Fin.succ_ne_zero _ ha
  refine ⟨⟨_, inj⟩, W, ?_, ?_, ?_⟩
  · intro z i
    rw [Wv]
    cases i using Fin.cases with
    | zero => simp
    | succ i => simp [hI]
  · funext i
    rw [Wv]
    have : (fun a : Fin k => ((fun _ => 1 : Fin (k + 1) → R) a.succ) - (fun _ => 1 : Fin (k + 1) → R) 0) = 0 := by
      funext a; simp
    rw [this, map_zero]
    cases i using Fin.cases <;> simp
  · intro z j
    rw [← sub_eq_zero, ← diff_mul]
    have e : W z = z 0 • (fun _ => 1 : Fin (m + 1) → R) + (Fin.cons 0 (V fun a => z a.succ - z 0) : Fin (m + 1) → R) := by
      funext i; rw [Wv]; simp
    rw [e, mulVec_add, mulVec_smul, one0, smul_zero, zero_add]
    have h := congrFun (hV fun a => z a.succ - z 0) j
    have e2 : (((diff ℤ X).submatrix id Fin.succ).map (Int.castRingHom R)) = (diff R X).submatrix id Fin.succ := by
      rw [← diff_map R X]; rfl
    rw [e2] at h
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]
    exact h

end MarginGood
