module

public import Review.SymmRectProof.Truncate

@[expose] public section

/-! # The bordered rank at a listed prime -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmRect
open Finset Module Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {s : ℕ}

/-- The differences of members of `X`, as columns. -/
def diffs (X : Finset (Fin s → ℤ)) : Matrix (Fin s) (X × X) ℤ := fun i q => q.1.1 i - q.2.1 i

theorem form_diffs (U : Matrix (Fin s) (Fin s) ℤ) (c : ℤ) (x x' y y' : Fin s → ℤ) :
    form U (x - x') (y - y') =
      (form U x y - c) - (form U x' y - c) - ((form U x y' - c) - (form U x' y' - c)) := by
  have h1 : ∀ u z z' : Fin s → ℤ, form U u (z - z') = form U u z - form U u z' :=
    fun u z z' => map_sub (formHom U u) z z'
  have h2 : ∀ u u' z : Fin s → ℤ, form U (u - u') z = form U u z - form U u' z := by
    intro u u' z
    unfold form
    rw [← sub_dotProduct]; congr 1; ext i; simp
  rw [h1, h2, h2]; ring

/-- The bordered matrix of all differences, reduced modulo `p`. -/
theorem diffs_rank (U : Matrix (Fin s) (Fin s) ℤ) (hU : U.det ≠ 0) (c : ℤ)
    (X Y : Finset (Fin s → ℤ)) (h : ∀ x ∈ X, ∀ y ∈ Y, Divisible p (form U x y - c)) :
    ∃ a : ZMod p, a ≠ 0 ∧ (fromBlocks (U.map (Int.cast : ℤ → ZMod p))
      ((diffs Y).map (Int.cast : ℤ → ZMod p)) (a • ((diffs X).map (Int.cast : ℤ → ZMod p))ᵀ)
      (0 : Matrix (X × X) (Y × Y) (ZMod p))).rank ≤ s := by
  have hD : ∀ (i : X × X) (j : Y × Y), Divisible p (form U (i.1.1 - i.2.1) (j.1.1 - j.2.1)) := by
    intro i j
    rw [form_diffs U c]
    exact ((h _ i.1.2 _ j.1.2).sub (h _ i.2.2 _ j.1.2)).sub ((h _ i.1.2 _ j.2.2).sub (h _ i.2.2 _ j.2.2))
  obtain ⟨N, M, hN, hM⟩ := clear (p := p) (fun (i : X × X) (j : Y × Y) =>
    form U (i.1.1 - i.2.1) (j.1.1 - j.2.1)) (fun i j => (hD i j).local)
  refine ⟨N, fun e => hN ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e), ?_⟩
  let Z : Matrix (Fin s ⊕ (X × X)) (Fin s ⊕ (Y × Y)) ℤ :=
    fromBlocks U (diffs Y) (N • (diffs X)ᵀ) M
  have e1 : fromBlocks (U.map (Int.cast : ℤ → ZMod p))
      ((diffs Y).map (Int.cast : ℤ → ZMod p)) ((N : ZMod p) • ((diffs X).map (Int.cast : ℤ → ZMod p))ᵀ)
      (0 : Matrix (X × X) (Y × Y) (ZMod p)) = Z.map (Int.cast : ℤ → ZMod p) := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · simp [Z]
    · simp only [Z, fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.map_apply]
      exact ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ((divisible_iff hN (hM i j)).1 (hD i j))).symm
  rw [e1]
  refine (SymmFirst.rank_reduce Z).trans ?_
  let Uq := U.map (Int.cast : ℤ → ℚ)
  have hu : IsUnit Uq.det := by rw [det_map]; exact isUnit_iff_ne_zero.2 (by exact_mod_cast hU)
  let F : Matrix (Fin s) (Y × Y) ℚ := (diffs Y).map (Int.cast : ℤ → ℚ)
  let G : Matrix (Fin s) (X × X) ℚ := (diffs X).map (Int.cast : ℤ → ℚ)
  have e2 : Z.map (Int.cast : ℤ → ℚ) =
      (fromRows Uq ((N:ℚ) • Gᵀ)) * (fromCols 1 (Uq⁻¹ * F)) := by
    rw [fromRows_mul_fromCols, Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
    ext (i | i) (j | j)
    · rfl
    · rfl
    · simp [Z, G]
    · simp only [Z, Matrix.map_apply, fromBlocks_apply₂₂, Matrix.smul_mul, Matrix.smul_apply,
        smul_eq_mul]
      rw [← hM i j]
      congr 1
  rw [e2]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))

/-- The direction of a set modulo `p`. -/
def dir (p : ℕ) (X : Finset (Fin s → ℤ)) : Submodule (ZMod p) (Fin s → ZMod p) :=
  Submodule.span (ZMod p) {v | ∃ x ∈ X, ∃ y ∈ X, v = (fun i => (x i : ZMod p)) - fun i => (y i : ZMod p)}

theorem exists_coeffs (X : Finset (Fin s → ℤ)) {m : Type} (L : Matrix (Fin s) m (ZMod p))
    (h : ∀ j, (fun i => L i j) ∈ dir p X) :
    ∃ G : Matrix (X × X) m (ZMod p), L = (diffs X).map (Int.cast : ℤ → ZMod p) * G := by
  have : ∀ j, ∃ g : X × X → ZMod p, ∑ q, g q • (fun i => ((diffs X i q : ℤ) : ZMod p)) = fun i => L i j := by
    intro j
    rw [← Submodule.mem_span_range_iff_exists_fun]
    refine Submodule.span_mono ?_ (h j)
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), by ext i; simp [diffs]⟩
  choose g hg using this
  refine ⟨fun q j => g j q, ?_⟩
  ext i j
  have := congrFun (hg j) i
  rw [Finset.sum_apply] at this
  rw [← this]
  change _ = ∑ q, ((diffs X i q : ℤ) : ZMod p) * g j q
  exact Finset.sum_congr rfl fun q _ => mul_comm _ _

/-- The bordered matrix with borders in the two directions. -/
theorem border_rank (U : Matrix (Fin s) (Fin s) ℤ) (hU : U.det ≠ 0) (c : ℤ)
    (X Y : Finset (Fin s → ℤ)) (h : ∀ x ∈ X, ∀ y ∈ Y, Divisible p (form U x y - c))
    {m k : Type} [Fintype m] [Fintype k] (L : Matrix (Fin s) m (ZMod p)) (L' : Matrix (Fin s) k (ZMod p))
    (hL : ∀ j, (fun i => L i j) ∈ dir p X) (hL' : ∀ j, (fun i => L' i j) ∈ dir p Y) :
    (fromBlocks (U.map (Int.cast : ℤ → ZMod p)) L' Lᵀ 0).rank ≤ s := by
  obtain ⟨a, ha, hr⟩ := diffs_rank (p := p) U hU c X Y h
  obtain ⟨G, rfl⟩ := exists_coeffs X L hL
  obtain ⟨G', rfl⟩ := exists_coeffs Y L' hL'
  set A := (diffs X).map (Int.cast : ℤ → ZMod p)
  set F := (diffs Y).map (Int.cast : ℤ → ZMod p)
  set Up := U.map (Int.cast : ℤ → ZMod p)
  have e : fromBlocks Up (F * G') (A * G)ᵀ (0 : Matrix m k (ZMod p)) =
      fromBlocks 1 0 0 (a⁻¹ • Gᵀ) * (fromBlocks Up F (a • Aᵀ) 0 * fromBlocks 1 0 0 G') := by
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ha, one_smul, transpose_mul, smul_zero, add_zero]
  rw [e]
  exact (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_mul_le_left _ _).trans hr)

theorem left_inverse {F : Type} [Field F] {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] (L : Matrix a b F) (h : LinearIndependent F L.col) : ∃ P : Matrix b a F, P * L = 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective L.mulVecLin
    (LinearMap.ker_eq_bot.2 (Matrix.mulVec_injective_iff.2 h))
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have := congrArg LinearMap.toMatrix' hg
  rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id, ← Matrix.toLin'_apply',
    LinearMap.toMatrix'_toLin'] at this

theorem border_lower {F : Type} [Field F] {a b c : Type} [Fintype a] [Fintype b] [Fintype c]
    [DecidableEq a] [DecidableEq b] [DecidableEq c] (U : Matrix a a F) (L : Matrix a b F)
    (L' : Matrix a c F) (h : LinearIndependent F L.col) (h' : LinearIndependent F L'.col) :
    Fintype.card b + Fintype.card c ≤ (fromBlocks U L' Lᵀ 0).rank := by
  obtain ⟨P, hP⟩ := left_inverse L h
  obtain ⟨P', hP'⟩ := left_inverse L' h'
  have e : fromBlocks (0 : Matrix b a F) (1 : Matrix b b F) P' 0 * (fromBlocks U L' Lᵀ 0 *
      fromBlocks Pᵀ 0 0 (1 : Matrix c c F)) = fromBlocks 1 0 (P' * U * Pᵀ) 1 := by
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add,
      ← transpose_mul, hP, hP', transpose_one, Matrix.mul_assoc]
  have hr : (fromBlocks (1 : Matrix b b F) 0 (P' * U * Pᵀ) (1 : Matrix c c F)).rank =
      Fintype.card b + Fintype.card c := by
    rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (by rw [det_fromBlocks_zero₁₂]; simp)),
      Fintype.card_sum]
  rw [← hr, ← e]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)

/-- The two directions have dimensions of sum at most `s`. -/
theorem dir_sum (U : Matrix (Fin s) (Fin s) ℤ) (hU : U.det ≠ 0) (c : ℤ)
    (X Y : Finset (Fin s → ℤ)) (h : ∀ x ∈ X, ∀ y ∈ Y, Divisible p (form U x y - c)) :
    finrank (ZMod p) (dir p X) + finrank (ZMod p) (dir p Y) ≤ s := by
  let b := finBasis (ZMod p) (dir p X)
  let b' := finBasis (ZMod p) (dir p Y)
  let L : Matrix (Fin s) (Fin (finrank (ZMod p) (dir p X))) (ZMod p) := Matrix.of fun i j => (b j).1 i
  let L' : Matrix (Fin s) (Fin (finrank (ZMod p) (dir p Y))) (ZMod p) := Matrix.of fun i j => (b' j).1 i
  have h1 := border_rank U hU c X Y h L L' (fun j => (b j).2) (fun j => (b' j).2)
  have li : LinearIndependent (ZMod p) L.col :=
    b.linearIndependent.map' (dir p X).subtype (Submodule.ker_subtype _)
  have li' : LinearIndependent (ZMod p) L'.col :=
    b'.linearIndependent.map' (dir p Y).subtype (Submodule.ker_subtype _)
  have := (border_lower (U.map (Int.cast : ℤ → ZMod p)) L L' li li').trans h1
  rwa [Fintype.card_fin, Fintype.card_fin] at this

theorem rank_add {F : Type} [Field F] {a b : Type} [Fintype a] [Fintype b] (A B : Matrix a b F) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, ← finrank_range_mulVecLin,
    Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- Each further column of a border raises the rank by at most one. -/
theorem border_extend {F : Type} [Field F] {a b c b' c' : Type} [Fintype a] [Fintype b] [Fintype c]
    [Fintype b'] [Fintype c'] [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq b']
    [DecidableEq c'] (U : Matrix a a F) (L : Matrix a b F) (L' : Matrix a c F) (V : Matrix a b' F)
    (V' : Matrix a c' F) (r : ℕ) (h : (fromBlocks U (fromCols L' (0 : Matrix a c' F))
      (fromCols L (0 : Matrix a b' F))ᵀ 0).rank ≤ r) :
    (fromBlocks U (fromCols L' V') (fromCols L V)ᵀ 0).rank ≤ r + Fintype.card b' + Fintype.card c' := by
  let R : Matrix (a ⊕ (b ⊕ b')) (a ⊕ (c ⊕ c')) F :=
    (fromRows (0 : Matrix a b' F) (fromRows (0 : Matrix b b' F) 1)) * (fromCols Vᵀ 0)
  let C : Matrix (a ⊕ (b ⊕ b')) (a ⊕ (c ⊕ c')) F :=
    (fromRows V' 0) * (fromCols (0 : Matrix c' a F) (fromCols (0 : Matrix c' c F) 1))
  have e : fromBlocks U (fromCols L' V') (fromCols L V)ᵀ 0 =
      fromBlocks U (fromCols L' (0 : Matrix a c' F)) (fromCols L (0 : Matrix a b' F))ᵀ 0 + R + C := by
    ext (i | i | i) (j | j | j) <;> simp [R, C, Matrix.mul_apply, Matrix.one_apply]
  rw [e]
  refine (rank_add _ _).trans (add_le_add ((rank_add _ _).trans (add_le_add h ?_)) ?_)
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

end FiniteMath.SymmRect
