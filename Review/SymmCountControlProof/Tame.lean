module

public import Review.SymmCountRectangleProof.Rational
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

@[expose] public section

/-! # Controlled matrices

A matrix is tame if it is a Schur complement `V - R N⁻¹ C` of a small matrix of bounded
integers. Products, inverses and restrictions stay tame, and every minor of a tame matrix is
a quotient of two bounded integer determinants. This replaces the Cauchy-Binet calculus. -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset Matrix
open scoped Classical

variable {X Y W : Type}

theorem det_tri [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [DecidableEq (X ⊕ Y)] (A : Matrix X X ℚ) (B : Matrix X Y ℚ) (D : Matrix Y Y ℚ) :
    (fromBlocks A B 0 D).det = A.det * D.det := by
  have := Matrix.det_fromBlocks_zero₂₁ A B D
  convert this

theorem det_schur [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [DecidableEq (X ⊕ Y)] (N : Matrix X X ℚ) (C : Matrix X Y ℚ) (R : Matrix Y X ℚ)
    (V : Matrix Y Y ℚ) (S : Matrix X Y ℚ) (h : N.det ≠ 0) (hS : N * S = C) :
    (fromBlocks N C R V).det = N.det * (V - R * S).det := by
  let _ := N.invertibleOfIsUnitDet (isUnit_iff_ne_zero.2 h)
  have := Matrix.det_fromBlocks₁₁ N C R V
  rw [Matrix.mul_assoc, show ⅟N * C = S by
    rw [← hS, ← Matrix.mul_assoc, invOf_mul_self, Matrix.one_mul]] at this
  convert this

/-- Integer entries of size at most `B`. -/
def IntB (B : ℕ) (V : Matrix X Y ℚ) : Prop := ∀ i j, ∃ z : ℤ, V i j = z ∧ |z| ≤ B

theorem IntB.mono {B B' : ℕ} {V : Matrix X Y ℚ} (h : IntB B V) (hB : B ≤ B') : IntB B' V :=
  fun i j => by obtain ⟨z, h1, h2⟩ := h i j; exact ⟨z, h1, h2.trans (by exact_mod_cast hB)⟩

theorem IntB.zero (B : ℕ) : IntB B (0 : Matrix X Y ℚ) := fun _ _ => ⟨0, by simp, by simp⟩

theorem IntB.neg {B : ℕ} {V : Matrix X Y ℚ} (h : IntB B V) : IntB B (-V) := fun i j => by
  obtain ⟨z, h1, h2⟩ := h i j; exact ⟨-z, by simp [h1], by rwa [abs_neg]⟩

theorem IntB.one [DecidableEq X] {B : ℕ} (hB : 1 ≤ B) : IntB B (1 : Matrix X X ℚ) := fun i j => by
  by_cases h : i = j
  · subst h; exact ⟨1, by rw [Matrix.one_apply_eq]; simp, by simpa using hB⟩
  · exact ⟨0, by simp [Matrix.one_apply_ne h], by simp⟩

theorem IntB.bool {B : ℕ} (hB : 1 ≤ B) (f : X → Y → Prop) [∀ i j, Decidable (f i j)] :
    IntB B (Matrix.of fun i j => if f i j then (1:ℚ) else 0) := fun i j => by
  by_cases h : f i j
  · exact ⟨1, by simp [h], by simpa using hB⟩
  · exact ⟨0, by simp [h], by simp⟩

theorem IntB.blocks {X' Y' : Type} {B : ℕ} {a : Matrix X Y ℚ} {b : Matrix X Y' ℚ} {c : Matrix X' Y ℚ}
    {d : Matrix X' Y' ℚ} (ha : IntB B a) (hb : IntB B b) (hc : IntB B c) (hd : IntB B d) :
    IntB B (fromBlocks a b c d) := by
  rintro (i | i) (j | j)
  · exact ha i j
  · exact hb i j
  · exact hc i j
  · exact hd i j

/-- A Schur complement of a bounded integer matrix with at most `m` rows. -/
def Tame (B m : ℕ) (F : Matrix X Y ℚ) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (N : Matrix Z Z ℚ) (R : Matrix X Z ℚ) (C : Matrix Z Y ℚ)
    (V : Matrix X Y ℚ) (S : Matrix Z Y ℚ), Fintype.card Z ≤ m ∧ IntB B N ∧ IntB B R ∧ IntB B C ∧
    IntB B V ∧ (∀ _ : DecidableEq Z, N.det ≠ 0) ∧ N * S = C ∧ F = V - R * S

theorem Tame.mono {B B' m m' : ℕ} {F : Matrix X Y ℚ} (h : Tame B m F) (hB : B ≤ B') (hm : m ≤ m') :
    Tame B' m' F := by
  obtain ⟨Z, i, N, R, C, V, S, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨Z, i, N, R, C, V, S, h1.trans hm, h2.mono hB, h3.mono hB, h4.mono hB, h5.mono hB, h6⟩

theorem IntB.tame {B : ℕ} {V : Matrix X Y ℚ} (h : IntB B V) : Tame B 0 V :=
  ⟨Empty, inferInstance, 0, 0, 0, V, 0, by simp, IntB.zero _, IntB.zero _, IntB.zero _, h,
    fun _ => by simp, by simp, by simp⟩

theorem Tame.submatrix {X' Y' : Type} {B m : ℕ} {F : Matrix X Y ℚ} (h : Tame B m F) (f : X' → X)
    (g : Y' → Y) : Tame B m (F.submatrix f g) := by
  obtain ⟨Z, i, N, R, C, V, S, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := h
  refine ⟨Z, i, N, R.submatrix f id, C.submatrix id g, V.submatrix f g, S.submatrix id g, h1, h2,
    fun _ _ => h3 _ _, fun _ _ => h4 _ _, fun _ _ => h5 _ _, h6, ?_, ?_⟩
  · rw [← h7]; rfl
  · rfl

theorem Tame.mul [Fintype Y] {B m m' : ℕ} (hB : 1 ≤ B) {F : Matrix X Y ℚ} {G : Matrix Y W ℚ}
    (h : Tame B m F) (h' : Tame B m' G) : Tame B (m + (Fintype.card Y + m')) (F * G) := by
  obtain ⟨Z, i, N, R, C, V, S, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := h
  obtain ⟨Z', i', N', R', C', V', S', h1', h2', h3', h4', h5', h6', h7', rfl⟩ := h'
  refine ⟨Z ⊕ (Y ⊕ Z'), inferInstance, fromBlocks N (fromCols (-C) 0) 0 (fromBlocks 1 R' 0 N'),
    fromCols R (fromCols (-V) 0), fromRows 0 (fromRows V' C'), 0,
    fromRows (S * (V' - R' * S')) (fromRows (V' - R' * S') S'), ?_, ?_, ?_, ?_, IntB.zero _, ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum]; omega
  · refine h2.blocks ?_ (IntB.zero _) ((IntB.one hB).blocks h3' (IntB.zero _) h2')
    rintro i (j | j)
    · exact h4.neg i j
    · exact IntB.zero B (X := Z) (Y := Z') i j
  · rintro i (j | j | j)
    · exact h3 i j
    · exact h5.neg i j
    · exact IntB.zero B (X := X) (Y := Z') i j
  · rintro (i | i | i) j
    · exact IntB.zero B (X := Z) (Y := W) i j
    · exact h5' i j
    · exact h4' i j
  · intro _
    rw [det_tri, det_tri, det_one, one_mul]
    exact mul_ne_zero (h6 _) (h6' _)
  · rw [fromBlocks_mul_fromRows, fromBlocks_mul_fromRows, fromCols_mul_fromRows, ← Matrix.mul_assoc, h7]
    simp [h7']
  · rw [fromCols_mul_fromRows, fromCols_mul_fromRows, ← Matrix.mul_assoc, Matrix.sub_mul V]
    simp [sub_eq_add_neg]

theorem Tame.inv [Fintype Y] [DecidableEq Y] {B m : ℕ} (hB : 1 ≤ B) {F G : Matrix Y Y ℚ} (h : Tame B m F)
    (hG : F * G = 1) : Tame B (m + Fintype.card Y) G := by
  obtain ⟨Z, i, N, R, C, V, S, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := h
  refine ⟨Z ⊕ Y, inferInstance, fromBlocks N C R V, fromCols 0 (-1), fromRows 0 1, 0,
    fromRows (-(S * G)) G, ?_, h2.blocks h4 h3 h5, ?_, ?_, IntB.zero _, ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum]; omega
  · rintro i (j | j)
    · exact IntB.zero B (X := Y) (Y := Z) i j
    · exact (IntB.one hB).neg i j
  · rintro (i | i) j
    · exact IntB.zero B (X := Z) (Y := Y) i j
    · exact IntB.one hB i j
  · intro _
    rw [det_schur N C R V S (h6 _) h7]
    refine mul_ne_zero (h6 _) ?_
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ hG)).ne_zero
  · rw [fromBlocks_mul_fromRows]
    congr 1
    · rw [Matrix.mul_neg, ← Matrix.mul_assoc, h7]; simp
    · rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← hG, Matrix.sub_mul]; abel
  · rw [fromCols_mul_fromRows]; simp

theorem Tame.inv_of_equiv {Y' : Type} [Fintype Y] [Fintype Y'] [DecidableEq Y] [DecidableEq Y']
    {B m : ℕ} (hB : 1 ≤ B) {F : Matrix Y' Y ℚ} {G : Matrix Y Y' ℚ} (h : Tame B m F)
    (h1 : F * G = 1) (h2 : G * F = 1) : Tame B (m + Fintype.card Y) G := by
  let e : Y' ≃ Y := Fintype.equivOfCardEq (Matrix.square_of_invertible F G h1 h2)
  have h3 : F.submatrix e.symm id * G.submatrix id e.symm = 1 := by
    have : F.submatrix e.symm id * G.submatrix id e.symm = (F * G).submatrix e.symm e.symm := by
      ext i j; simp [Matrix.mul_apply]
    rw [this, h1]
    ext i j; simp [Matrix.one_apply]
  exact ((h.submatrix e.symm id).inv hB h3).submatrix id e |>.mono le_rfl le_rfl |> fun t => by
    convert t; ext i j; simp

theorem Tame.transpose {B m : ℕ} {F : Matrix X Y ℚ} (h : Tame B m F) : Tame B m Fᵀ := by
  obtain ⟨Z, i, N, R, C, V, S, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := h
  have hu : IsUnit N.det := isUnit_iff_ne_zero.2 (h6 _)
  have hS : S = N⁻¹ * C := by rw [← h7, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]
  refine ⟨Z, i, Nᵀ, Cᵀ, Rᵀ, Vᵀ, (N⁻¹)ᵀ * Rᵀ, h1, fun i j => h2 j i, fun i j => h4 j i,
    fun i j => h3 j i, fun i j => h5 j i, fun _ => by rw [det_transpose]; exact h6 _, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← transpose_mul, nonsing_inv_mul _ hu, transpose_one, Matrix.one_mul]
  · rw [hS, transpose_sub, transpose_mul, transpose_mul, Matrix.mul_assoc]

theorem det_int [Fintype X] [DecidableEq X] {B : ℕ} (hB : 1 ≤ B) {V : Matrix X X ℚ} (h : IntB B V) (n : ℕ)
    (hn : Fintype.card X ≤ n) : ∃ z : ℤ, V.det = z ∧ (|z| : ℝ) ≤ (n.factorial * B^n : ℕ) := by
  choose V' h1 h2 using h
  let M : Matrix X X ℤ := Matrix.of V'
  have e : V = M.map (Int.castRingHom ℚ) := by ext i j; exact h1 i j
  refine ⟨M.det, by rw [e, Int.cast_det]; rfl, ?_⟩
  have := Matrix.det_le (A := M) (abv := AbsoluteValue.abs) (x := (B:ℤ)) h2
  rw [AbsoluteValue.abs_apply, nsmul_eq_mul] at this
  have h3 : ((Fintype.card X).factorial : ℤ) * (B:ℤ)^(Fintype.card X) ≤ (n.factorial * B^n : ℕ) := by
    push_cast
    have : (1:ℤ) ≤ B := by exact_mod_cast hB
    gcongr
  exact_mod_cast this.trans h3

theorem height_div {q : ℚ} {a b : ℤ} {t : ℝ} (hb : b ≠ 0) (h : q * b = a) (ha' : (|a| : ℝ) ≤ t)
    (hb' : (|b| : ℝ) ≤ t) : height q ≤ t := by
  have hq : q = a / b := by rw [eq_div_iff (by exact_mod_cast hb), h]
  refine max_le ?_ ?_
  · by_cases h0 : a = 0
    · rw [hq, h0]; simpa using (abs_nonneg _).trans ha'
    · refine le_trans ?_ ha'
      have : q.num ∣ a := by rw [hq, ← Rat.divInt_eq_div]; exact Rat.num_dvd a hb
      exact_mod_cast Int.le_of_dvd (abs_pos.2 h0) ((abs_dvd_abs _ _).2 this)
  · refine le_trans ?_ hb'
    have : (q.den : ℤ) ∣ b := by rw [hq, ← Rat.divInt_eq_div]; exact Rat.den_dvd a b
    exact_mod_cast Int.le_of_dvd (abs_pos.2 hb) ((dvd_abs _ _).2 this)

/-- Minors of a tame matrix have bounded height. -/
theorem Tame.height {B m : ℕ} (hB : 1 ≤ B) {F : Matrix X Y ℚ} (h : Tame B m F) (r n : ℕ)
    (I : Fin n → X) (J : Fin n → Y) (hn : n ≤ r) :
    SymmCount.height (F.submatrix I J).det ≤ ((m+r).factorial * B^(m+r) : ℕ) := by
  obtain ⟨Z, i, N, R, C, V, S, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := h
  let G : Matrix (Z ⊕ Fin n) (Z ⊕ Fin n) ℚ :=
    fromBlocks N (C.submatrix id J) (R.submatrix I id) (V.submatrix I J)
  have hG : IntB B G := h2.blocks (fun _ _ => h4 _ _) (fun _ _ => h3 _ _) (fun _ _ => h5 _ _)
  obtain ⟨a, ha, ha'⟩ := det_int hB hG (m+r) (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  obtain ⟨b, hb, hb'⟩ := det_int hB h2 (m+r) (by omega)
  refine height_div (a := a) (b := b) (by rintro rfl; simp at hb; exact h6 _ hb) ?_ ha' hb'
  have e : N * S.submatrix id J = C.submatrix id J := by rw [← h7]; rfl
  rw [← ha, ← hb, det_schur _ _ _ _ _ (h6 _) e, mul_comm]
  rfl

theorem IntB.add {B B' : ℕ} {F G : Matrix X Y ℚ} (h : IntB B F) (h' : IntB B' G) :
    IntB (B+B') (F+G) := fun i j => by
  obtain ⟨a, h1, h2⟩ := h i j
  obtain ⟨b, h3, h4⟩ := h' i j
  exact ⟨a+b, by simp [h1, h3], (abs_add_le a b).trans (by push_cast; omega)⟩

theorem Tame.add {B B' m m' : ℕ} {F G : Matrix X Y ℚ} (h : Tame B m F) (h' : Tame B' m' G) :
    Tame (B+B') (m+m') (F+G) := by
  obtain ⟨Z, i, N, R, C, V, S, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := h
  obtain ⟨Z', i', N', R', C', V', S', h1', h2', h3', h4', h5', h6', h7', rfl⟩ := h'
  have b1 := Nat.le_add_right B B'
  have b2 := Nat.le_add_left B' B
  refine ⟨Z ⊕ Z', inferInstance, fromBlocks N 0 0 N', fromCols R R', fromRows C C', V + V',
    fromRows S S', ?_, (h2.mono b1).blocks (IntB.zero _) (IntB.zero _) (h2'.mono b2), ?_, ?_,
    h5.add h5', ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum]; omega
  · rintro i (j | j)
    · exact h3.mono b1 i j
    · exact h3'.mono b2 i j
  · rintro (i | i) j
    · exact h4.mono b1 i j
    · exact h4'.mono b2 i j
  · intro _; rw [det_tri]; exact mul_ne_zero (h6 _) (h6' _)
  · rw [fromBlocks_mul_fromRows, h7, h7']; simp
  · rw [fromCols_mul_fromRows]; abel

end FiniteMath.SymmCount
