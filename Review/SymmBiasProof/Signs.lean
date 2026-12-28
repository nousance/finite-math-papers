module

public import Review.SymmBiasProof.Schur
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! # Symmetric sign matrices: removing a border -/

noncomputable section
namespace FiniteMath.SymmBias
open Finset Matrix
open scoped Classical

abbrev Board (n : ℕ) := Fin n → Fin n → Bool

def rational {n : ℕ} (X : Board n) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if X i j then 1 else 0

def Good {n : ℕ} (X : Board n) (hollow : Bool) : Prop :=
  (∀ i j, X i j = X j i) ∧ (hollow = true → ∀ i, X i i = false)

def family (n t : ℕ) (hollow exactRank : Bool) : Finset (Board n) :=
  univ.filter fun X => Good X hollow ∧
    if exactRank then (rational X).rank = t else (rational X).rank ≤ t

def signs {n : ℕ} (X : Board n) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if X i j then 1 else -1

def signFamily (n t : ℕ) (plus exactRank : Bool) : Finset (Board n) :=
  univ.filter fun X => ((∀ i j, X i j = X j i) ∧ (plus = true → ∀ i, X i i = true)) ∧
    if exactRank then (signs X).rank = t else (signs X).rank ≤ t

def sg (b : Bool) : ℚ := if b then 1 else -1

theorem sg_beq (a b : Bool) : sg (a == b) = sg a * sg b := by
  cases a <;> cases b <;> simp [sg]

theorem sg_not (b : Bool) : sg (!b) = 1 - 2 * (if b then 1 else 0) := by
  cases b <;> norm_num [sg]

variable {m : ℕ}

/-- The bordered block: ones in the first row and column, `J - 2B` elsewhere. -/
def border (B : Board m) : Board (m+1) :=
  Fin.cons (fun _ => true) (fun i => Fin.cons true (fun j => !B i j))

/-- The sign matrix with corner sign `s 0`, first row `s` and block `B`. -/
def build (s : Fin (m+1) → Bool) (B : Board m) : Board (m+1) :=
  fun i j => s 0 == ((Fin.cons true (Fin.tail s) : Fin (m+1) → Bool) i ==
    ((Fin.cons true (Fin.tail s) : Fin (m+1) → Bool) j == border B i j))

theorem signs_build (s : Fin (m+1) → Bool) (B : Board m) :
    signs (build s B) = Matrix.diagonal (fun i => sg (s 0) * sg ((Fin.cons true (Fin.tail s) : Fin (m+1) → Bool) i))
      * signs (border B) * Matrix.diagonal (fun j => sg ((Fin.cons true (Fin.tail s) : Fin (m+1) → Bool) j)) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  change sg (_ == _) = _
  rw [sg_beq, sg_beq, sg_beq]
  change _ = _ * _ * sg _ * _
  ring

theorem sg_ne (b : Bool) : sg b ≠ 0 := by cases b <;> simp [sg]

theorem rank_border (B : Board m) : (signs (border B)).rank = 1 + (rational B).rank := by
  let e : Fin 1 ⊕ Fin m ≃ Fin (m+1) := finSumFinEquiv.trans (finCongr (add_comm 1 m))
  have he0 : ∀ i, e (Sum.inl i) = 0 := fun i => by
    apply Fin.ext; simp [e]
  have he1 : ∀ i, e (Sum.inr i) = i.succ := fun i => by
    apply Fin.ext; simp [e]
  have h : (signs (border B)).submatrix e e =
      fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℚ) (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => 1)
        (Matrix.of fun i j => 1 - 2 * rational B i j) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · have : i = j := Subsingleton.elim _ _
      rw [submatrix_apply, he0, he0, fromBlocks_apply₁₁, this, one_apply_eq]
      simp [signs, border]
    · rw [submatrix_apply, he0, he1, fromBlocks_apply₁₂]
      simp [signs, border]
    · rw [submatrix_apply, he0, he1, fromBlocks_apply₂₁]
      simp [signs, border]
    · rw [submatrix_apply, he1, he1]
      exact sg_not (B i j)
  rw [← rank_submatrix (signs (border B)) e e, h, rank_schur _ _ _ _ isUnit_one]
  have h2 : (Matrix.of fun i j => 1 - 2 * rational B i j) -
      (Matrix.of fun _ _ => 1 : Matrix (Fin m) (Fin 1) ℚ) * (1 : Matrix (Fin 1) (Fin 1) ℚ)⁻¹ * (Matrix.of fun _ _ => 1 : Matrix (Fin 1) (Fin m) ℚ)
      = Matrix.diagonal (fun _ => (-2:ℚ)) * rational B := by
    ext i j
    rw [Matrix.diagonal_mul, inv_one, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply]
    simp
  rw [h2, rank_mul_eq_right_of_isUnit_det]
  · simp
  · rw [Matrix.det_diagonal]; simp

theorem rank_build (s : Fin (m+1) → Bool) (B : Board m) :
    (signs (build s B)).rank = 1 + (rational B).rank := by
  rw [signs_build, rank_mul_eq_left_of_isUnit_det, rank_mul_eq_right_of_isUnit_det, rank_border]
  · rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (sg_ne _) (sg_ne _))
  · rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => sg_ne _)

theorem build_zero (s : Fin (m+1) → Bool) (B : Board m) : build s B 0 0 = s 0 := by
  simp [build, border]

theorem build_succ (s : Fin (m+1) → Bool) (B : Board m) (i : Fin m) :
    build s B 0 i.succ = (s 0 == s i.succ) := by
  simp [build, border, Fin.tail]

theorem build_succ' (s : Fin (m+1) → Bool) (B : Board m) (i : Fin m) :
    build s B i.succ 0 = (s 0 == s i.succ) := by
  simp [build, border, Fin.tail]

theorem build_block (s : Fin (m+1) → Bool) (B : Board m) (i j : Fin m) :
    build s B i.succ j.succ = (s 0 == (s i.succ == (s j.succ == !B i j))) := by
  simp [build, border, Fin.tail]

theorem build_inj {s s' : Fin (m+1) → Bool} {B B' : Board m} (h : build s B = build s' B') :
    s = s' ∧ B = B' := by
  have h0 : s 0 = s' 0 := by rw [← build_zero s B, h, build_zero]
  have hs : ∀ i : Fin m, s i.succ = s' i.succ := fun i => by
    have := congrFun (congrFun h 0) i.succ
    rw [build_succ, build_succ, h0] at this
    revert this; cases s' 0 <;> cases s i.succ <;> cases s' i.succ <;> simp
  refine ⟨funext fun i => ?_, funext fun i => funext fun j => ?_⟩
  · exact Fin.cases h0 hs i
  · have := congrFun (congrFun h i.succ) j.succ
    rw [build_block, build_block, h0, hs, hs] at this
    revert this
    cases s' 0 <;> cases s' i.succ <;> cases s' j.succ <;> cases B i j <;> cases B' i j <;> simp

theorem build_symm (s : Fin (m+1) → Bool) (B : Board m) :
    (∀ i j, build s B i j = build s B j i) ↔ ∀ i j, B i j = B j i := by
  constructor
  · intro h i j
    have := h i.succ j.succ
    rw [build_block, build_block] at this
    revert this
    cases s 0 <;> cases s i.succ <;> cases s j.succ <;> cases B i j <;> cases B j i <;> simp
  · intro h i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · rw [build_succ, build_succ']
    · rw [build_succ, build_succ']
    · rw [build_block, build_block, h i j]
      cases s 0 <;> cases s i.succ <;> cases s j.succ <;> cases B j i <;> rfl

theorem build_diag (s : Fin (m+1) → Bool) (B : Board m) :
    (∀ i, build s B i i = true) ↔ s 0 = true ∧ ∀ i, B i i = false := by
  constructor
  · intro h
    have h0 := h 0
    rw [build_zero] at h0
    refine ⟨h0, fun i => ?_⟩
    have := h i.succ
    rw [build_block, h0] at this
    revert this; cases s i.succ <;> cases B i i <;> simp
  · rintro ⟨h0, h⟩ i
    refine Fin.cases (by rw [build_zero, h0]) (fun i => ?_) i
    rw [build_block, h0, h i]; cases s i.succ <;> rfl

theorem build_surj (X : Board (m+1)) (hX : ∀ i j, X i j = X j i) : ∃ s B, build s B = X := by
  refine ⟨Fin.cons (X 0 0) (fun i => X 0 0 == X 0 i.succ),
    fun i j => !(X 0 0 == ((X 0 0 == X 0 i.succ) == ((X 0 0 == X 0 j.succ) == X i.succ j.succ))), ?_⟩
  funext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · rw [build_zero]; rfl
  · rw [build_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
    cases X 0 0 <;> cases X 0 j.succ <;> rfl
  · rw [build_succ', hX i.succ 0]; simp only [Fin.cons_zero, Fin.cons_succ]
    cases X 0 0 <;> cases X 0 i.succ <;> rfl
  · rw [build_block]; simp only [Fin.cons_zero, Fin.cons_succ]
    cases X 0 0 <;> cases X 0 i.succ <;> cases X 0 j.succ <;> cases X i.succ j.succ <;> rfl

theorem rank_test (s : Fin (m+1) → Bool) (B : Board m) (r : ℕ) (e : Bool) :
    (if e then (signs (build s B)).rank = r+1 else (signs (build s B)).rank ≤ r+1) ↔
      (if e then (rational B).rank = r else (rational B).rank ≤ r) := by
  rw [rank_build]; cases e <;> simp <;> omega

theorem free_count (r : ℕ) (e : Bool) :
    (signFamily (m+1) (r+1) false e).card = 2^(m+1) * (family m r false e).card := by
  have : signFamily (m+1) (r+1) false e =
      ((univ : Finset (Fin (m+1) → Bool)) ×ˢ family m r false e).image fun p => build p.1 p.2 := by
    ext X
    simp only [signFamily, family, Good, mem_filter, mem_univ, true_and, mem_image, mem_product,
      Prod.exists, Bool.false_eq_true, false_implies, and_true]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨s, B, rfl⟩ := build_surj X h1
      exact ⟨s, B, ⟨(build_symm s B).1 h1, (rank_test s B r e).1 h2⟩, rfl⟩
    · rintro ⟨s, B, ⟨h1, h2⟩, rfl⟩
      exact ⟨(build_symm s B).2 h1, (rank_test s B r e).2 h2⟩
  rw [this, card_image_of_injective _ (fun p q h => Prod.ext (build_inj h).1 (build_inj h).2),
    card_product]
  simp

theorem plus_count (r : ℕ) (e : Bool) :
    (signFamily (m+1) (r+1) true e).card = 2^m * (family m r true e).card := by
  have : signFamily (m+1) (r+1) true e =
      ((univ : Finset (Fin m → Bool)) ×ˢ family m r true e).image
        fun p => build (Fin.cons true p.1) p.2 := by
    ext X
    simp only [signFamily, family, Good, mem_filter, mem_univ, true_and, mem_image, mem_product,
      Prod.exists, forall_const]
    constructor
    · rintro ⟨⟨h1, h3⟩, h2⟩
      obtain ⟨s, B, rfl⟩ := build_surj X h1
      obtain ⟨h0, hB⟩ := (build_diag s B).1 h3
      refine ⟨Fin.tail s, B, ⟨⟨(build_symm s B).1 h1, hB⟩, (rank_test s B r e).1 h2⟩, ?_⟩
      rw [← h0, Fin.cons_self_tail]
    · rintro ⟨s, B, ⟨⟨h1, h3⟩, h2⟩, rfl⟩
      exact ⟨⟨(build_symm _ B).2 h1, (build_diag _ B).2 ⟨rfl, h3⟩⟩, (rank_test _ B r e).2 h2⟩
  rw [this, card_image_of_injective _ (fun p q h =>
    Prod.ext (by simpa using congrArg Fin.tail (build_inj h).1) (build_inj h).2), card_product]
  simp

theorem sign_identities (n t : ℕ) (exactRank : Bool) (h1 : 1 ≤ t) (hn : t ≤ n) :
    (signFamily n t false exactRank).card = 2^n * (family (n-1) (t-1) false exactRank).card ∧
    (signFamily n t true exactRank).card = 2^(n-1) * (family (n-1) (t-1) true exactRank).card := by
  obtain ⟨r, rfl⟩ : ∃ r, t = r+1 := ⟨t-1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  exact ⟨free_count r exactRank, plus_count r exactRank⟩

end FiniteMath.SymmBias
