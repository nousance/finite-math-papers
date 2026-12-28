module

public import Review.SymmBiasProof.Schur
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Counting ε-symmetric matrices with entries from grids: gluing blocks -/

noncomputable section
namespace FiniteMath.SymmText
open Finset Matrix
open scoped Classical

variable {K : Type} [Field K]

theorem hyper {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → Finset K) (h : ∀ i, 0 ∈ A i ∧ ∃ c ∈ A i, c ≠ 0)
    (w : ι → K) (hw : w ≠ 0) (z : K) :
    (Fintype.piFinset A).card ≤ 2 * ((Fintype.piFinset A).filter fun y => w ⬝ᵥ y ≠ z).card := by
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hw
  simp only [Pi.zero_apply] at hi0
  obtain ⟨z0, c, hc, c0⟩ := h i0
  let φ : (ι → K) → ι → K := fun y => Function.update y i0 (if y i0 = 0 then c else 0)
  have ev : ∀ (y : ι → K) (v : K), w ⬝ᵥ Function.update y i0 v = w ⬝ᵥ y + w i0 * (v - y i0) := by
    intro y v
    have : Function.update y i0 v = y + Pi.single i0 (v - y i0) := by
      ext j
      by_cases hj : j = i0
      · subst hj; simp
      · simp [hj]
    rw [this, dotProduct_add, dotProduct_single]
  have key : ((Fintype.piFinset A).filter fun y => ¬ (w ⬝ᵥ y ≠ z)).card ≤
      ((Fintype.piFinset A).filter fun y => w ⬝ᵥ y ≠ z).card := by
    refine card_le_card_of_injOn φ ?_ ?_
    · intro y hy
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hy)
      push Not at h2
      refine mem_coe.2 (mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j => ?_, ?_⟩)
      · by_cases hj : j = i0
        · subst hj; simp only [φ, Function.update_self]; split <;> assumption
        · simp only [φ, Function.update_of_ne hj]; exact Fintype.mem_piFinset.1 h1 j
      · simp only [φ]
        rw [ev, h2]
        intro e
        have e1 : w i0 * ((if y i0 = 0 then c else 0) - y i0) = 0 := by linear_combination e
        rcases mul_eq_zero.1 e1 with e2 | e2
        · exact hi0 e2
        · split at e2
          · rename_i h3; rw [h3, sub_zero] at e2; exact c0 e2
          · rename_i h3; rw [zero_sub, neg_eq_zero] at e2; exact h3 e2
    · intro y hy y' hy' e
      have h2 := (mem_filter.1 (mem_coe.1 hy)).2
      have h2' := (mem_filter.1 (mem_coe.1 hy')).2
      push Not at h2 h2'
      have o : ∀ j, j ≠ i0 → y j = y' j := fun j hj => by
        have := congrFun e j
        simpa only [φ, Function.update_of_ne hj] using this
      have e0 : y' = Function.update y i0 (y' i0) := by
        ext j
        by_cases hj : j = i0
        · subst hj; simp
        · simp [hj, o j hj]
      have := ev y (y' i0)
      rw [← e0, h2, h2'] at this
      have e1 : w i0 * (y' i0 - y i0) = 0 := by linear_combination -this
      have e2 := (mul_eq_zero.1 e1).resolve_left hi0
      rw [e0, sub_eq_zero.1 e2, Function.update_eq_self]
  have := card_filter_add_card_filter_not (s := Fintype.piFinset A) (fun y => w ⬝ᵥ y ≠ z)
  omega

/-- Matrices with prescribed entry sets. -/
def grid {ι κ : Type} [Fintype ι] [Fintype κ] (A : ι → κ → Finset K) : Finset (ι → κ → K) :=
  Fintype.piFinset fun i => Fintype.piFinset (A i)

theorem mem_grid {ι κ : Type} [Fintype ι] [Fintype κ] {A : ι → κ → Finset K} {M : ι → κ → K} :
    M ∈ grid A ↔ ∀ i j, M i j ∈ A i j := by simp [grid]

theorem grid_card {ι κ : Type} [Fintype ι] [Fintype κ] {A : ι → κ → Finset K} {a : ℕ}
    (h : ∀ i j, (A i j).card = a) : (grid A).card = a^(Fintype.card ι * Fintype.card κ) := by
  simp only [grid, Fintype.card_piFinset, h, prod_const, card_univ]
  rw [← pow_mul, mul_comm]

/-- Entry sets of an `ε`-symmetric matrix with zero diagonal and `a` choices off it. -/
structure Fair {ι : Type} (ε : K) (a : ℕ) (A : ι → ι → Finset K) : Prop where
  card : ∀ i j, i ≠ j → (A i j).card = a
  zero : ∀ i j, 0 ∈ A i j
  diag : ∀ i, A i i = {0}
  sym : ∀ i j x, x ∈ A i j → ε*x ∈ A j i

theorem Fair.pull {ι κ : Type} {ε : K} {a : ℕ} {A : ι → ι → Finset K} (h : Fair ε a A) (f : κ → ι)
    (hf : Function.Injective f) : Fair ε a fun i j => A (f i) (f j) :=
  ⟨fun i j hij => h.card _ _ fun e => hij (hf e), fun _ _ => h.zero _ _, fun _ => h.diag _,
    fun _ _ x hx => h.sym _ _ x hx⟩

def fam {ι : Type} [Fintype ι] (ε : K) (A : ι → ι → Finset K) : Finset (ι → ι → K) :=
  (grid A).filter fun M => ∀ i j, M j i = ε * M i j

theorem mem_fam {ι : Type} [Fintype ι] {ε : K} {A : ι → ι → Finset K} {M : ι → ι → K} :
    M ∈ fam ε A ↔ (∀ i j, M i j ∈ A i j) ∧ ∀ i j, M j i = ε * M i j := by
  simp [fam, mem_grid]

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

/-- The matrix with diagonal blocks `P`, `R` and upper block `Q`. -/
def glue (e : α ⊕ β ≃ ι) (ε : K) (P : α → α → K) (Q : α → β → K) (R : β → β → K) : ι → ι → K :=
  fun i j => fromBlocks (Matrix.of P) (Matrix.of Q) (ε • (Matrix.of Q)ᵀ) (Matrix.of R) (e.symm i) (e.symm j)

theorem glue_mem (e : α ⊕ β ≃ ι) {ε : K} (hε : ε*ε = 1) {a : ℕ} {A : ι → ι → Finset K} (hA : Fair ε a A)
    {P : α → α → K} {Q : α → β → K} {R : β → β → K}
    (hP : P ∈ fam ε fun i j => A (e (.inl i)) (e (.inl j)))
    (hQ : Q ∈ grid fun i j => A (e (.inl i)) (e (.inr j)))
    (hR : R ∈ fam ε fun i j => A (e (.inr i)) (e (.inr j))) : glue e ε P Q R ∈ fam ε A := by
  rw [mem_fam] at hP hR ⊢
  rw [mem_grid] at hQ
  constructor
  · intro i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp only [glue, Equiv.symm_apply_apply,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply,
      Matrix.smul_apply, transpose_apply, smul_eq_mul]
    · exact hP.1 i j
    · exact hQ i j
    · exact hA.sym _ _ _ (hQ j i)
    · exact hR.1 i j
  · intro i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp only [glue, Equiv.symm_apply_apply,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply,
      Matrix.smul_apply, transpose_apply, smul_eq_mul]
    · exact hP.2 i j
    · rw [← mul_assoc, hε, one_mul]
    · exact hR.2 i j

theorem glue_inj (e : α ⊕ β ≃ ι) {ε : K} {P P' : α → α → K} {Q Q' : α → β → K} {R R' : β → β → K}
    (h : glue e ε P Q R = glue e ε P' Q' R') : P = P' ∧ Q = Q' ∧ R = R' := by
  refine ⟨?_, ?_, ?_⟩
  · funext i j; simpa [glue] using congrFun (congrFun h (e (.inl i))) (e (.inl j))
  · funext i j; simpa [glue] using congrFun (congrFun h (e (.inl i))) (e (.inr j))
  · funext i j; simpa [glue] using congrFun (congrFun h (e (.inr i))) (e (.inr j))

theorem glue_rank (e : α ⊕ β ≃ ι) (ε : K) (P : α → α → K) (Q : α → β → K) (R : β → β → K) :
    (Matrix.of (glue e ε P Q R)).rank =
      (fromBlocks (Matrix.of P) (Matrix.of Q) (ε • (Matrix.of Q)ᵀ) (Matrix.of R)).rank := by
  have : Matrix.of (glue e ε P Q R) = (fromBlocks (Matrix.of P) (Matrix.of Q) (ε • (Matrix.of Q)ᵀ)
      (Matrix.of R)).submatrix e.symm e.symm := by ext i j; rfl
  rw [this, rank_submatrix]

theorem fib {X Y Z : Type} (S : Finset X) (T : X → Finset Y) (G : Finset Z) (f : X → Y → Z) (c d : ℕ)
    (hT : ∀ P ∈ S, c ≤ d * (T P).card) (hG : ∀ P ∈ S, ∀ q ∈ T P, f P q ∈ G)
    (hf : ∀ P q P' q', f P q = f P' q' → P = P' ∧ q = q') : S.card * c ≤ d * G.card := by
  have h1 : (S.sigma T).card ≤ G.card := by
    refine card_le_card_of_injOn (fun x => f x.1 x.2) (fun x hx => ?_) ?_
    · obtain ⟨a, b⟩ := mem_sigma.1 (mem_coe.1 hx); exact hG _ a _ b
    · rintro ⟨x, y⟩ - ⟨x', y'⟩ - h
      obtain ⟨rfl, rfl⟩ := hf _ _ _ _ h; rfl
  rw [card_sigma] at h1
  calc S.card * c = ∑ _P ∈ S, c := by simp
    _ ≤ ∑ P ∈ S, d * (T P).card := sum_le_sum hT
    _ = d * ∑ P ∈ S, (T P).card := by rw [mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ h1

/-- Off-diagonal sets have a nonzero element. -/
theorem Fair.ne {ε : K} {a : ℕ} {A : ι → ι → Finset K} (h : Fair ε a A) (ha : 2 ≤ a) {i j : ι} (hij : i ≠ j) :
    0 ∈ A i j ∧ ∃ c ∈ A i j, c ≠ 0 :=
  ⟨h.zero i j, exists_mem_ne (by rw [h.card i j hij]; omega) 0⟩

end FiniteMath.SymmText
