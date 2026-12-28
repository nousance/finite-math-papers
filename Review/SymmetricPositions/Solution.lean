module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section

/-! # Edge positions reserved for completing a symmetric binary matrix

Paper 11. Given a graph of adjustable edges, when does every assignment
to the other edges allow an adjacency matrix of rank at least t? -/

noncomputable section
namespace FiniteMath.Verification.SymmetricPositions
open Finset Equiv
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Graph (A : Matrix ι ι ℚ) : Prop :=
  (∀ i j, A i j = A j i) ∧ (∀ i, A i i = 0) ∧ ∀ i j, A i j = 0 ∨ A i j = 1

/-- Two completions differ only where the given relation allows changes. -/
def Agrees (E : ι → ι → Prop) (A B : Matrix ι ι ℚ) : Prop :=
  ∀ i j, ¬ E i j → B i j = A i j

def Universal (E : ι → ι → Prop) (t : ℕ) : Prop :=
  ∀ A : Matrix ι ι ℚ, Graph A →
    ∃ B : Matrix ι ι ℚ, Graph B ∧ Agrees E A B ∧ t ≤ B.rank

/-- A permutation on at least t vertices, with every step along an edge. -/
def Covers (E : ι → ι → Prop) (t : ℕ) : Prop :=
  ∃ (s : Finset ι) (σ : Perm ↥s), t ≤ s.card ∧ ∀ i, E i.val (σ i).val

def key (i j : ι) : Finset ι := {i, j}

def keys (σ : Perm ι) : Finset (Finset ι) :=
  univ.image (fun i => key (σ i) i)

def allowed (σ : Perm ι) (i j : ι) : Prop := σ i = j ∨ σ j = i

def active (σ : Perm ι) : Finset (Perm ι) :=
  univ.filter (fun τ => keys σ ⊆ keys τ)

def bit (Z : Finset (Finset ι)) (i j : ι) : ℚ :=
  if key i j ∈ Z then 1 else 0

def edit (A : Matrix ι ι ℚ) (σ : Perm ι) (Z : Finset (Finset ι)) : Matrix ι ι ℚ :=
  Matrix.of fun i j => if key i j ∈ keys σ then bit Z i j else A i j

def signQ (τ : Perm ι) : ℚ := ((Perm.sign τ : ℤ) : ℚ)

def term (A : Matrix ι ι ℚ) (τ : Perm ι) : ℚ :=
  ∏ i, A (τ i) i

def difference (K : Finset (Finset ι)) (f : Finset (Finset ι) → ℚ) : ℚ :=
  ∑ Z ∈ K.powerset, (-1:ℚ)^(K.card-Z.card) * f Z

private theorem same_sign (σ τ : Perm ι) (hm : ∀ i, σ (σ i) ≠ i) (ha : τ ∈ active σ) :
    signQ τ = signQ σ := by
  have step (i : ι) : τ i = σ i ∨ τ (σ i) = i := by
    have hkeys : keys σ ⊆ keys τ := (mem_filter.mp ha).2
    have hi : key (σ i) i ∈ keys σ := mem_image.mpr ⟨i, mem_univ _, rfl⟩
    obtain ⟨j, _, h⟩ := mem_image.mp (hkeys hi)
    have h₁ : i ∈ key (τ j) j := by rw [h]; simp [key]
    have h₂ : σ i ∈ key (τ j) j := by rw [h]; simp [key]
    have ne : σ i ≠ i := fun he => hm i ((congrArg σ he).trans he)
    simp only [key, mem_insert, mem_singleton] at h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact (ne (h₂.trans h₁.symm)).elim
    · exact Or.inr ((congrArg τ h₂).trans h₁.symm)
    · exact Or.inl ((congrArg τ h₁).trans h₂.symm)
    · exact (ne (h₂.trans h₁.symm)).elim
  -- A reversed step forces the next step to be reversed as well.
  let f (i : ι) := if τ i = σ i then i else σ i
  have square (i : ι) : τ (f (f i)) = σ i := by
    by_cases hi : τ i = σ i
    · have hfi : f i = i := by simp [f, hi]
      rw [hfi, hfi, hi]
    · have rev := (step i).resolve_left hi
      have hj : τ (σ i) ≠ σ (σ i) := by rw [rev]; exact (hm i).symm
      have hfi : f i = σ i := by simp [f, hi]
      have hfj : f (σ i) = σ (σ i) := by simp [f, hj]
      rw [hfi, hfj]
      exact (step (σ i)).resolve_left hj
  have inj : Function.Injective f := by
    intro i j hij
    apply σ.injective
    rw [← square i, ← square j, hij]
  let π : Perm ι := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, rfl⟩)
  have hperm : τ * π * π = σ := Equiv.ext square
  unfold signQ
  rw [← hperm, Perm.sign_mul, Perm.sign_mul, mul_assoc, Int.units_mul_self, mul_one]

-- Pair each subset not containing e with the same subset augmented by e.
omit [Fintype ι] in
private theorem difference_cancel (K : Finset (Finset ι)) (f : Finset (Finset ι) → ℚ)
    {e : Finset ι} (he : e ∈ K) (hf : ∀ Z, f (insert e Z) = f Z) :
    difference K f = 0 := by
  unfold difference
  rw [← insert_erase he, sum_powerset_insert (notMem_erase e K), ← sum_add_distrib]
  apply sum_eq_zero
  intro Z hZ
  have hsub := mem_powerset.mp hZ
  have hnot : e ∉ Z := fun h => notMem_erase e K (hsub h)
  have hcard := card_le_card hsub
  rw [hf, card_insert_of_notMem hnot, card_insert_of_notMem (notMem_erase e K)]
  rw [show (K.erase e).card + 1 - Z.card =
      ((K.erase e).card + 1 - (Z.card + 1)) + 1 by omega, pow_succ]
  ring

private theorem det_difference (A D : Matrix ι ι ℚ) (σ : Perm ι) :
    difference (keys σ) (fun Z => (edit A σ Z - D).det) =
      ∑ τ ∈ active σ, signQ τ *
        difference (keys σ) (fun Z => term (edit A σ Z - D) τ) := by
  have expansion (B : Matrix ι ι ℚ) : B.det = ∑ τ : Perm ι, signQ τ * term B τ :=
    Matrix.det_apply' B
  calc
    _ = ∑ τ : Perm ι, signQ τ *
          difference (keys σ) (fun Z => term (edit A σ Z - D) τ) := by
      simp only [difference, expansion, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun τ _ => sum_congr rfl fun Z _ => ?_
      exact mul_left_comm _ _ _
    _ = _ := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro τ hτ hmissing
      have h : ¬keys σ ⊆ keys τ := fun hs => hmissing (mem_filter.mpr ⟨hτ, hs⟩)
      obtain ⟨e, he, hu⟩ := not_subset.mp h
      refine mul_eq_zero.mpr (Or.inr (difference_cancel _ _ he ?_))
      intro Z
      refine prod_congr rfl fun i _ => ?_
      have hne : key (τ i) i ≠ e := by
        intro eq
        exact hu (mem_image.mpr ⟨i, mem_univ _, eq⟩)
      simp only [Matrix.sub_apply, edit, Matrix.of_apply, bit, mem_insert, hne, false_or]

private theorem full_value (A : Matrix ι ι ℚ) (σ τ : Perm ι) (ha : τ ∈ active σ) :
    difference (keys σ) (fun Z => term (edit A σ Z - 0) τ) =
      term (edit A σ (keys σ)) τ := by
  simp only [sub_zero]
  unfold difference
  rw [sum_eq_single_of_mem (keys σ) (mem_powerset_self _)]
  · rw [Nat.sub_self, pow_zero, one_mul]
  · intro Z hZ hne
    have h : ¬keys σ ⊆ Z := fun hs => hne (Subset.antisymm (mem_powerset.mp hZ) hs)
    obtain ⟨e, he, hz⟩ := not_subset.mp h
    have hτ : keys σ ⊆ keys τ := (mem_filter.mp ha).2
    obtain ⟨i, _, rfl⟩ := mem_image.mp (hτ he)
    refine mul_eq_zero.mpr (Or.inr (prod_eq_zero (mem_univ i) ?_))
    simp only [edit, Matrix.of_apply, ite_eq_left he, bit, ite_eq_right hz]

/- An active permutation uses each prescribed key in one orientation
   or the other. If inversion fixes it, this forces every value. -/
private theorem parity_fixed {σ τ : Perm ι} (hs : ∀ i, σ i ≠ i)
    (ha : τ ∈ active σ) (hf : τ⁻¹ = τ) : τ = σ := by
  apply Perm.ext
  intro i
  have hk : key (σ i) i ∈ keys τ :=
    (mem_filter.mp ha).2 (mem_image_of_mem (fun j => key (σ j) j) (mem_univ i))
  obtain ⟨j, _, he⟩ := mem_image.mp hk
  have hi : i ∈ key (τ j) j := by rw [he]; simp [key]
  have hσ : σ i ∈ key (τ j) j := by rw [he]; simp [key]
  simp only [key, mem_insert, mem_singleton] at hi hσ
  rcases hi with e | e
  · have h : σ i = j := hσ.resolve_left (fun f => hs i (f.trans e.symm))
    rw [h, ← hf, Perm.inv_eq_iff_eq]
    exact e
  · have h : σ i = τ j := hσ.resolve_right (fun f => hs i (f.trans e.symm))
    rw [h, e]

private theorem parity_active_inv {σ τ : Perm ι} (ha : τ ∈ active σ) :
    τ⁻¹ ∈ active σ := by
  refine mem_filter.mpr ⟨mem_univ _, fun e he => ?_⟩
  obtain ⟨i, _, rfl⟩ := mem_image.mp ((mem_filter.mp ha).2 he)
  refine mem_image.mpr ⟨τ i, mem_univ _, ?_⟩
  rw [show τ⁻¹ (τ i) = i by simp]
  exact pair_comm i (τ i)

/- Each signed term is an integer. This lets us reduce the sum modulo two
   before passing back to its rational value. -/
private def parity_weight (B : Matrix ι ι ℚ) (τ : Perm ι) : ℤ :=
  if term B τ = 1 then (Perm.sign τ : ℤ) else 0

private theorem parity_cast {B : Matrix ι ι ℚ} (hB : Graph B) (τ : Perm ι) :
    (parity_weight B τ : ℚ) = signQ τ * term B τ := by
  by_cases h : term B τ = 0
  · simp [parity_weight, h]
  have h' : term B τ = 1 := by
    refine prod_eq_one fun i hi => (hB.2.2 (τ i) i).resolve_left ?_
    exact fun hz => h (prod_eq_zero hi hz)
  simp [parity_weight, signQ, h']

private theorem parity_weight_inv {B : Matrix ι ι ℚ} (hB : Graph B) (τ : Perm ι) :
    parity_weight B τ⁻¹ = parity_weight B τ := by
  have ht : term B τ⁻¹ = term B τ := by
    unfold term
    rw [← Equiv.prod_comp τ (fun i => B (τ⁻¹ i) i)]
    refine prod_congr rfl fun i _ => ?_
    simpa using hB.1 i (τ i)
  unfold parity_weight
  rw [ht, Perm.sign_inv]

private theorem matching_nonzero (B : Matrix ι ι ℚ) (hB : Graph B)
    (σ : Perm ι) (hm : ∀ i, σ (σ i) = i) (hb : ∀ i, B (σ i) i = 1) :
    (∑ τ ∈ active σ, signQ τ * term B τ) ≠ 0 := by
  have hs : ∀ i, σ i ≠ i := by
    intro i e
    have h := hb i
    rw [e, hB.2.1] at h
    exact zero_ne_one h
  have hinv : σ⁻¹ = σ := Perm.ext fun i => Perm.inv_eq_iff_eq.mpr (hm i).symm
  have hσ : σ ∈ active σ := mem_filter.mpr ⟨mem_univ _, Subset.rfl⟩
  have hpairs : (∑ τ ∈ (active σ).erase σ, (parity_weight B τ : ZMod 2)) = 0 := by
    refine sum_involution (fun τ _ => τ⁻¹) ?_ ?_ ?_ ?_
    · intro τ _
      rw [parity_weight_inv hB, CharTwo.add_self_eq_zero]
    · intro τ hτ _ hf
      obtain ⟨hne, ha⟩ := mem_erase.mp hτ
      exact hne (parity_fixed hs ha hf)
    · intro τ hτ
      obtain ⟨hne, ha⟩ := mem_erase.mp hτ
      refine mem_erase.mpr ⟨?_, parity_active_inv ha⟩
      exact fun e => hne ((inv_eq_iff_eq_inv.mp e).trans hinv)
    · exact fun τ _ => inv_inv τ
  have hunit : (parity_weight B σ : ZMod 2) ≠ 0 := by
    have hterm : term B σ = 1 := prod_eq_one fun i _ => hb i
    unfold parity_weight
    rw [ite_eq_left hterm]
    rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
  intro hz
  have hsum : (∑ τ ∈ active σ, parity_weight B τ) = 0 := by
    apply (Int.cast_eq_zero (α := ℚ)).mp
    rw [Int.cast_sum]
    simp only [parity_cast hB, hz]
  have hmod := congrArg (fun z : ℤ => (z : ZMod 2)) hsum
  rw [Int.cast_sum, Int.cast_zero, ← sum_erase_add _ _ hσ, hpairs, zero_add] at hmod
  exact hunit hmod

omit [Fintype ι] in
/-- In a cycle of length at least three, no two steps use the same unordered pair. -/
private theorem affine_step_injective (σ : Perm ι) (hm : ∀ i, σ (σ i) ≠ i) :
    Function.Injective (fun i => key (σ i) i) := by
  intro i j h
  change key (σ i) i = key (σ j) j at h
  by_contra hij
  have hi : i ∈ key (σ j) j := by rw [← h]; simp [key]
  have hj : j ∈ key (σ i) i := by rw [h]; simp [key]
  have hi' : i = σ j := by simpa [key, hij] using hi
  have hj' : j = σ i := by simpa [key, Ne.symm hij] using hj
  exact hm i ((congrArg σ hj'.symm).trans hi'.symm)

/-- The missing coordinates contribute the negative of their zero-bit value. -/
private theorem affine_bit_product (d : ι → ℚ) (S : Finset ι) :
    (-1 : ℚ) ^ ((univ : Finset ι).card - S.card) *
        (∏ i, ((if i ∈ S then 1 else 0) - d i)) =
      (∏ i ∈ S, (1 - d i)) * ∏ i ∈ univ \ S, d i := by
  have hs := subset_univ S
  rw [← card_sdiff_of_subset hs, ← prod_sdiff hs, ← mul_assoc, ← prod_neg, mul_comm]
  refine congrArg₂ (· * ·) (prod_congr rfl ?_) (prod_congr rfl ?_)
  · intro i hi
    rw [ite_eq_left hi]
  · intro i hi
    rw [ite_eq_right (mem_sdiff.mp hi).2, zero_sub, neg_neg]

private theorem full_affine (A D : Matrix ι ι ℚ) (σ τ : Perm ι)
    (hm : ∀ i, σ (σ i) ≠ i) (ha : τ ∈ active σ) :
    difference (keys σ) (fun Z => term (edit A σ Z - D) τ) = 1 := by
  -- An active permutation covers all keys using exactly one step per key.
  let k := fun i => key (τ i) i
  have hc : (keys σ).card = (univ : Finset ι).card :=
    card_image_of_injective _ (affine_step_injective σ hm)
  have he : keys σ = univ.image k :=
    eq_of_subset_of_card_le (mem_filter.mp ha).2 (card_image_le.trans_eq hc.symm)
  have hk : Function.Injective k := by
    have h' : Set.InjOn k (↑(univ : Finset ι) : Set ι) :=
      card_image_iff.mp (he ▸ hc)
    exact fun _ _ h => h' (mem_univ _) (mem_univ _) h
  have entry (S : Finset ι) (i : ι) :
      (edit A σ (S.image k) - D) (τ i) i = (if i ∈ S then 1 else 0) - D (τ i) i := by
    have hi : key (τ i) i ∈ keys σ := he.symm ▸ mem_image_of_mem k (mem_univ i)
    rw [Matrix.sub_apply, edit, Matrix.of_apply, ite_eq_left hi, bit]
    change (if k i ∈ S.image k then 1 else 0) - _ = _
    simp [mem_image, hk.eq_iff]
  -- Index the subsets by vertices and expand a product of coordinate differences.
  rw [difference, he, powerset_image, sum_image (image_injective hk).injOn]
  simp only [card_image_of_injective _ hk, term, entry]
  simp_rw [affine_bit_product (fun i => D (τ i) i)]
  rw [← prod_add (fun i => 1 - D (τ i) i) (fun i => D (τ i) i)]
  simp

omit [Fintype ι] [DecidableEq ι] in
private theorem schur_principal {α : Type} {A : Matrix ι ι ℚ} (hA : Graph A)
    (f : α → ι) : Graph (A.submatrix f f) :=
  ⟨fun i j => hA.1 (f i) (f j), fun i => hA.2.1 (f i), fun i j => hA.2.2 (f i) (f j)⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem schur_forbidden (σ : Perm ι) {p : ι → Prop} (hp : ∀ x, p (σ x) ↔ p x)
    (i j : Subtype p) (h : ¬allowed σ i.val j.val) : ¬allowed (σ.subtypePerm hp) i j := by
  rintro (hij | hji)
  · exact h (Or.inl (congrArg Subtype.val hij))
  · exact h (Or.inr (congrArg Subtype.val hji))

private theorem assemble (A : Matrix ι ι ℚ) (hA : Graph A)
    (σ : Perm ι) (hs : ∀ i, σ i ≠ i)
    (matching : ∀ {α : Type} [Fintype α] [DecidableEq α] (B : Matrix α α ℚ), Graph B →
      ∀ ρ : Perm α, (∀ i, ρ i ≠ i) → (∀ i, ρ (ρ i) = i) →
        ∃ C, Graph C ∧ Agrees (allowed ρ) B C ∧ C.det ≠ 0)
    (cycles : ∀ {α : Type} [Fintype α] [DecidableEq α] (B D : Matrix α α ℚ), Graph B →
      ∀ ρ : Perm α, (∀ i, ρ i ≠ i) → (∀ i, ρ (ρ i) ≠ i) →
        ∃ C, Graph C ∧ Agrees (allowed ρ) B C ∧ (C-D).det ≠ 0) :
    ∃ B, Graph B ∧ Agrees (allowed σ) A B ∧ B.det ≠ 0 := by
  -- The vertices in two-cycles and their complement are invariant under σ.
  let p : ι → Prop := fun i => σ (σ i) = i
  have hp (i : ι) : p (σ i) ↔ p i := σ.injective.eq_iff
  have hn (i : ι) : ¬p (σ i) ↔ ¬p i := not_congr (hp i)
  let w : Subtype p → ι := Subtype.val
  let v : {i // ¬p i} → ι := Subtype.val
  let ρ := σ.subtypePerm hp
  let τ := σ.subtypePerm (p := fun i => ¬p i) hn
  have hρ (i : Subtype p) : ρ i ≠ i := fun h => hs i.val (congrArg Subtype.val h)
  have hτ (i : {i // ¬p i}) : τ i ≠ i := fun h => hs i.val (congrArg Subtype.val h)
  have hρ₂ (i : Subtype p) : ρ (ρ i) = i := Subtype.ext i.property
  have hτ₂ (i : {i // ¬p i}) : τ (τ i) ≠ i :=
    fun h => i.property (congrArg Subtype.val h)
  -- Keep both cross blocks. Choose the matching before fixing the shift.
  let R := A.submatrix w v
  let S := A.submatrix v w
  obtain ⟨M, hM, hAM, dM⟩ := matching _ (schur_principal hA w) ρ hρ hρ₂
  let : Invertible M := M.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr dM)
  obtain ⟨N, hN, hAN, dN⟩ := cycles _ (S * ⅟M * R) (schur_principal hA v) τ hτ hτ₂
  let T := Matrix.fromBlocks M R S N
  have hT : Graph T := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (i | i) (j | j)
      · exact hM.1 i j
      · exact hA.1 (w i) (v j)
      · exact hA.1 (v i) (w j)
      · exact hN.1 i j
    · rintro (i | i)
      · exact hM.2.1 i
      · exact hN.2.1 i
    · rintro (i | i) (j | j)
      · exact hM.2.2 i j
      · exact hA.2.2 (w i) (v j)
      · exact hA.2.2 (v i) (w j)
      · exact hN.2.2 i j
  let e := Equiv.sumCompl p
  refine ⟨T.submatrix e.symm e.symm, schur_principal hT e.symm, ?_, ?_⟩
  · intro i j hij
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [Matrix.submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
    rcases i with i | i <;> rcases j with j | j
    · exact hAM i j (schur_forbidden σ hp i j hij)
    · rfl
    · rfl
    · exact hAN i j (schur_forbidden σ (p := fun i => ¬p i) hn i j hij)
  · rw [Matrix.det_submatrix_equiv_self]
    unfold T
    rw [Matrix.det_fromBlocks₁₁]
    exact mul_ne_zero dM dN

/-- Choose a column basis. Symmetry makes its restriction to the same rows
a square matrix of full rank. -/
private theorem principal (A : Matrix ι ι ℚ) (hs : ∀ i j, A i j = A j i) :
    ∃ s : Finset ι, s.card = A.rank ∧
      (A.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)).det ≠ 0 := by
  obtain ⟨T, f, hinj, hspan, hind⟩ := exists_linearIndependent' ℚ A.col
  let _ : Fintype T := Fintype.ofInjective f hinj
  let s := univ.image f
  have hcard : s.card = A.rank := by
    rw [show s = univ.image f from rfl, card_image_of_injective _ hinj, card_univ,
      linearIndependent_iff_card_eq_finrank_span.mp hind, Set.finrank, hspan,
      Matrix.finrank_span_range_col]
  refine ⟨s, hcard, ?_⟩
  let B := A.submatrix id (fun i : ↥s => i.val)
  let C := A.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)
  have hcols : Set.range B.col = Set.range (A.col ∘ f) := by
    ext v
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      obtain ⟨t, _, rfl⟩ := mem_image.mp hi
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨⟨f t, mem_image_of_mem f (mem_univ t)⟩, rfl⟩
  -- Each column of A is a combination of the columns of B. Restricting
  -- this identity to s expresses the corresponding row of B using C.
  have hle : Submodule.span ℚ (Set.range B.row) ≤ LinearMap.range C.mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi : A.col i ∈ LinearMap.range B.mulVecLin := by
      rw [Matrix.range_mulVecLin, hcols, hspan]
      exact Submodule.subset_span (Set.mem_range_self i)
    obtain ⟨v, hv⟩ := hi
    refine ⟨v, ?_⟩
    funext j
    exact (congrFun hv j.val).trans (hs j.val i)
  have hfull : C.rank = Fintype.card ↥s := by
    apply le_antisymm C.rank_le_card_width
    have hr := Submodule.finrank_mono hle
    rw [Matrix.finrank_span_range_row, Matrix.finrank_range_mulVecLin,
      ← Matrix.finrank_span_range_col B, hcols, hspan, Matrix.finrank_span_range_col] at hr
    rwa [Fintype.card_coe, hcard]
  have onto := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hfull
  exact ((Matrix.isUnit_iff_isUnit_det C).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp onto)).ne_zero

omit [Fintype ι] in
private theorem subset_lift (E : ι → ι → Prop) (hE : ∀ i j, E i j → E j i)
    (h0 : ∀ i, ¬ E i i) (t : ℕ) (hc : Covers E t)
    (done : ∀ {α : Type} [Fintype α] [DecidableEq α] (B : Matrix α α ℚ), Graph B →
      ∀ σ : Perm α, (∀ i, σ i ≠ i) →
        ∃ C, Graph C ∧ Agrees (allowed σ) B C ∧ C.det ≠ 0) :
    ∃ s : Finset ι, t ≤ s.card ∧
      ∀ A : Matrix ι ι ℚ, Graph A → ∃ B, Graph B ∧ Agrees E A B ∧
        Function.Bijective (B.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)).mulVec := by
  obtain ⟨s, σ, ht, hσ⟩ := hc
  have hfree : ∀ i, σ i ≠ i := by
    intro i hi
    exact h0 i.val (by simpa only [hi] using hσ i)
  have hstep : ∀ i j : ↥s, allowed σ i j → E i.val j.val := by
    intro i j h
    rcases h with h | h
    · subst j
      exact hσ i
    · subst i
      exact hE _ _ (hσ j)
  refine ⟨s, ht, ?_⟩
  intro A hA
  let v : ↥s → ι := Subtype.val
  have hsub : Graph (A.submatrix v v) :=
    ⟨fun i j => hA.1 (v i) (v j), fun i => hA.2.1 (v i), fun i j => hA.2.2 (v i) (v j)⟩
  obtain ⟨C, hC, hag, hdet⟩ := done _ hsub σ hfree
  -- Replace just the principal block on s.
  let B : Matrix ι ι ℚ := Matrix.of fun i j =>
    if h : i ∈ s ∧ j ∈ s then C ⟨i, h.1⟩ ⟨j, h.2⟩ else A i j
  have inside (i j : ι) (hi : i ∈ s) (hj : j ∈ s) :
      B i j = C ⟨i, hi⟩ ⟨j, hj⟩ := by
    simp [B, hi, hj]
  have outside (i j : ι) (h : ¬ (i ∈ s ∧ j ∈ s)) : B i j = A i j := by
    simp [B, h]
  refine ⟨B, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j
    by_cases h : i ∈ s ∧ j ∈ s
    · rw [inside i j h.1 h.2, inside j i h.2 h.1]
      exact hC.1 _ _
    · rw [outside i j h, outside j i (fun h' => h ⟨h'.2, h'.1⟩)]
      exact hA.1 i j
  · intro i
    by_cases h : i ∈ s
    · rw [inside i i h h]
      exact hC.2.1 _
    · rw [outside i i (fun h' => h h'.1)]
      exact hA.2.1 i
  · intro i j
    by_cases h : i ∈ s ∧ j ∈ s
    · rw [inside i j h.1 h.2]
      exact hC.2.2 _ _
    · rw [outside i j h]
      exact hA.2.2 i j
  · intro i j he
    by_cases h : i ∈ s ∧ j ∈ s
    · rw [inside i j h.1 h.2]
      exact hag _ _ (fun h' => he (hstep _ _ h'))
    · exact outside i j h
  · have hB : B.submatrix v v = C := by
      ext i j
      exact inside _ _ i.property j.property
    rw [hB]
    have unit := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr unit, Matrix.mulVec_surjective_iff_isUnit.mpr unit⟩

omit [DecidableEq ι] in
private theorem readout_rank (E : ι → ι → Prop) (t : ℕ)
    (h : ∃ s : Finset ι, t ≤ s.card ∧
      ∀ A : Matrix ι ι ℚ, Graph A → ∃ B, Graph B ∧ Agrees E A B ∧
        Function.Bijective (B.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)).mulVec) :
    Universal E t := by
  obtain ⟨s, ht, solve⟩ := h
  intro A hA
  obtain ⟨B, hB, hag, hsolve⟩ := solve A hA
  refine ⟨B, hB, hag, ?_⟩
  let v : ↥s → ι := Subtype.val
  have full := Matrix.mulVec_surjective_iff_rank_eq_card.mp hsolve.2
  calc
    t ≤ s.card := ht
    _ = Fintype.card ↥s := (Fintype.card_coe s).symm
    _ = (B.submatrix v v).rank := full.symm
    _ ≤ B.rank := B.rank_submatrix_le v v

private theorem respects (A : Matrix ι ι ℚ) (hA : Graph A) (σ : Perm ι)
    (hs : ∀ i, σ i ≠ i) (Z : Finset (Finset ι)) :
    Graph (edit A σ Z) ∧ Agrees (allowed σ) A (edit A σ Z) := by
  have ok (i j : ι) (hm : key i j ∈ keys σ) : allowed σ i j := by
    obtain ⟨l, _, hl⟩ := mem_image.mp hm
    have hl₁ : σ l ∈ key i j := by rw [← hl]; simp [key]
    have hl₂ : l ∈ key i j := by rw [← hl]; simp [key]
    simp only [key, mem_insert, mem_singleton] at hl₁ hl₂
    unfold allowed
    rcases hl₁ with h | h <;> rcases hl₂ with q | q
    · exact (hs _ (h.trans q.symm)).elim
    · exact Or.inr ((congrArg σ q.symm).trans h)
    · exact Or.inl ((congrArg σ q.symm).trans h)
    · exact (hs _ (h.trans q.symm)).elim
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j
    have symm : key i j = key j i := by ext; simp [key, or_comm]
    simp only [edit, Matrix.of_apply, bit, symm, hA.1 i j]
  · intro i
    have hz : key i i ∉ keys σ := fun h => (ok i i h).elim (hs i) (hs i)
    simpa only [edit, Matrix.of_apply, hz, ↓reduceIte] using hA.2.1 i
  · intro i j
    simp only [edit, Matrix.of_apply, bit]
    split
    · split <;> simp
    exact hA.2.2 i j
  · intro i j hij
    simp only [edit, Matrix.of_apply, show key i j ∉ keys σ from fun h => hij (ok i j h), ↓reduceIte]

private theorem choose_bits (A D : Matrix ι ι ℚ) (hA : Graph A)
    (σ : Perm ι) (hs : ∀ i, σ i ≠ i)
    (h : difference (keys σ) (fun Z => (edit A σ Z - D).det) ≠ 0) :
    ∃ B, Graph B ∧ Agrees (allowed σ) A B ∧ (B-D).det ≠ 0 := by
  by_contra! contra
  apply h
  refine sum_eq_zero fun Z _ => ?_
  obtain ⟨hg, he⟩ := respects A hA σ hs Z
  dsimp only
  rw [contra _ hg he, mul_zero]

private theorem matched (B : Matrix ι ι ℚ) (hg : Graph B) (σ : Perm ι)
    (hs : ∀ i, σ i ≠ i) (hm : ∀ i, σ (σ i) = i) :
    ∃ C, Graph C ∧ Agrees (allowed σ) B C ∧ C.det ≠ 0 := by
  suffices h : difference (keys σ) (fun Z => (edit B σ Z - 0).det) ≠ 0 by
    simpa only [sub_zero] using choose_bits B 0 hg σ hs h
  rw [det_difference]
  have eq : ∀ τ ∈ active σ,
      difference (keys σ) (fun Z => term (edit B σ Z - 0) τ) = term (edit B σ (keys σ)) τ :=
    fun τ ht => full_value B σ τ ht
  apply ne_of_eq_of_ne (sum_congr rfl (fun τ ht => congrArg (signQ τ * ·) (eq τ ht)))
  refine matching_nonzero _ (respects B hg σ hs _).1 σ hm fun i => ?_
  have mem : key (σ i) i ∈ keys σ := mem_image.mpr ⟨i, mem_univ _, rfl⟩
  simp [edit, mem, bit]

private theorem longer (B D : Matrix ι ι ℚ) (hg : Graph B) (σ : Perm ι)
    (hs : ∀ i, σ i ≠ i) (hm : ∀ i, σ (σ i) ≠ i) :
    ∃ C, Graph C ∧ Agrees (allowed σ) B C ∧ (C-D).det ≠ 0 := by
  apply choose_bits B D hg σ hs
  rw [det_difference]
  have he : (∑ τ ∈ active σ, signQ τ * difference (keys σ)
      (fun Z => term (edit B σ Z - D) τ)) = ∑ _ ∈ active σ, signQ σ := by
    exact sum_congr rfl fun τ ht => by rw [same_sign σ τ hm ht, full_affine B D σ τ hm ht, mul_one]
  have hn : (active σ).Nonempty := ⟨σ, mem_filter.mpr ⟨mem_univ _, Subset.rfl⟩⟩
  rw [he, sum_const, nsmul_eq_mul]
  have hcard : (active σ).card ≠ 0 := (card_pos.mpr hn).ne'
  refine mul_ne_zero (by exact_mod_cast hcard) ?_
  unfold signQ
  exact_mod_cast (Perm.sign σ).ne_zero

private theorem necessary (E : ι → ι → Prop) (t : ℕ) (B : Matrix ι ι ℚ)
    (hb : Graph B) (hg : Agrees E 0 B) (hr : t ≤ B.rank) :
    Covers E t := by
  obtain ⟨s, hc, hd⟩ := principal B hb.1
  by_contra h
  apply hd
  rw [Matrix.det_apply']
  apply sum_eq_zero
  intro σ _
  have hm : ¬ ∀ i : ↥s, E i.val (σ i).val :=
    fun cover => h ⟨s, σ, hr.trans hc.ge, cover⟩
  obtain ⟨i, hi⟩ := not_forall.mp hm
  rw [prod_eq_zero (mem_univ i) (by
    rw [Matrix.submatrix_apply, hb.1, hg _ _ hi]
    rfl)]
  simp

/-- Fix every other edge arbitrarily. The edges of one spanning
permutation suffice to obtain a nonsingular completion. -/
theorem complete (A : Matrix ι ι ℚ) (hA : Graph A)
    (σ : Perm ι) (hs : ∀ i, σ i ≠ i) :
    ∃ B, Graph B ∧ Agrees (fun i j => σ i = j ∨ σ j = i) A B ∧ B.det ≠ 0 := by
  exact assemble A hA σ hs (fun B hg ρ hf hm => matched B hg ρ hf hm)
    (fun B D hg ρ hf hm => longer B D hg ρ hf hm)

#print axioms complete

/-- The exact criterion for a possibly lower rank target. -/
theorem criterion (E : ι → ι → Prop) (hE : ∀ i j, E i j → E j i)
    (h0 : ∀ i, ¬ E i i) (t : ℕ) : Universal E t ↔ Covers E t := by
  constructor
  · intro h
    obtain ⟨B, hb, hg, hr⟩ := h 0 (by simp [Graph])
    exact necessary E t B hb hg hr
  · exact fun hc => readout_rank E t <| subset_lift E hE h0 t hc (fun B h σ hs => complete B h σ hs)

#print axioms criterion

/-- The all-zero input is already a complete test for the worst case. -/
theorem zero_test (E : ι → ι → Prop) (hE : ∀ i j, E i j → E j i)
    (h0 : ∀ i, ¬ E i i) (t : ℕ) :
    Universal E t ↔ ∃ B : Matrix ι ι ℚ, Graph B ∧ Agrees E 0 B ∧ t ≤ B.rank := by
  constructor
  · exact fun hu => hu 0 (by simp [Graph])
  · rintro ⟨B, hb, hg, hr⟩
    exact (criterion E hE h0 t).mpr (necessary E t B hb hg hr)

#print axioms zero_test

/-- Choose the readout coordinates before seeing the fixed edge values.
For every such input one completion makes the selected vector recoverable
from its neighbor sums, for *all* rational signals, after subtracting the
known contribution of vertices outside the selected set. -/
theorem readout (E : ι → ι → Prop) (hE : ∀ i j, E i j → E j i)
    (h0 : ∀ i, ¬ E i i) (t : ℕ) :
    Universal E t ↔ ∃ s : Finset ι, t ≤ s.card ∧
      ∀ A : Matrix ι ι ℚ, Graph A → ∃ B, Graph B ∧ Agrees E A B ∧
        Function.Bijective (B.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)).mulVec := by
  constructor
  · intro h
    exact subset_lift E hE h0 t ((criterion E hE h0 t).mp h)
      (fun B hg σ hs => complete B hg σ hs)
  · exact readout_rank E t

#print axioms readout

end FiniteMath.Verification.SymmetricPositions
