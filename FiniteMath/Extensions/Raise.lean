module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Matrix.Basis

@[expose] public section

/-!
Finite check for the free diagonal argument. Over an arbitrary
field, an eligible change cuts the kernel by one coordinate. A leading
nonzero coordinate gives enough choices, and there is a way to read the
changed index and the increment using only the result.
-/

namespace DiagonalStep

open Matrix Module

variable {I K : Type*} [Fintype I] [LinearOrder I] [Field K]

/-- A coordinate that can be the first nonzero entry of a kernel vector. -/
def Leading (A : Matrix I I K) (i : I) : Prop :=
  ∃ x : I → K, A *ᵥ x = 0 ∧ x i ≠ 0 ∧ ∀ j < i, x j = 0

/-- A nonzero response to a unit input measured at that same position. -/
def Pin (A : Matrix I I K) (i : I) : Prop :=
  ∃ x : I → K, A *ᵥ x = Pi.single i 1 ∧ x i ≠ 0

def change (A : Matrix I I K) (i : I) (b : K) : Matrix I I K :=
  A + Matrix.single i i b

variable {A : Matrix I I K} {i : I} {b : K}

theorem test (A : Matrix I I K) (i : I) (b : K) (x : I → K) :
    change A i b *ᵥ x = A *ᵥ x + (b * x i) • Pi.single i 1 := by
  rw [change, add_mulVec, single_mulVec_eq]

omit [LinearOrder I] in
private theorem pair {A : Matrix I I K} (hs : A.IsSymm) {x : I → K}
    (hx : A *ᵥ x = 0) (y : I → K) : x ⬝ᵥ A *ᵥ y = 0 := by
  have h := dotProduct_transpose_mulVec A x y
  rw [hs.eq, hx, dotProduct_zero] at h
  exact h

/-- A coordinate of a solution of a system in the new matrix can be read
by pairing the new right-hand side with a kernel vector of the source. -/
theorem recover_value (hs : A.IsSymm) {x : I → K} (hx : A *ᵥ x = 0)
    (y : I → K) :
    x ⬝ᵥ change A i b *ᵥ y = b * y i * x i := by
  rw [test, dotProduct_add, pair hs hx, zero_add, dotProduct_smul,
    dotProduct_single, mul_one, smul_eq_mul]

/-- Exact kernel identity, with no assumption on the characteristic. -/
theorem cut (hs : A.IsSymm) (hi : Leading A i) (hb : b ≠ 0) (y : I → K) :
    change A i b *ᵥ y = 0 ↔ A *ᵥ y = 0 ∧ y i = 0 := by
  obtain ⟨x, hx, hxi, _⟩ := hi
  constructor
  · intro hy
    have he := recover_value (i := i) (b := b) hs hx y
    rw [hy, dotProduct_zero] at he
    have hz := (mul_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right hxi)).resolve_left hb
    exact ⟨by simpa [test, hz] using hy, hz⟩
  · rintro ⟨hy, hz⟩
    simp [test, hy, hz]

/-- The new matrix has rank exactly one greater. -/
theorem raise_rank (hs : A.IsSymm) (hi : Leading A i) (hb : b ≠ 0) :
    (change A i b).rank = A.rank + 1 := by
  let p : (I → K) →ₗ[K] K := LinearMap.proj i
  have inter : (change A i b).mulVecLin.ker = A.mulVecLin.ker ⊓ p.ker := by
    ext x
    simp only [Submodule.mem_inf, LinearMap.mem_ker, mulVecLin_apply]
    exact cut hs hi hb x
  have strict : (change A i b).mulVecLin.ker < A.mulVecLin.ker := by
    rw [inter]
    refine lt_of_le_of_ne inf_le_left ?_
    obtain ⟨x, hx, hxi, _⟩ := hi
    intro heq
    have hx' : x ∈ A.mulVecLin.ker ⊓ p.ker := by
      rw [heq]
      exact LinearMap.mem_ker.mpr hx
    exact hxi (LinearMap.mem_ker.mp hx'.2)
  have less := Submodule.finrank_lt_finrank_of_lt strict
  have h₁ := A.mulVecLin.finrank_range_add_finrank_ker
  have h₂ := (change A i b).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin] at h₁ h₂
  have h₃ := p.finrank_range_add_finrank_ker
  have h₄ := p.range.finrank_le
  rw [finrank_self] at h₄
  have h₅ := A.mulVecLin.ker.finrank_sup_add_finrank_inf_eq p.ker
  rw [← inter] at h₅
  have h₆ := (A.mulVecLin.ker ⊔ p.ker).finrank_le
  omega

/-- At least the nullity many coordinates qualify, by projecting the kernel.
The first nonzero coordinate of a vector would detect it. -/
theorem many (A : Matrix I I K) :
    Fintype.card I - A.rank ≤ Nat.card {i // Leading A i} := by
  classical
  let p : A.mulVecLin.ker →ₗ[K] ({i // Leading A i} → K) :=
    { toFun := fun x i => x.val i.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective p := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have hz := LinearMap.mem_ker.mp hx
    change x = 0
    apply Subtype.ext
    change x.val = 0
    by_contra hn
    let s := Finset.univ.filter (fun i => x.val i ≠ 0)
    have hs : s.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i := s.min' hs
    have hi : x.val i ≠ 0 := (Finset.mem_filter.mp (s.min'_mem hs)).2
    have first : Leading A i := by
      refine ⟨x.val, LinearMap.mem_ker.mp x.property, hi, ?_⟩
      intro j hj
      by_contra hj'
      exact hj.not_ge (s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj'⟩))
    exact hi (congrFun hz ⟨i, first⟩)
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  have dim := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Nat.card_eq_fintype_card]
  rw [finrank_range_mulVecLin, finrank_pi] at dim
  rw [finrank_pi] at bound
  omega

/-- The first pin in the target identifies the index. The response there
also determines the increment, even if the old alphabet has many letters. -/
theorem read_back (hs : A.IsSymm) (hi : Leading A i) (hb : b ≠ 0)
    (old : ∀ j < i, ¬ Pin A j) :
    Pin (change A i b) i ∧
    (∀ j < i, ¬ Pin (change A i b) j) ∧
    (∀ y, change A i b *ᵥ y = Pi.single i 1 → b * y i = 1) := by
  obtain ⟨x, hx, hxi, hpre⟩ := hi
  have rev (y : I → K) (j : I) (hy : change A i b *ᵥ y = Pi.single j 1) :
      x j = b * y i * x i := by
    have h := recover_value (i := i) (b := b) hs hx y
    rw [hy, dotProduct_single, mul_one] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · have h : b * x i ≠ 0 := mul_ne_zero hb hxi
    refine ⟨(b * x i)⁻¹ • x, ?_, ?_⟩
    · rw [mulVec_smul, test, hx, zero_add, inv_smul_smul₀ h]
    · rw [Pi.smul_apply, smul_eq_mul]
      exact mul_ne_zero (inv_ne_zero h) hxi
  · rintro j hj ⟨y, hy, hyj⟩
    have h := rev y j hy
    rw [hpre j hj] at h
    have hzi := (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right hxi)).resolve_left hb
    exact old j hj ⟨y, by simpa [test, hzi] using hy, hyj⟩
  · intro y hy
    apply mul_right_cancel₀ hxi
    rw [one_mul]
    exact (rev y i hy).symm

theorem unique_step {A' : Matrix I I K} {j : I} {c : K}
    (hs : A.IsSymm) (hi : Leading A i) (hb : b ≠ 0)
    (old : ∀ l < i, ¬ Pin A l)
    (hs' : A'.IsSymm) (hj : Leading A' j) (hc : c ≠ 0)
    (old' : ∀ l < j, ¬ Pin A' l)
    (eq : change A i b = change A' j c) :
    i = j ∧ b = c ∧ A = A' := by
  obtain ⟨h, before, back⟩ := read_back hs hi hb old
  obtain ⟨h', before', back'⟩ := read_back hs' hj hc old'
  rw [← eq] at h' before' back'
  have same := le_antisymm (le_of_not_gt (fun hlt => before j hlt h'))
    (le_of_not_gt (fun hlt => before' i hlt h))
  subst j
  obtain ⟨y, hy, hyi⟩ := h
  have value : b = c := mul_right_cancel₀ hyi ((back y hy).trans (back' y hy).symm)
  subst c
  exact ⟨rfl, rfl, add_right_cancel eq⟩

end DiagonalStep
