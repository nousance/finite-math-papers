module

public import FiniteMath.FiniteLaw.JSSPivotDefs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Sparse supports at a fixed cutoff

Maximize the sum of the two capped dimensions subject to an exponential
size budget. Adding any previously uncovered short relation consumes
one dimension and at most doubles the budget. The resulting supports
are small, or already witness all required missing dimensions.
-/

noncomputable section
namespace JSS

open Matrix

variable {q n : ℕ} [Fact q.Prime]

def pivotSupport {I : Type} [Fintype I] (x : I → ZMod q) : Finset I :=
  Finset.univ.filter (fun i => x i ≠ 0)

@[simp]
theorem mem_pivotSupport {I : Type} [Fintype I] {x : I → ZMod q} {i : I} :
    i ∈ pivotSupport x ↔ x i ≠ 0 := by
  simp [pivotSupport]

def LocalNull (A : Matrix (Fin n) (Fin n) (ZMod q)) (S : Finset (Fin n)) :
    Submodule (ZMod q) (Fin n → ZMod q) where
  carrier := {x | A *ᵥ x = 0 ∧ ∀ i ∉ S, x i = 0}
  zero_mem' := ⟨mulVec_zero A, fun _ _ => rfl⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨by rw [mulVec_add, hx.1, hy.1, add_zero], fun i hi => ?_⟩
    simp [hx.2 i hi, hy.2 i hi]
  smul_mem' := by
    intro c x hx
    refine ⟨by rw [mulVec_smul, hx.1, smul_zero], fun i hi => ?_⟩
    simp [hx.2 i hi]

def localDim (A : Matrix (Fin n) (Fin n) (ZMod q)) (S : Finset (Fin n)) : ℕ :=
  Module.finrank (ZMod q) (LocalNull A S)

def Catches (A : Matrix (Fin n) (Fin n) (ZMod q)) (S : Finset (Fin n)) (L : ℕ) : Prop :=
  ∀ x : Fin n → ZMod q, A *ᵥ x = 0 → (pivotSupport x).card ≤ L → ∀ i ∉ S, x i = 0

theorem rank_add_localDim_le (A : Matrix (Fin n) (Fin n) (ZMod q)) (S : Finset (Fin n)) :
    (A.submatrix id (fun x : S => x.val)).rank + localDim A S ≤ S.card := by
  let B := A.submatrix id (fun x : S => x.val)
  have hker (x : LocalNull A S) :
      (fun j : S => x.val j.val) ∈ LinearMap.ker B.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i
    calc
      _ = ∑ j : S, A i j.val * x.val j.val := rfl
      _ = ∑ j ∈ S, A i j * x.val j := Finset.sum_coe_sort S (fun j => A i j * x.val j)
      _ = ∑ j : Fin n, A i j * x.val j := by
        apply Finset.sum_subset (Finset.subset_univ S)
        intro j _ hj
        rw [x.property.2 j hj, mul_zero]
      _ = 0 := congrFun x.property.1 i
  let restr : LocalNull A S →ₗ[ZMod q] LinearMap.ker B.mulVecLin :=
    { toFun := fun x => ⟨fun j => x.val j.val, hker x⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective restr := by
    intro x y h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · exact congrFun (congrArg Subtype.val h) ⟨i, hi⟩
    · exact (x.property.2 i hi).trans (y.property.2 i hi).symm
  have hdim : localDim A S ≤ Module.finrank (ZMod q) (LinearMap.ker B.mulVecLin) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have hsum := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi, Fintype.card_coe] at hsum
  exact (Nat.add_le_add_left hdim _).trans hsum.le

theorem localDim_grow (A : Matrix (Fin n) (Fin n) (ZMod q)) (S : Finset (Fin n))
    (x : Fin n → ZMod q) (hx : A *ᵥ x = 0) {i : Fin n} (hi : i ∉ S) (hxi : x i ≠ 0) :
    localDim A S < localDim A (S ∪ pivotSupport x) := by
  apply Submodule.finrank_lt_finrank_of_lt
  constructor
  · intro y hy
    exact ⟨hy.1, fun j hj => hy.2 j (fun h => hj (Finset.mem_union_left _ h))⟩
  · intro h
    have hm : x ∈ LocalNull A (S ∪ pivotSupport x) := by
      refine ⟨hx, fun j hj => ?_⟩
      by_contra hz
      exact hj (Finset.mem_union_right _ (mem_pivotSupport.mpr hz))
    exact hxi ((h hm).2 i hi)

theorem catches_of_local_max (A : Matrix (Fin n) (Fin n) (ZMod q)) (S : Finset (Fin n))
    (t d W k : ℕ)
    (hb : S.card + t + W ≤ 2 ^ (min k (localDim A S) + d) * W)
    (hmax : ∀ U : Finset (Fin n), U.card + t + W ≤ 2 ^ (min k (localDim A U) + d) * W →
      min k (localDim A U) + d ≤ min k (localDim A S) + d)
    (hk : localDim A S < k) :
    Catches A S (W + S.card + t) := by
  intro x hx hw i hi
  by_contra hxi
  let U := S ∪ pivotSupport x
  have hg : localDim A S < localDim A U := localDim_grow A S x hx hi hxi
  have ht : min k (localDim A S) + d + 1 ≤ min k (localDim A U) + d := by omega
  have hbud : U.card + t + W ≤ 2 ^ (min k (localDim A U) + d) * W := by
    calc
      _ ≤ 2 * (S.card + t + W) := by
        have hcard : U.card ≤ S.card + (pivotSupport x).card := Finset.card_union_le _ _
        omega
      _ ≤ 2 * (2 ^ (min k (localDim A S) + d) * W) := Nat.mul_le_mul_left 2 hb
      _ = 2 ^ (min k (localDim A S) + d + 1) * W := by
        rw [pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right W (Nat.pow_le_pow_right (by decide) ht)
  have := hmax U hbud
  omega

theorem choose_pivot_supports (W k : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod q)) :
    ∃ (S T : Finset (Fin n)), S.card + T.card ≤ 2 ^ (2 * k) * W ∧
      (localDim Aᵀ S < k → Catches Aᵀ S (W + S.card + T.card)) ∧
      (localDim A T < k → Catches A T (W + S.card + T.card)) := by
  classical
  let score (p : Finset (Fin n) × Finset (Fin n)) :=
    min k (localDim Aᵀ p.1) + min k (localDim A p.2)
  let ok (p : Finset (Fin n) × Finset (Fin n)) :=
    p.1.card + p.2.card + W ≤ 2 ^ score p * W
  have h : (Finset.univ.filter ok).Nonempty := by
    refine ⟨(∅, ∅), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have h1 : 1 ≤ 2 ^ score (∅, ∅) := Nat.one_le_pow _ _ (by decide)
    simpa [ok] using Nat.mul_le_mul_right W h1
  obtain ⟨⟨S, T⟩, hST, hm⟩ := Finset.exists_max_image _ score h
  have hb := (Finset.mem_filter.mp hST).2
  have hmax (S' T' : Finset (Fin n)) (h' : ok (S', T')) :
      score (S', T') ≤ score (S, T) :=
    hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
  refine ⟨S, T, ?_, ?_, ?_⟩
  · have hn : score (S, T) ≤ 2 * k := by simp only [score]; omega
    exact (Nat.le_add_right _ W).trans (hb.trans
      (Nat.mul_le_mul_right W (Nat.pow_le_pow_right (by decide) hn)))
  · exact catches_of_local_max Aᵀ S T.card (min k (localDim A T)) W k hb
      (fun U => hmax U T)
  · rw [Nat.add_right_comm W S.card T.card]
    apply catches_of_local_max A T S.card (min k (localDim Aᵀ S)) W k
    · simpa only [ok, score, Nat.add_comm T.card S.card,
        Nat.add_comm (min k (localDim A T))] using hb
    · intro U hu
      have hu' : ok (S, U) := by
        simpa only [ok, score, Nat.add_comm U.card S.card,
          Nat.add_comm (min k (localDim A U))] using hu
      simpa only [score, Nat.add_comm (min k (localDim A U)),
        Nat.add_comm (min k (localDim A T))] using hmax S U hu'

end JSS
