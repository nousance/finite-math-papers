module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval

@[expose] public section

/-! # Counting sums in a lattice coset (first half of the proof of Lemma 7.4)

`S ⊆ [0,m]^d` lies in one coset of a subgroup `Λ` of finite index in `ℤ^d`, and `Λ`
contains `d` rationally spanning vectors `W_k` with entries in `{-1,0,1}`. Translating
`S` by one representative `t_κ ∈ W[0,1)^d` of each class `κ` of `ℤ^d/Λ` is injective and
lands in a box with `m+d` integers per coordinate, so `|S| [ℤ^d : Λ] ≤ (m+d)^d`. -/

noncomputable section
namespace FiniteMath.SymmNaming
open Finset
open scoped Classical

variable {d : ℕ}

/-- Every integer vector differs by an element of the integer span of `W` from a point of
`W[0,1)^d`. -/
theorem rep_exists (W : Fin d → Fin d → ℤ)
    (hspan : Submodule.span ℚ (Set.range fun k i => (W k i : ℚ)) = ⊤) (x : Fin d → ℤ) :
    ∃ t : Fin d → ℤ, ∃ l : Fin d → ℚ, (∀ k, 0 ≤ l k ∧ l k < 1) ∧
      (fun i => (t i : ℚ)) = ∑ k, l k • (fun i => (W k i : ℚ)) ∧
      ∃ n : Fin d → ℤ, x - t = ∑ k, n k • W k := by
  have hx : (fun i => (x i : ℚ)) ∈ Submodule.span ℚ (Set.range fun k i => (W k i : ℚ)) := by
    rw [hspan]; trivial
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hx
  refine ⟨x - ∑ k, ⌊μ k⌋ • W k, fun k => Int.fract (μ k),
    fun k => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, fun k => ⌊μ k⌋, by abel⟩
  funext i
  have := congrFun hμ i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, zsmul_eq_mul] at this ⊢
  push_cast
  rw [← this, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Int.self_sub_floor]; simp only [Pi.mul_apply, Pi.intCast_apply]; push_cast; ring

/-- One coordinate of `z + t` with `z ∈ [0,m]` and `t ∈ W[0,1)^d` takes at most `m + d`
integer values, when row `i` of `W` is not zero. -/
theorem coord_bound (W : Fin d → Fin d → ℤ) (hW : ∀ k i, W k i = -1 ∨ W k i = 0 ∨ W k i = 1)
    (i : Fin d) (hrow : ∃ k, W k i ≠ 0) (m : ℕ) :
    ∃ a : ℤ, ∀ (z t : ℤ) (l : Fin d → ℚ), (∀ k, 0 ≤ l k ∧ l k < 1) →
      (t : ℚ) = ∑ k, l k * W k i → 0 ≤ z → z ≤ m → a ≤ z + t ∧ z + t ≤ a + m + d - 1 := by
  set Neg := univ.filter fun k => W k i = -1
  set Pos := univ.filter fun k => W k i = 1
  have hdisj : Disjoint Neg Pos := by
    rw [Finset.disjoint_filter]; intro k _ h1 h2; rw [h1] at h2; norm_num at h2
  have hnp : Neg.card + Pos.card ≤ d := by
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa using Finset.card_le_univ (Neg ∪ Pos)
  have hrow' : 1 ≤ Neg.card + Pos.card := by
    obtain ⟨k, hk⟩ := hrow
    rcases hW k i with h | h | h
    · have : k ∈ Neg := by simp [Neg, h]
      have := Finset.card_pos.mpr ⟨k, this⟩; omega
    · exact absurd h hk
    · have : k ∈ Pos := by simp [Pos, h]
      have := Finset.card_pos.mpr ⟨k, this⟩; omega
  refine ⟨if 1 ≤ Neg.card then -(Neg.card : ℤ) + 1 else 0, ?_⟩
  intro z t l hl ht hz0 hzm
  have hsplit : ∑ k, l k * W k i = ∑ k ∈ Pos, l k - ∑ k ∈ Neg, l k := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases hW k i with h | h | h <;> simp [h]
  set P := ∑ k ∈ Pos, l k
  set N := ∑ k ∈ Neg, l k
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun k _ => (hl k).1
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun k _ => (hl k).1
  have hlt : ∀ F : Finset (Fin d), 1 ≤ F.card → ∑ k ∈ F, l k < F.card := by
    intro F hF
    have hne : F.Nonempty := Finset.card_pos.mp hF
    calc ∑ k ∈ F, l k < ∑ _k ∈ F, (1:ℚ) := Finset.sum_lt_sum_of_nonempty hne fun k _ => (hl k).2
      _ = F.card := by simp
  have hzero : ∀ F : Finset (Fin d), F.card = 0 → ∑ k ∈ F, l k = 0 := by
    intro F hF; rw [Finset.card_eq_zero.mp hF, Finset.sum_empty]
  have hx : ((z + t : ℤ) : ℚ) = z + P - N := by push_cast; rw [ht, hsplit]; ring
  have L1 : 1 ≤ Neg.card → -(Neg.card : ℤ) < z + t := by
    intro h
    have := hlt Neg h
    have hq : (-(Neg.card : ℤ) : ℚ) < ((z + t : ℤ) : ℚ) := by
      rw [hx]; push_cast
      have : (0:ℚ) ≤ z := by exact_mod_cast hz0
      linarith
    exact_mod_cast hq
  have L2 : Neg.card = 0 → 0 ≤ z + t := by
    intro h
    have := hzero Neg h
    have hq : (0 : ℚ) ≤ ((z + t : ℤ) : ℚ) := by
      rw [hx]
      have : (0:ℚ) ≤ z := by exact_mod_cast hz0
      linarith
    exact_mod_cast hq
  have U1 : 1 ≤ Pos.card → z + t < m + Pos.card := by
    intro h
    have := hlt Pos h
    have hq : ((z + t : ℤ) : ℚ) < ((m + Pos.card : ℤ) : ℚ) := by
      rw [hx]; push_cast
      have : (z:ℚ) ≤ m := by exact_mod_cast hzm
      linarith
    exact_mod_cast hq
  have U2 : Pos.card = 0 → z + t ≤ m := by
    intro h
    have := hzero Pos h
    have hq : ((z + t : ℤ) : ℚ) ≤ ((m : ℤ) : ℚ) := by
      rw [hx]; push_cast
      have : (z:ℚ) ≤ m := by exact_mod_cast hzm
      linarith
    exact_mod_cast hq
  split_ifs with hn <;> constructor <;>
    first
    | (have := L1 hn; omega)
    | (rcases Nat.eq_zero_or_pos Pos.card with hp | hp
       · have := U2 hp; omega
       · have := U1 hp; omega)
    | (have := L2 (by omega); omega)

/-- Rows of a rationally spanning family are not zero. -/
theorem row_ne (W : Fin d → Fin d → ℤ)
    (hspan : Submodule.span ℚ (Set.range fun k i => (W k i : ℚ)) = ⊤) (i : Fin d) :
    ∃ k, W k i ≠ 0 := by
  by_contra h
  push_neg at h
  have hle : Submodule.span ℚ (Set.range fun k i => (W k i : ℚ)) ≤
      LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin d => ℚ) i) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    simp [h k]
  rw [hspan] at hle
  have : (Pi.single i (1:ℚ) : Fin d → ℚ) ∈ LinearMap.ker (LinearMap.proj (R := ℚ)
      (φ := fun _ : Fin d => ℚ) i) := hle trivial
  simp at this

/-- `|S| [ℤ^d : Λ] ≤ (m+d)^d` for `S ⊆ [0,m]^d` in one coset of `Λ`, when `Λ` contains
rationally spanning vectors with entries in `{-1,0,1}`. -/
theorem sums_count {m : ℕ} (Λ : AddSubgroup (Fin d → ℤ)) (hfin : Λ.FiniteIndex)
    (W : Fin d → Fin d → ℤ) (hW : ∀ k i, W k i = -1 ∨ W k i = 0 ∨ W k i = 1)
    (hWΛ : ∀ k, W k ∈ Λ)
    (hspan : Submodule.span ℚ (Set.range fun k i => (W k i : ℚ)) = ⊤)
    (S : Finset (Fin d → ℤ)) (z₀ : Fin d → ℤ) (hS : ∀ z ∈ S, ∀ i, 0 ≤ z i ∧ z i ≤ m)
    (hSΛ : ∀ z ∈ S, z - z₀ ∈ Λ) :
    S.card * Λ.index ≤ (m + d) ^ d := by
  have : Finite ((Fin d → ℤ) ⧸ Λ) := AddSubgroup.finite_quotient_of_finiteIndex
  let _ := Fintype.ofFinite ((Fin d → ℤ) ⧸ Λ)
  choose xr hxr using fun κ : (Fin d → ℤ) ⧸ Λ => QuotientAddGroup.mk_surjective κ
  choose t l hl ht n hn using fun κ => rep_exists W hspan (xr κ)
  have hmk : ∀ κ, ((t κ : Fin d → ℤ) : (Fin d → ℤ) ⧸ Λ) = κ := by
    intro κ
    conv_rhs => rw [← hxr κ]
    rw [QuotientAddGroup.eq]
    have : xr κ - t κ ∈ Λ := by
      rw [hn κ]
      exact AddSubgroup.sum_mem _ fun k _ => AddSubgroup.zsmul_mem _ (hWΛ k) _
    have e : -t κ + xr κ = xr κ - t κ := by abel
    rw [e]; exact this
  choose a ha using fun i => coord_bound W hW i (row_ne W hspan i) m
  let T := Fintype.piFinset fun i => Finset.Icc (a i) (a i + m + d - 1)
  let F : (Fin d → ℤ) × ((Fin d → ℤ) ⧸ Λ) → (Fin d → ℤ) := fun p => p.1 + t p.2
  have hmaps : Set.MapsTo F ↑(S ×ˢ (univ : Finset ((Fin d → ℤ) ⧸ Λ))) ↑T := by
    rintro ⟨z, κ⟩ hp
    rw [Finset.mem_coe, Finset.mem_product] at hp
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    have hti : ((t κ i : ℤ) : ℚ) = ∑ k, l κ k * W k i := by
      have := congrFun (ht κ) i
      simpa [Finset.sum_apply] using this
    obtain ⟨h1, h2⟩ := ha i (z i) (t κ i) (l κ) (hl κ) hti (hS z hp.1 i).1 (hS z hp.1 i).2
    exact Finset.mem_Icc.mpr ⟨h1, h2⟩
  have hinj : Set.InjOn F ↑(S ×ˢ (univ : Finset ((Fin d → ℤ) ⧸ Λ))) := by
    rintro ⟨z, κ⟩ hp ⟨z', κ'⟩ hp' e
    rw [Finset.mem_coe, Finset.mem_product] at hp hp'
    simp only [F] at e
    have hzz : z - z' ∈ Λ := by
      have := Λ.sub_mem (hSΛ z hp.1) (hSΛ z' hp'.1)
      simpa using this
    have hκ : κ = κ' := by
      rw [← hmk κ, ← hmk κ', QuotientAddGroup.eq]
      have : -t κ + t κ' = z - z' := by
        have : t κ' = z + t κ - z' := by rw [e]; abel
        rw [this]; abel
      rw [this]; exact hzz
    subst hκ
    have : z = z' := by
      have := congrArg (· - t κ) e
      simpa using this
    rw [this]
  calc S.card * Λ.index = (S ×ˢ (univ : Finset ((Fin d → ℤ) ⧸ Λ))).card := by
        rw [Finset.card_product, Finset.card_univ, AddSubgroup.index_eq_card,
          Nat.card_eq_fintype_card]
    _ ≤ T.card := Finset.card_le_card_of_injOn F hmaps hinj
    _ = (m + d) ^ d := by
        rw [Fintype.card_piFinset]
        have : ∀ i, (Finset.Icc (a i) (a i + m + d - 1)).card = m + d := by
          intro i; rw [Int.card_Icc]; omega
        simp [this]

end FiniteMath.SymmNaming
