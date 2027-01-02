module

public import Review.NearFair.Analytic.CircuitClassification

@[expose] public section

/-! # The quarter-cube bound on arbitrary selected coordinates -/

namespace FiniteMath.NearFair.Analytic

open Finset Tikhomirov Matrix
open _root_.NearFair
open scoped Classical

noncomputable section

def RealZeroPattern {m : ℕ} (a : Fin m → ℝ) (x : Fin m → Bool) : Prop :=
  (∑ i, a i * signReal (x i)) = 0

theorem sum_split_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    (∑ k, f k) = f i + f j + ∑ k ∈ (univ.erase i).erase j, f k := by
  have hi := sum_erase_add (univ : Finset ι) f (mem_univ i)
  have hj := sum_erase_add ((univ : Finset ι).erase i) f
    (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)
  linarith only [hi, hj]

theorem realZeroPattern_restriction_injective {m : ℕ} (a : Fin m → ℝ)
    {i j : Fin m} (hi : a i ≠ 0) (hj : a j ≠ 0) (hab : |a i| ≠ |a j|) :
    Function.Injective
      (fun x : {x : Fin m → Bool // RealZeroPattern a x} =>
        fun k : {k : Fin m // k ∉ ({i, j} : Finset (Fin m))} => x.val k) := by
  classical
  have hij : i ≠ j := by intro h; exact hab (by rw [h])
  intro x y htail
  have htail' : ∀ k, k ∈ (univ.erase i).erase j → x.val k = y.val k := by
    intro k hk
    have hk' : k ∉ ({i, j} : Finset (Fin m)) := by
      simp only [mem_erase, mem_univ, and_true] at hk
      simp only [mem_insert, mem_singleton]
      tauto
    exact congrFun htail ⟨k, hk'⟩
  have hrest : (∑ k ∈ (univ.erase i).erase j, a k * signReal (x.val k)) =
      ∑ k ∈ (univ.erase i).erase j, a k * signReal (y.val k) := by
    apply sum_congr rfl
    intro k hk
    rw [htail' k hk]
  have hx := x.property
  have hy := y.property
  unfold RealZeroPattern at hx hy
  rw [sum_split_two _ hij] at hx hy
  have hp : (x.val i, x.val j) = (y.val i, y.val j) :=
    weighted_sign_pair_injective_of_abs_ne hi hj hab (by linarith only [hx, hy, hrest])
  apply Subtype.ext
  funext k
  by_cases hki : k = i
  · subst k
    exact congrArg Prod.fst hp
  · by_cases hkj : k = j
    · subst k
      exact congrArg Prod.snd hp
    · exact htail' k (mem_erase.mpr ⟨hkj, mem_erase.mpr ⟨hki, mem_univ k⟩⟩)

theorem realZeroPattern_card_le {m : ℕ} (a : Fin m → ℝ)
    {i j : Fin m} (hi : a i ≠ 0) (hj : a j ≠ 0) (hab : |a i| ≠ |a j|) :
    ((univ : Finset (Fin m → Bool)).filter (RealZeroPattern a)).card ≤ 2 ^ (m - 2) := by
  classical
  have hij : i ≠ j := by intro h; exact hab (by rw [h])
  have hc : Fintype.card {k : Fin m // k ∉ ({i, j} : Finset (Fin m))} = m - 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    simp [hij]
  have h := Fintype.card_le_of_injective _ (realZeroPattern_restriction_injective a hi hj hab)
  simpa only [Fintype.card_subtype, Fintype.card_fun, Fintype.card_bool, hc] using h

/-- The union need only range over a finite family of cube subsets; no union
over the real relation coefficients is required. -/
theorem unequal_relation_small_cube {m n : ℕ} (W : Fin m → Fin n → Bool)
    (h : HasUnequalMagnitudeRelation W) :
    ∃ S : Finset (Fin m → Bool), S.card ≤ 2 ^ (m - 2) ∧
      ∀ j, (fun i => W i j) ∈ S := by
  classical
  obtain ⟨a, ha, i, j, hi, hj, hab⟩ := h
  refine ⟨univ.filter (RealZeroPattern a), realZeroPattern_card_le a hi hj hab, ?_⟩
  intro l
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  simpa only [RealZeroPattern, signReal, signMatrixRect] using ha l

end

end FiniteMath.NearFair.Analytic
