module

public import Review.ExpansionProof.CoreCopies
public import Review.ExpansionProof.SupportBinomial

@[expose] public section

/-! # The sign count for a normalized pivot equation -/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Finset
open scoped Classical

open Function Core Tikhomirov.Rogozin

/-! Each output equation is tested on its free inputs and one extra
sign for the output. Projecting accepted words to those coordinates is
injective since the free coordinates alone determine a word. -/

private theorem bsum_eq_half {ι : Type*} [Fintype ι] (a : ι → ℝ) (x : ι → Bool)
    (h : ∑ i, a i * Core.sign (x i) = 0) :
    bsum a x = (∑ i, a i) / 2 := by
  have he : ∑ i, a i * Core.sign (x i) = 2 * bsum a x - ∑ i, a i := by
    rw [bsum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    cases x i <;> simp [Core.sign, FiniteMath.Review.ExpansionGeometry.sign]
    ring
  linarith only [he, h]

/-- Sperner's bound for a signed equation, allowing unrestricted extra
coordinates. Those extra signs are first fixed by grouping the outcomes. -/
theorem card_le_choose_of_zero_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (A : Finset ι) (hA : A.Nonempty) (ha : ∀ i ∈ A, a i ≠ 0)
    (T : Finset (ι → Bool)) (hT : ∀ x ∈ T, ∑ i, a i * Core.sign (x i) = 0) :
    T.card ≤ A.card.choose (A.card/2) * 2^(Fintype.card ι - A.card) := by
  obtain ⟨i, hi, hmin⟩ := exists_min_image A (fun j => |a j|) hA
  have hr := abs_pos.mpr (ha i hi)
  let r (x : ι → Bool) (j : ↥(Aᶜ : Finset ι)) := x j
  have hm : ∀ x ∈ T, r x ∈ univ := fun _ _ => mem_univ _
  refine (card_le_mul_card_image_of_maps_to hm (A.card.choose (A.card/2)) ?_).trans_eq ?_
  · intro y _
    refine card_le_choose_of_agree_off A hmin ((∑ i, a i) / 2) _ ?_ ?_
    · intro u hu v hv j hj
      let j' : ↥(Aᶜ : Finset ι) := ⟨j, mem_compl.mpr hj⟩
      exact congrFun ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) j'
    · intro x hx
      rw [bsum_eq_half a x (hT x (mem_filter.mp hx).1)]
      exact ⟨le_rfl, lt_add_of_pos_right _ hr⟩
  · rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, card_compl]

namespace Pivot

variable {m k : ℕ} {V : Core.Space m}

def used (f : (Fin k → ℝ) →ₗ[ℝ] ℝ) : Finset (Fin k) :=
  univ.filter fun j => f (Pi.single j 1) ≠ 0

private def coefficient (f : (Fin k → ℝ) →ₗ[ℝ] ℝ) : Option (Fin k) → ℝ
  | none => -1
  | some j => f (Pi.single j 1)

private def extended (P : Chart V k) (i : Fin m) (x : Fin m → Bool) : Option (Fin k) → Bool
  | none => x i
  | some j => x (P.idx j)

private theorem extended_injective (P : Chart V k) (i : Fin m) :
    Set.InjOn (extended P i) (accepted V : Set (Fin m → Bool)) := by
  intro x hx y hy h
  exact P.project_inj hx hy (funext fun j => congrFun h (some j))

private theorem extended_zero (P : Chart V k) (i : Fin m)
    (x : Fin m → Bool) (hx : x ∈ accepted V) :
    ∑ j, coefficient (P.form i) j * Core.sign (extended P i x j) = 0 := by
  have he : P.form i (signs (P.project x)) = Core.sign (x i) := by
    rw [P.form_apply, ← P.read_signs x (mem_accepted.mp hx), LinearEquiv.symm_apply_apply]
    rfl
  rw [Fintype.sum_option]
  change -1 * Core.sign (x i) +
    (∑ j, P.form i (Pi.single j 1) * signs (P.project x) j) = 0
  simp_rw [mul_comm (P.form i _)]
  rw [← form_sum, he]
  ring

/-- Including the pivot itself gives a length of one plus the number of
nonzero coefficients of the output form. -/
theorem chart_count (P : Chart V k) (i : Fin m) :
    let s := (used (P.form i)).card + 1
    (accepted V).card ≤ s.choose (s/2) * 2^(k+1-s) := by
  let A := insert none ((used (P.form i)).image some)
  have hA : A.Nonempty := ⟨none, mem_insert_self ..⟩
  have hcard : A.card = (used (P.form i)).card + 1 := by
    unfold A
    rw [card_insert_of_notMem (by simp), card_image_of_injective _ (Option.some_injective _)]
  have ha : ∀ j ∈ A, coefficient (P.form i) j ≠ 0 := by
    rintro (_ | j) hj
    · simp [coefficient]
    · simpa [A, used, coefficient] using hj
  rw [← card_image_of_injOn (extended_injective P i)]
  refine (card_le_choose_of_zero_sum _ A hA ha _ ?_).trans_eq ?_
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact extended_zero P i y hy
  · simp only [hcard, Fintype.card_option, Fintype.card_fin]

end Pivot

end FiniteMath.Boundary.Expansion
end
