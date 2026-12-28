module

public import FiniteMath.ExactWalk.FourthBasis

@[expose] public section

/-!
# Summing nonnegative products over binary characters

A spanning list determines every character by a tuple of signs. Summing
over all sign patterns on this list gives a factored upper bound. There
is no multiplicity cost since the map of characters is injective.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {F R : Type}

private def decodeFourth (b : Bit) : ℂ := if b = 0 then 1 else -1

private def encodeFourth (z : ℂ) : Bit := if z = 1 then 0 else 1

lemma fourth_sign (χ : AddChar (F → Bit) ℂ) (v : F → Bit) :
    χ v = 1 ∨ χ v = -1 := by
  apply sq_eq_one_iff.mp
  rw [sq, ← AddChar.map_add_eq_mul, show v + v = 0 from funext fun _ => bit_add_self _,
    AddChar.map_zero_eq_one]

private lemma decode_encode (χ : AddChar (F → Bit) ℂ) (v : F → Bit) :
    decodeFourth (encodeFourth (χ v)) = χ v := by
  rcases fourth_sign χ v with h | h <;> norm_num [decodeFourth, encodeFourth, h]

private lemma fourth_bitSum {I : Type} [Fintype I] (a : I → F → Bit) (x : I → Bit)
    {χ ψ : AddChar (F → Bit) ℂ}
    (h : (fun i => encodeFourth (χ (a i))) = (fun i => encodeFourth (ψ (a i)))) :
    χ (bitSum a x) = ψ (bitSum a x) := by
  rw [bitSum, char_sum, char_sum]
  refine prod_congr rfl fun i _ => ?_
  have he := congrArg decodeFourth (congrFun h i)
  rw [decode_encode, decode_encode] at he
  rw [AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow, he]

private lemma fourth_expand {I : Type} (S : Finset I) (a : I → ℂ → ℝ) :
    (∑ x : S → Bit, ∏ i : S, a i (decodeFourth (x i))) =
      ∏ i ∈ S, (a i 1 + a i (-1)) := by
  rw [← Fintype.prod_sum (fun (i : S) (b : Bit) => a i (decodeFourth b)),
    S.prod_subtype (F := inferInstanceAs (Fintype ↥S)) (fun _ => Iff.rfl)]
  simp [sum_bits, decodeFourth]

variable [Fintype F]

/-- Replace a sum over characters by independent sums in the two spanning blocks. -/
theorem fourth_product {D : Finset F} {J : Finset R} {d : R → F → Bit}
    (h : fourthSpans D J d) (a : F → ℂ → ℝ) (b : R → ℂ → ℝ)
    (ha : ∀ i z, 0 ≤ a i z) (hb : ∀ j z, 0 ≤ b j z) :
    (∑ χ : AddChar (F → Bit) ℂ,
      (∏ i ∈ D, a i (χ (Pi.single i 1))) * ∏ j ∈ J, b j (χ (d j))) ≤
    (∏ i ∈ D, (a i 1 + a i (-1))) * ∏ j ∈ J, (b j 1 + b j (-1)) := by
  let c (i : D) : F → Bit := Pi.single (i : F) 1
  let e (j : J) : F → Bit := d j
  let code (χ : AddChar (F → Bit) ℂ) : (D → Bit) × (J → Bit) :=
    (fun i => encodeFourth (χ (c i)), fun j => encodeFourth (χ (e j)))
  have inj : Function.Injective code := by
    intro χ ψ he
    apply AddChar.ext
    intro v
    obtain ⟨x, y, rfl⟩ := h v
    rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    exact congrArg₂ (· * ·) (fourth_bitSum c x (congrArg Prod.fst he))
      (fourth_bitSum e y (congrArg Prod.snd he))
  let A (r : (D → Bit) × (J → Bit)) :=
    (∏ i : D, a i (decodeFourth (r.1 i))) * ∏ j : J, b j (decodeFourth (r.2 j))
  calc
    _ = ∑ r ∈ univ.image code, A r := by
      rw [sum_image inj.injOn]
      apply sum_congr rfl
      intro χ _
      rw [D.prod_subtype (F := inferInstanceAs (Fintype ↥D)) (fun _ => Iff.rfl),
        J.prod_subtype (F := inferInstanceAs (Fintype ↥J)) (fun _ => Iff.rfl)]
      simp only [A, code, decode_encode, c, e]
    _ ≤ ∑ r, A r := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      mul_nonneg (prod_nonneg fun _ _ => ha _ _) (prod_nonneg fun _ _ => hb _ _)
    _ = _ := by
      rw [Fintype.sum_prod_type, ← fourth_expand D, ← fourth_expand J, sum_mul]
      simp only [A, mul_sum]

end LazyWalk.Exact
