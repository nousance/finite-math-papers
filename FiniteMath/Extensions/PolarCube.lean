module

public import FiniteMath.Extensions.Polar

@[expose] public section

/-! The standard cube and the integer lattice give the leading constant two. -/

namespace TernaryProduct

open Module
open scoped Classical

noncomputable section

def cube (I : Type*) := {x : I → ℝ | ∀ i, -1 ≤ x i ∧ x i ≤ 1}
def grid (I : Type*) := {x : I → ℝ | ∀ i, ∃ z : ℤ, x i = z}

variable {I : Type*} [Fintype I]

omit [Fintype I] in
theorem cube_symm (x : I → ℝ) (hx : x ∈ cube I) : -x ∈ cube I := by
  intro i
  obtain ⟨l, h⟩ := hx i
  rw [Pi.neg_apply]
  constructor <;> linarith

omit [Fintype I] in
private theorem point (i : I) : Pi.single i (1 : ℝ) ∈ cube I ∩ grid I := by
  constructor
  · intro j
    by_cases h : j = i <;> simp [h]
  · intro j
    by_cases h : j = i
    · exact ⟨1, by simp [h]⟩
    · exact ⟨0, by simp [h]⟩

private def sign (b : Bool) : ℝ := if b then 1 else -1

private theorem ray (i : I) (b : Bool) :
    Pi.single i (sign b) ∈ polar (cube I) ∩ dual (grid I) := by
  constructor
  · intro x hx
    rw [dotProduct_single]
    obtain ⟨l, h⟩ := hx i
    cases b <;> simp [sign] <;> linarith
  · intro x hx
    obtain ⟨z, hz⟩ := hx i
    rw [dotProduct_single, hz]
    cases b
    · exact ⟨-z, by simp [sign]⟩
    · exact ⟨z, by simp [sign]⟩

private def axis : Option (I × Bool) → ↥(polar (cube I) ∩ dual (grid I))
  | none => ⟨0, fun x _ => by simp, fun x _ => ⟨0, by simp⟩⟩
  | some (i, b) => ⟨Pi.single i (sign b), ray i b⟩

private theorem axis_injective : Function.Injective (axis (I := I)) := by
  rintro (_ | ⟨i, b⟩) (_ | ⟨j, c⟩) he
  · rfl
  · have e := congrFun (congrArg Subtype.val he) j
    cases c <;> simp [axis, sign] at e
  · have e := congrFun (congrArg Subtype.val he) i
    cases b <;> simp [axis, sign] at e
  · have e := congrFun (congrArg Subtype.val he) i
    by_cases hij : i = j
    · subst j
      cases b <;> cases c <;> norm_num [axis, sign] at e <;> rfl
    · cases b <;> simp [axis, sign, hij] at e

private def word (v : I → Fin 3) : ↥(cube I ∩ grid I) := by
  refine ⟨fun i => ((v i).val : ℝ) - 1, ?_, ?_⟩
  · intro i
    have h : ((v i).val : ℝ) ≤ 2 := by
      exact_mod_cast (show (v i).val ≤ 2 by omega)
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (v i).val]
  · intro i
    exact ⟨(v i).val - (1 : ℤ), by simp⟩

omit [Fintype I] in
private theorem word_injective : Function.Injective (word (I := I)) := by
  intro x y h
  funext i
  apply Fin.ext
  have e := congrFun (congrArg Subtype.val h) i
  exact_mod_cast (sub_left_inj.mp
    (show ((x i).val : ℝ) - 1 = (y i).val - 1 from e))

theorem cube_spans (I : Type*) [Fintype I] :
    Submodule.span ℝ (cube I ∩ grid I) = ⊤ ∧
    Submodule.span ℝ (polar (cube I) ∩ dual (grid I)) = ⊤ := by
  constructor
  · apply top_unique
    rw [← (Pi.basisFun ℝ I).span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    rw [Pi.basisFun_apply]
    exact point i
  · apply top_unique
    rw [← (Pi.basisFun ℝ I).span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    rw [Pi.basisFun_apply]
    exact ray i true

/-- The cube and its ordinary polar give at least the product in (7p). -/
theorem cube_lower (I : Type*) [Fintype I] :
    (2 * Fintype.card I + 1) * 3 ^ Fintype.card I ≤
        (cube I ∩ grid I).ncard * (polar (cube I) ∩ dual (grid I)).ncard := by
  have sp := cube_spans I
  obtain ⟨f, g, _⟩ := polar_bound _ _ cube_symm sp.1 sp.2
  let _ := f.fintype
  let _ := g.fintype
  have a := Nat.card_le_card_of_injective (word (I := I)) word_injective
  have b := Nat.card_le_card_of_injective (axis (I := I)) axis_injective
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at a b
  rw [Fintype.card_fun, Fintype.card_fin] at a
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Nat.mul_comm] at b
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul a b

end
end TernaryProduct
