module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Signed blocks

A vector of a signed block space is one free value per block, copied with signs. A sum
over admissible words of a sign-symmetric alphabet is a sum over one letter per block.
-/

noncomputable section
namespace FiniteMath.WalkExtra

open Finset Module
open scoped Classical

variable {m : ℕ} {B : Type}

def unit (e : Bool) : ℝ := if e then 1 else -1

theorem unit_sq (e : Bool) : unit e * unit e = 1 := by cases e <;> norm_num [unit]

theorem unit_ne (e : Bool) : unit e ≠ 0 := by cases e <;> norm_num [unit]

theorem unit_beq (e d : Bool) : unit (e == d) = unit e * unit d := by
  cases e <;> cases d <;> norm_num [unit]

theorem unit_injective : Function.Injective unit := by
  intro a b h; cases a <;> cases b <;> first | rfl | norm_num [unit] at h

def glue (f : Fin m → B) (e : Fin m → Bool) : Submodule ℝ (Fin m → ℝ) where
  carrier := {x | ∀ i j, f i = f j → unit (e i) * x i = unit (e j) * x j}
  add_mem' := fun hx hy i j h => by
    simp only [Pi.add_apply, mul_add, hx i j h, hy i j h]
  zero_mem' := fun i j _ => by simp
  smul_mem' := fun c x hx i j h => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, hx i j h]

theorem mem_glue {f : Fin m → B} {e : Fin m → Bool} {x : Fin m → ℝ} :
    x ∈ glue f e ↔ ∀ i j, f i = f j → unit (e i) * x i = unit (e j) * x j := Iff.rfl

/-- Copy the value of a block to its labels. -/
def spread (f : Fin m → B) (e : Fin m → Bool) : (B → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun c i := unit (e i) * c (f i)
  map_add' c c' := by ext i; simp [mul_add]
  map_smul' a c := by ext i; simp [mul_left_comm]

variable {f : Fin m → B} {e : Fin m → Bool}

theorem spread_mem (c : B → ℝ) : spread f e c ∈ glue f e := by
  intro i j h
  change unit (e i) * (unit (e i) * c (f i)) = unit (e j) * (unit (e j) * c (f j))
  rw [← mul_assoc, ← mul_assoc, unit_sq, unit_sq, h]

theorem glue_eq (hf : Function.Surjective f) : glue f e = LinearMap.range (spread f e) := by
  apply le_antisymm
  · intro x hx
    let r := Function.surjInv hf
    have hr : ∀ b, f (r b) = b := Function.surjInv_eq hf
    refine ⟨fun b => unit (e (r b)) * x (r b), ?_⟩
    ext i
    change unit (e i) * (unit (e (r (f i))) * x (r (f i))) = x i
    rw [hx (r (f i)) i (hr (f i)), ← mul_assoc, unit_sq, one_mul]
  · rintro _ ⟨c, rfl⟩
    exact spread_mem c

theorem spread_injective (hf : Function.Surjective f) : Function.Injective (spread f e) := by
  intro c c' h
  funext b
  obtain ⟨i, rfl⟩ := hf b
  exact mul_left_cancel₀ (unit_ne (e i)) (congrFun h i)

theorem finrank_glue [Fintype B] (hf : Function.Surjective f) :
    finrank ℝ (glue f e) = Fintype.card B := by
  rw [glue_eq hf, LinearMap.finrank_range_of_inj (spread_injective hf),
    finrank_fintype_fun_eq_card]

/-- The words over an alphabet with a sign action that lie in the space. -/
theorem sum_glue {D : Type} [Fintype D] [Fintype B] (hf : Function.Surjective f)
    (val : D → ℝ) (hv : Function.Injective val) (flip : Bool → D → D)
    (hflip : ∀ e d, val (flip e d) = unit e * val d) (w : (Fin m → D) → ℝ) :
    ∑ y : Fin m → D, (if (fun i => val (y i)) ∈ glue f e then w y else 0) =
      ∑ c : B → D, w (fun i => flip (e i) (c (f i))) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun c _ i => flip (e i) (c (f i))) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro c _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [hflip]
    exact spread_mem fun b => val (c b)
  · intro c _ c' _ h
    funext b
    obtain ⟨i, rfl⟩ := hf b
    have h1 := congrArg val (congrFun h i)
    simp only [hflip] at h1
    exact hv (mul_left_cancel₀ (unit_ne (e i)) h1)
  · intro y hy
    have hy := (mem_filter.mp hy).2
    let r := Function.surjInv hf
    have hr : ∀ b, f (r b) = b := Function.surjInv_eq hf
    refine ⟨fun b => flip (e (r b)) (y (r b)), mem_univ _, ?_⟩
    funext i
    apply hv
    rw [hflip, hflip]
    have := hy (r (f i)) i (hr (f i))
    rw [this, ← mul_assoc, unit_sq, one_mul]

def signs (y : Fin m → Bool) : Fin m → ℝ := fun i => unit (y i)

def fiber (f : Fin m → B) (b : B) : ℕ := (univ.filter fun i => f i = b).card

theorem card_signs [Fintype B] (hf : Function.Surjective f) :
    ((univ : Finset (Fin m → Bool)).filter fun y => signs y ∈ glue f e).card =
      2^Fintype.card B := by
  have h := sum_glue (e := e) hf unit unit_injective (fun e d => e == d) unit_beq (fun _ => 1)
  rw [← sum_filter] at h
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun, Fintype.card_bool] at h
  exact_mod_cast h

def step (d : Fin 3) : ℝ := ![(0:ℝ),1,-1] d
def weigh (p : ℝ) (d : Fin 3) : ℝ := ![1-2*p,p,p] d

def massOf (p : ℝ) (V : Submodule ℝ (Fin m → ℝ)) : ℝ :=
  ∑ y : Fin m → Fin 3, if (fun i => step (y i)) ∈ V then ∏ i, weigh p (y i) else 0

theorem mass_glue [Fintype B] (p : ℝ) (hf : Function.Surjective f) :
    massOf p (glue f e) = ∏ b, ((1-2*p)^fiber f b + 2*p^fiber f b) := by
  let flip : Bool → Fin 3 → Fin 3 := fun e d => if e then d else ![0,2,1] d
  have hv : Function.Injective step := by
    intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | norm_num [step] at h
  have hflip : ∀ e d, step (flip e d) = unit e * step d := by
    intro e d; cases e <;> fin_cases d <;> norm_num [step, flip, unit]
  have hw : ∀ e d, weigh p (flip e d) = weigh p d := by
    intro e d; cases e <;> fin_cases d <;> norm_num [weigh, flip]
  rw [massOf, sum_glue hf step hv flip hflip]
  simp only [hw]
  have hp (c : B → Fin 3) : ∏ i, weigh p (c (f i)) = ∏ b, weigh p (c b)^fiber f b := by
    rw [← prod_fiberwise_of_maps_to (s := univ) (t := univ) (g := f) (fun _ _ => mem_univ _)]
    refine prod_congr rfl fun b _ => ?_
    rw [prod_congr rfl (g := fun _ => weigh p (c b)) fun i hi => by rw [(mem_filter.mp hi).2],
      prod_const, fiber]
  simp only [hp]
  rw [← Fintype.prod_sum fun b d => weigh p d^fiber f b]
  refine prod_congr rfl fun b _ => ?_
  rw [Fin.sum_univ_three]
  simp [weigh]
  ring

end FiniteMath.WalkExtra
