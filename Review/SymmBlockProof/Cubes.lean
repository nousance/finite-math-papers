module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Adding two cubes -/

noncomputable section
namespace FiniteMath.SymmBlock
open Finset
open scoped Classical

/-- Pairs with equal images. -/
def coll {A B E : Type*} [Fintype A] [Fintype B] (φ : A → E) (ψ : B → E) : ℕ :=
  (univ.filter fun p : A × B => φ p.1 = ψ p.2).card

theorem coll_sum {A B E : Type*} [Fintype A] [Fintype B] (φ : A → E) (ψ : B → E) (T : Finset E)
    (hT : ∀ a, φ a ∈ T) : coll φ ψ =
      ∑ e ∈ T, (univ.filter fun a => φ a = e).card * (univ.filter fun b => ψ b = e).card := by
  unfold coll
  rw [card_eq_sum_card_fiberwise (f := fun p : A × B => φ p.1) (t := T) (fun p _ => hT p.1)]
  refine sum_congr rfl fun e _ => ?_
  rw [← card_product]
  congr 1; ext p
  simp only [mem_filter, mem_univ, true_and, mem_product]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1 ▸ h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2.symm, h1⟩

theorem coll_cauchy {A B E : Type*} [Fintype A] [Fintype B] (φ : A → E) (ψ : B → E) :
    (coll φ ψ)^2 ≤ coll φ φ * coll ψ ψ := by
  let T : Finset E := univ.image φ ∪ univ.image ψ
  have h1 : ∀ a, φ a ∈ T := fun a => mem_union_left _ (mem_image_of_mem _ (mem_univ a))
  have h2 : ∀ b, ψ b ∈ T := fun b => mem_union_right _ (mem_image_of_mem _ (mem_univ b))
  rw [coll_sum φ ψ T h1, coll_sum φ φ T h1, coll_sum ψ ψ T h2]
  simp only [← sq]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def val (x : ι → Bool) : ι → ℚ := fun i => if x i then 1 else 0

theorem val_inj {x y : ι → Bool} (h : val x = val y) : x = y := by
  funext i
  have := congrFun h i
  revert this; simp only [val]; cases x i <;> cases y i <;> simp

/-- Differences of two bits: masses 1, 2, 1, whose squares sum to 6. -/
theorem diff_coll : coll (fun p : (ι → Bool) × (ι → Bool) => val p.1 - val p.2)
    (fun p : (ι → Bool) × (ι → Bool) => val p.1 - val p.2) ≤ 6^Fintype.card ι := by
  let G : Finset ((Bool × Bool) × (Bool × Bool)) := univ.filter fun q =>
    ((if q.1.1 then 1 else 0 : ℤ) - (if q.1.2 then 1 else 0) = (if q.2.1 then 1 else 0) - (if q.2.2 then 1 else 0))
  have hG : G.card = 6 := by simp only [G]; decide +kernel
  calc _ ≤ (Fintype.piFinset fun _ : ι => G).card := by
        refine card_le_card_of_injOn (fun p i => ((p.1.1 i, p.1.2 i), (p.2.1 i, p.2.2 i))) ?_ ?_
        · intro p hp
          simp only [mem_coe, mem_filter, mem_univ, true_and] at hp
          refine mem_coe.2 (Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_univ _, ?_⟩)
          have := congrFun hp i
          simp only [Pi.sub_apply, val] at this
          exact_mod_cast this
        · intro p _ q _ h
          ext i <;> have := congrFun h i <;> simp only [Prod.mk.injEq] at this <;> simp [this]
    _ = _ := by rw [Fintype.card_piFinset, prod_const, hG, card_univ]

theorem two_cubes {E : Type*} [AddCommGroup E] [Module ℚ E] (f g : (ι → ℚ) →ₗ[ℚ] E)
    (hf : Function.Injective f) (hg : Function.Injective g) (e : E) (S : Finset E)
    (hS : S.card ≤ 2^Fintype.card ι) :
    (univ.filter fun p : (ι → Bool) × (ι → Bool) => f (val p.1) + g (val p.2) + e ∈ S).card^2 ≤
      12^Fintype.card ι := by
  let F : (ι → Bool) × (ι → Bool) → E := fun p => f (val p.1) + g (val p.2) + e
  have q1 : coll F F = coll (fun p : (ι → Bool) × (ι → Bool) => f (val p.1 - val p.2))
      (fun p : (ι → Bool) × (ι → Bool) => g (val p.1 - val p.2)) := by
    refine card_bij (fun p _ => ((p.1.1, p.2.1), (p.2.2, p.1.2))) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and, F, map_sub] at hp ⊢
      rw [sub_eq_sub_iff_add_eq_add, add_comm (g _)]
      exact add_right_cancel hp
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1.1 h.2.2) (Prod.ext h.1.2 h.2.1)
    · intro p hp
      refine ⟨((p.1.1, p.2.2), (p.1.2, p.2.1)), ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and, F, map_sub] at hp ⊢
      rw [sub_eq_sub_iff_add_eq_add, add_comm (g _)] at hp
      rw [hp]
  have q2 : (coll F F)^2 ≤ (6^Fintype.card ι)^2 := by
    rw [q1]
    refine (coll_cauchy _ _).trans ?_
    rw [sq]
    refine Nat.mul_le_mul ?_ ?_
    · refine le_trans (le_of_eq ?_) (diff_coll (ι := ι))
      unfold coll; congr 1; ext p; simp only [mem_filter, hf.eq_iff]
    · refine le_trans (le_of_eq ?_) (diff_coll (ι := ι))
      unfold coll; congr 1; ext p; simp only [mem_filter, hg.eq_iff]
  have q3 : coll F F ≤ 6^Fintype.card ι := (Nat.pow_le_pow_iff_left two_ne_zero).1 q2
  have c1 : (univ.filter fun p => F p ∈ S).card = ∑ s ∈ S, (univ.filter fun p => F p = s).card := by
    rw [card_eq_sum_card_fiberwise (f := F) (t := S) (fun p hp => by simpa using hp)]
    refine sum_congr rfl fun s hs => ?_
    congr 1; ext p
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl; exact hs
  have c2 : ∑ s ∈ S, (univ.filter fun p => F p = s).card^2 ≤ coll F F := by
    rw [coll_sum F F (S ∪ univ.image F) (fun p => mem_union_right _ (mem_image_of_mem _ (mem_univ p)))]
    simp only [← sq]
    exact sum_le_sum_of_subset subset_union_left
  calc (univ.filter fun p => F p ∈ S).card^2 ≤ S.card * ∑ s ∈ S, (univ.filter fun p => F p = s).card^2 := by
        rw [c1]; exact sq_sum_le_card_mul_sum_sq
    _ ≤ 2^Fintype.card ι * 6^Fintype.card ι := Nat.mul_le_mul hS (c2.trans q3)
    _ = 12^Fintype.card ι := by rw [← mul_pow]; norm_num

end FiniteMath.SymmBlock
