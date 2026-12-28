module

public import Review.MarginTailProof.Patterns

@[expose] public section

/-! # Signed odd terms imply a modular column constraint -/

noncomputable section
namespace MarginPoly.Tail
open Finset MarginGood MarginGain
open scoped Classical

variable {n d h k m c J l Q : ℕ} {η p : ℝ}

variable {I : Type} [Fintype I] {G : Type} [AddCommGroup G]

def Dot (γ : I → G) (x : I → Bool) := ∑ i, if x i then γ i else 0

def LongOrder (Q : ℕ) (g : G) := Function.Injective (fun a : Fin Q => a.val • g)

def Many (Q J : ℕ) (γ : I → G) : Prop :=
  ∃ U : Finset I, J ≤ #U ∧ ∀ i ∈ U, LongOrder Q (γ i)

def Modular (Q J : ℕ) (X : I → Word n) : Prop :=
  ∃ (γ : I → ZMod Q) (t : ZMod Q), Many Q J γ ∧ ∀ j, Dot γ (col X j) = t

def Predict (J : ℕ) (X : I → Word n) : Prop :=
  ∃ μ q, J ≤ Fintype.card I ∧ (∀ i, μ i ≠ 0) ∧ ∀ j, Binary (val μ q (col X j))

def oddCoef (z : Slots m → OddIndex k) (i : Slots m) : ZMod (2 ^ (k+1)) :=
  signVal i ((multiplier (z i)) : ZMod (2 ^ (k+1)))

lemma oddCoef_unit (z : Slots m → OddIndex k) (i : Slots m) : IsUnit (oddCoef z i) := by
  have h : IsUnit ((multiplier (z i)) : ZMod (2 ^ (k+1))) :=
    (ZMod.isUnit_iff_coprime _ _).2 ((Nat.coprime_two_right.2 ⟨(z i).val, rfl⟩).pow_right _)
  cases i
  · exact h
  · exact h.neg

lemma unit_order [NeZero Q] {g : ZMod Q} (h : IsUnit g) : LongOrder Q g := by
  intro i j e
  simp only [nsmul_eq_mul] at e
  have h' := congrArg ZMod.val (h.mul_right_cancel e)
  rw [ZMod.val_natCast_of_lt i.2, ZMod.val_natCast_of_lt j.2] at h'
  exact Fin.ext h'

/-- Group the signed coefficients at equal words. Each singleton contributes an odd
unit, and the excess over half the list length forces at least J singletons. -/
lemma grouped (x : Slots m → I) (sur : Function.Surjective x)
    (sz : m + J < Fintype.card I) (z : Slots m → OddIndex k) :
    ∃ γ : I → ZMod (2 ^ (k+1)), Many (2 ^ (k+1)) J γ ∧
      ∀ a : I → Bool, Dot γ a = Dot (oddCoef z) (a ∘ x) := by
  let F := fun y => univ.filter fun i => x i = y
  let U := univ.filter fun y => #(F y) = 1
  let γ := fun y => ∑ i ∈ F y, oddCoef z i
  refine ⟨γ, ⟨U, ?_, ?_⟩, ?_⟩
  · have cost (y : I) : 2 ≤ #(F y) + if #(F y) = 1 then 1 else 0 := by
      obtain ⟨i,e⟩ := sur y
      have := card_pos.2 (show (F y).Nonempty from ⟨i,mem_filter.2 ⟨mem_univ _,e⟩⟩)
      split_ifs <;> omega
    have eq : (∑ y, #(F y)) = 2*m := by
      have eq := card_eq_sum_card_fiberwise
        (show Set.MapsTo x (↑(univ : Finset (Slots m))) (↑(univ : Finset I)) from
          fun _ _ => mem_univ _)
      change _ = ∑ y, #(F y) at eq
      rw [← eq, card_univ, Fintype.card_sum, Fintype.card_fin]; omega
    have := sum_le_sum (s := univ) fun y _ => cost y
    rw [sum_const, smul_eq_mul, card_univ, sum_add_distrib, eq, ← card_filter] at this
    unfold U
    omega
  · intro y hy
    obtain ⟨i,e⟩ := card_eq_one.1 ((mem_filter.1 hy).2)
    unfold γ
    rw [e,sum_singleton]
    exact unit_order (oddCoef_unit z i)
  · intro a
    unfold Dot
    rw [← sum_fiberwise _ x]
    apply sum_congr rfl
    intro y _
    simp only [γ, F]
    have t : (∑ i ∈ F y, if a y then oddCoef z i else 0) = (if a y then ∑ i ∈ F y, oddCoef z i else 0) := by
      rw [sum_ite_irrel]; simp
    rw [← t]
    apply sum_congr rfl
    intro i hi
    simp only [Function.comp_apply, (mem_filter.1 hi).2]


def directionPair (a b : Fin n) : Lift n
  | none => 0
  | some i => (if i = a then 1 else 0) - (if i = b then 1 else 0)

lemma pair_balanced (d : ℕ) (a b : Fin n) : Balanced d (directionPair a b) := by
  simp [Balanced, directionPair, sum_sub_distrib]

lemma pair_residue (k : ℕ) (a b : Fin n) (y : Word n) :
    residue (reduce k (directionPair a b)) y =
      (if y a then 1 else 0) - (if y b then 1 else 0) := by
  simp only [residue, freq, reduce, directionPair, map_sub, apply_ite (red k), map_one, map_zero, sub_zero]
  have t (i : Fin n) : (if y i then ((if i = a then 1 else 0) - (if i = b then 1 else 0) :
      ZMod (2^k)) else 0) = (if i = a then (if y i then 1 else 0) else 0) -
      (if i = b then (if y i then 1 else 0) else 0) := by split_ifs <;> simp
  simp_rw [t, sum_sub_distrib]
  simp

lemma pair_test (a b : Fin n) (x : Slots m → Word n) (z : Slots m → OddIndex k) :
    test x z (directionPair a b) = Dot (oddCoef z) (col x a) - Dot (oddCoef z) (col x b) := by
  unfold test Dot
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [pair_residue, nsmul_eq_mul]
  cases i <;> simp only [oddCoef, signVal, Sum.elim, col] <;> split_ifs <;> simp_all

lemma modular_of_test (hn : 0 < n) (x : Slots m → Word n)
    (sz : m + J < #(univ.image x)) (z : Slots m → OddIndex k)
    (h : ∀ w : Lift n, Balanced d w → test x z w = 0) :
    Modular (2^(k+1)) J (enum (univ.image x)) := by
  let X := enum (univ.image x)
  let u : Slots m → (univ.image x) := fun i => ⟨x i, mem_image_of_mem x (mem_univ i)⟩
  have sur : Function.Surjective u := by
    intro y
    obtain ⟨i, -, eq⟩ := mem_image.1 y.2
    exact ⟨i, Subtype.ext eq⟩
  obtain ⟨γ, many, e⟩ := grouped (J := J) u sur (by rwa [Fintype.card_coe]) z
  let a : Fin n := ⟨0, hn⟩
  refine ⟨γ, Dot (oddCoef z) (col x a), many, fun j => ?_⟩
  rw [e]
  exact sub_eq_zero.1 ((pair_test j a x z).symm.trans (h _ (pair_balanced d _ _)))

end MarginPoly.Tail
