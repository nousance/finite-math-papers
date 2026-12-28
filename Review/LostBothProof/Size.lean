module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Tactic
public import Review.LostRandomProof.Grid

@[expose] public section

/-!
# The number of points of the staircase grid
-/

noncomputable section
open Finset
open scoped Classical Nat
namespace FiniteMath.LostBoth

/-- Vectors with sum at most n. -/
abbrev Small (r n : ℕ) := {v : Fin r → ℕ // ∑ i, v i ≤ n}

theorem coord_le {r n : ℕ} (v : Small r n) (i : Fin r) : v.1 i ≤ n :=
  (Finset.single_le_sum (f := fun i => v.1 i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans v.2

instance (r n : ℕ) : Finite (Small r n) :=
  Finite.of_injective (fun v : Small r n => fun i => (⟨v.1 i, Nat.lt_succ_iff.mpr (coord_le v i)⟩ : Fin (n+1)))
    fun v v' e => Subtype.ext (funext fun i => congrArg Fin.val (congrFun e i))

instance (r n : ℕ) : Fintype (Small r n) := Fintype.ofFinite _

theorem small_card (r : ℕ) : ∀ n, Fintype.card (Small r n) = (n+r).choose r := by
  induction r with
  | zero =>
    intro n
    rw [Nat.choose_zero_right, Fintype.card_eq_one_iff]
    exact ⟨⟨fun i => i.elim0, by simp⟩, fun v => Subtype.ext (funext fun i => i.elim0)⟩
  | succ r ih =>
    intro n
    let e : Small (r+1) n ≃ Σ i : Fin (n+1), Small r (n-i) :=
      { toFun := fun v => ⟨⟨v.1 0, Nat.lt_succ_iff.mpr (coord_le v 0)⟩, ⟨fun i => v.1 i.succ, by
          have := v.2; rw [Fin.sum_univ_succ] at this; simp only; omega⟩⟩
        invFun := fun x => ⟨Fin.cons x.1.1 x.2.1, by
          have := x.2.2; have := x.1.2; rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega⟩
        left_inv := fun v => Subtype.ext (funext fun i => by
          refine Fin.cases ?_ (fun i => ?_) i <;> simp)
        right_inv := fun ⟨i, v⟩ => by
          refine Sigma.ext (Fin.ext (by simp)) (heq_of_eq (Subtype.ext (funext fun i => by simp))) }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp only [ih]
    rw [Fin.sum_univ_eq_sum_range (fun i => (n - i + r).choose r) (n+1)]
    have := Finset.sum_range_reflect (fun j => (j + r).choose r) (n+1)
    simp only [Nat.add_sub_cancel] at this
    rw [this]
    exact Nat.sum_range_add_choose n r

/-- The staircase. -/
abbrev Stair (r n : ℕ) := {q : Fin r → ℕ // ∑ i, q i + univ.sup q + 1 ≤ n}

instance (r n : ℕ) : Finite (Stair r n) :=
  Finite.of_injective (fun q : Stair r n => (⟨q.1, by have := q.2; omega⟩ : Small r n))
    fun v v' e => Subtype.ext (congrArg (fun x : Small r n => x.1) e)

instance (r n : ℕ) : Fintype (Stair r n) := Fintype.ofFinite _

section
variable {r : ℕ}

def tail (w : Fin r → ℕ) (j : Fin r) : ℕ := ∑ l ∈ Ici j, (w l + 1)

theorem tail_eq (w : Fin r → ℕ) (j : Fin r) : tail w j = w j + 1 + ∑ l ∈ Ioi j, (w l + 1) := by
  rw [tail, ← Finset.insert_Ioi, Finset.sum_insert (by simp)]

theorem tail_anti (w : Fin r → ℕ) : StrictAnti (tail w) := fun i j h => by
  rw [tail_eq w i]
  have : tail w j ≤ ∑ l ∈ Ioi i, (w l + 1) :=
    Finset.sum_le_sum_of_subset fun l hl => Finset.mem_Ioi.mpr (h.trans_le (Finset.mem_Ici.mp hl))
  omega

theorem tail_inj {w w' : Fin r → ℕ} (h : tail w = tail w') : w = w' := by
  funext j
  induction j using WellFoundedGT.induction with
  | _ j ih =>
    have := congrFun h j
    rw [tail_eq, tail_eq, Finset.sum_congr rfl fun l hl => by rw [ih l (Finset.mem_Ioi.mp hl)]] at this
    omega

theorem tail_sum (w : Fin r → ℕ) : ∑ j, tail w j = ∑ l : Fin r, ((l:ℕ)+1) * (w l + 1) := by
  have : ∑ j, tail w j = ∑ l, ∑ j ∈ Iic l, (w l + 1) :=
    Finset.sum_comm' (by simp)
  rw [this]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_const, Fin.card_Iic, smul_eq_mul]

theorem tail_sup (w : Fin r → ℕ) : univ.sup (tail w) ≤ ∑ l, (w l + 1) :=
  Finset.sup_le fun _ _ => Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem anti_unique {s s' : Fin r → ℕ} (h : StrictAnti s) (h' : StrictAnti s')
    {π π' : Equiv.Perm (Fin r)} (e : s ∘ π = s' ∘ π') : s = s' ∧ π = π' := by
  have rg : Set.range s = Set.range s' := by
    rw [← π.surjective.range_comp s, ← π'.surjective.range_comp s', e]
  have : s = s' := by
    have := (StrictMono.range_inj_of_wellFoundedLT (f := OrderDual.toDual ∘ s) (g := OrderDual.toDual ∘ s')
      h.dual_right h'.dual_right).mp (by rw [Set.range_comp, Set.range_comp, rg])
    exact this
  subst this
  exact ⟨rfl, Equiv.ext fun i => h.injective (congrFun e i)⟩
end

/-- The loss in the count. -/
def loss (r : ℕ) : ℕ := ∑ l : Fin r, ((l:ℕ)+2) + 1

theorem weights (r : ℕ) : ∏ l : Fin r, ((l:ℕ)+2) = (r+1)! := by
  rw [Fin.prod_univ_eq_prod_range (fun l => l+2) r, ← Finset.prod_range_add_one_eq_factorial,
    Finset.prod_range_succ']
  simp

theorem stair_many (r N : ℕ) : (N+r).choose r ≤ (r+1) * Fintype.card (Stair r (N + loss r)) := by
  let w (v : Small r N) (l : Fin r) : ℕ := v.1 l / ((l:ℕ)+2)
  let f : Equiv.Perm (Fin r) × Small r N → Stair r (N + loss r) × ((l : Fin r) → Fin ((l:ℕ)+2)) :=
    fun x => ⟨⟨tail (w x.2) ∘ x.1, by
      have h1 : ∑ i, (tail (w x.2) ∘ x.1) i = ∑ l : Fin r, ((l:ℕ)+1) * (w x.2 l + 1) := by
        rw [← tail_sum]; exact Equiv.sum_comp x.1 _
      have h2 : univ.sup (tail (w x.2) ∘ x.1) ≤ ∑ l, (w x.2 l + 1) :=
        Finset.sup_le fun i _ => (Finset.le_sup (f := tail (w x.2)) (Finset.mem_univ (x.1 i))).trans (tail_sup _)
      have h3 : ∑ l : Fin r, ((l:ℕ)+1) * (w x.2 l + 1) + ∑ l, (w x.2 l + 1) ≤
          ∑ l, x.2.1 l + ∑ l : Fin r, ((l:ℕ)+2) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun l _ => ?_
        have := Nat.mul_div_le (x.2.1 l) ((l:ℕ)+2)
        simp only [w]; nlinarith
      have h4 := x.2.2
      rw [h1, loss]; omega⟩, fun l => ⟨x.2.1 l % ((l:ℕ)+2), Nat.mod_lt _ (by omega)⟩⟩
  have inj : Function.Injective f := by
    rintro ⟨π, v⟩ ⟨π', v'⟩ e
    have e1 : tail (w v) ∘ π = tail (w v') ∘ π' := congrArg (fun x => x.1.1) e
    obtain ⟨h1, rfl⟩ := anti_unique (tail_anti _) (tail_anti _) e1
    have h2 := tail_inj h1
    have : v = v' := Subtype.ext (funext fun l => by
      have a := congrFun h2 l
      have b : v.1 l % ((l:ℕ)+2) = v'.1 l % ((l:ℕ)+2) := congrArg (fun x => (x.2 l).1) e
      simp only [w] at a
      rw [← Nat.div_add_mod (v.1 l) ((l:ℕ)+2), ← Nat.div_add_mod (v'.1 l) ((l:ℕ)+2), a, b])
    rw [this]
  have := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, small_card,
    Fintype.card_pi] at this
  simp only [Fintype.card_fin] at this
  rw [weights, Nat.factorial_succ] at this
  refine le_of_mul_le_mul_left ?_ (Nat.factorial_pos r)
  calc _ ≤ _ := this
    _ = _ := by ring

/-- |X(n)| from below. -/
theorem stair_ge {r : ℕ} (hr : 1 ≤ r) (n : ℕ) : (n - loss r)^r ≤ (r+1)! * Fintype.card (Stair r n) := by
  rcases Nat.lt_or_ge n (loss r) with h | h
  · rw [Nat.sub_eq_zero_of_le h.le, zero_pow (by omega)]
    exact Nat.zero_le _
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, add_comm (loss r) N]
  have h1 := stair_many r N
  have h2 : N^r ≤ r ! * (N+r).choose r := by
    rw [← Nat.ascFactorial_eq_factorial_mul_choose]
    exact (Nat.pow_le_pow_left (Nat.le_succ N) r).trans (Nat.pow_succ_le_ascFactorial _ _)
  calc _ ≤ _ := h2
    _ ≤ r ! * ((r+1) * Fintype.card (Stair r (N + loss r))) := Nat.mul_le_mul_left _ h1
    _ = _ := by rw [Nat.factorial_succ]; ring

theorem choose_le (r n : ℕ) : r ! * (n+r).choose r ≤ (n+r)^r := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose]
  exact Nat.ascFactorial_le_pow_add _ _

theorem choose_ge (r n : ℕ) : (n+1)^r ≤ r ! * (n+r).choose r := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose]
  exact Nat.pow_succ_le_ascFactorial _ _

end FiniteMath.LostBoth
