module

public import FiniteMath.FiniteLaw.JSSProjection
public import FiniteMath.Corank.Smooth

@[expose] public section

/-!
# Cost of a projected witness

Translate a full q^L-point grid through the character. At most one
point in each translate is near one. At least half of the middle block
must be near one for a single such character, which is exponentially rare.
-/

noncomputable section
namespace JSS
open Finset
open scoped BigOperators Classical

variable {q i L r b : ℕ} [Fact q.Prime]

private theorem grid_separated {ψ : AddChar (G q i r) ℂ} {t : G q i r}
    (ht : (q^L : ℕ) • t = 0) (ho : orderOf (ψ t) = q^L)
    (v : G q i r) {x y : Fin (q^L)} (hxy : x ≠ y) :
    1 / (q:ℝ)^L ≤ ‖ψ (v + x.val • t) - ψ (v + y.val • t)‖ := by
  let z := x.val • t - y.val • t
  have hz : ψ z ≠ 1 := by
    intro h
    have he : ψ (x.val • t) = ψ (y.val • t) := by
      calc
        _ = ψ (z + y.val • t) := by rw [show z + _ = _ from sub_add_cancel _ _]
        _ = _ := by rw [AddChar.map_add_eq_mul, h, one_mul]
    rw [AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow] at he
    have hx : x.val < orderOf (ψ t) := ho.symm ▸ x.isLt
    have hy : y.val < orderOf (ψ t) := ho.symm ▸ y.isLt
    exact hxy (Fin.ext (pow_injOn_Iio_orderOf hx hy he))
  have hpow : ψ z ^ (q ^ L) = 1 := by
    have he : (q^L : ℕ) • z = 0 := by
      unfold z
      rw [smul_sub, smul_comm (_ ^ L : ℕ) x.val, smul_comm (_ ^ L : ℕ) y.val,
        ht, smul_zero, smul_zero, sub_zero]
    rw [← AddChar.map_nsmul_eq_pow, he, AddChar.map_zero_eq_one]
  have h := chord_lower (pow_pos (Fact.out : q.Prime).pos _) (AddChar.norm_apply ψ z) hz hpow
  rw [Nat.cast_pow] at h
  refine h.trans_eq ?_
  calc
    _ = ‖(ψ z - 1) * ψ (v + y.val • t)‖ := by
      rw [norm_mul, AddChar.norm_apply, mul_one]
    _ = _ := by
      have he : z + (v + y.val • t) = v + x.val • t := by unfold z; abel
      rw [sub_mul, one_mul, ← AddChar.map_add_eq_mul, he]

private theorem near_grid_sum {ψ : AddChar (G q i r) ℂ} {t : G q i r}
    (ht : (q^L : ℕ) • t = 0) (ho : orderOf (ψ t) = q^L) (v : G q i r) :
    ∑ x : Fin (q^L), Smooth.flag (Near L ψ (v + x.val • t)) ≤ 1 := by
  unfold Smooth.flag
  rw [sum_boole]
  apply Nat.cast_le_one.mpr
  rw [card_le_one]
  intro x hx y hy
  by_contra hn
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  unfold Near at hx' hy'
  have h := grid_separated ht ho v hn
  have he := norm_sub_le (ψ (v + x.val • t) - 1) (ψ (v + y.val • t) - 1)
  rw [sub_sub_sub_cancel_right] at he
  linarith

theorem near_bound {ψ : AddChar (G q i r) ℂ} (hψ : Rich L ψ) :
    Smooth.pr (Near L ψ) ≤ 1 / (q : ℝ)^L := by
  obtain ⟨t, ht, ho⟩ := hψ
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  rw [le_div_iff₀' (by positivity)]
  calc
    _ = ∑ _x : Fin (q ^ L), Smooth.pr (Near L ψ) := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    _ = ∑ x : Fin (q ^ L), 𝔼 v, Smooth.flag (Near L ψ (v + x.val • t)) := by
      refine sum_congr rfl fun x _ => ?_
      symm
      exact Fintype.expect_equiv (Equiv.addRight (x.val • t)) _ _ fun _ => rfl
    _ ≤ _ := by
      rw [← expect_sum_comm]
      exact expect_le univ_nonempty fun v _ => near_grid_sum ht ho v

section ProductLaw
variable {X : Type} [Fintype X]

private theorem pr_independent (E : Fin b → X → Prop) :
    Smooth.pr (fun f : Fin b → X => ∀ j, E j (f j)) = ∏ j, Smooth.pr (E j) := by
  unfold Smooth.pr
  simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib, prod_const,
    card_univ, Fintype.card_fin, Fintype.card_fun, Nat.cast_pow]
  rw [Fintype.prod_sum (κ := fun _ : Fin b => X) (fun j x => Smooth.flag (E j x))]
  congr 1
  refine sum_congr rfl fun f _ => ?_
  simp [Smooth.flag, prod_boole]

theorem pr_selected [Nonempty X] (E : X → Prop) (S : Finset (Fin b)) :
    Smooth.pr (fun f : Fin b → X => ∀ j ∈ S, E (f j)) = Smooth.pr E ^ #S := by
  rw [pr_independent (fun j x => j ∈ S → E x)]
  calc
    _ = ∏ j, if j ∈ S then Smooth.pr E else 1 := by
      refine prod_congr rfl fun j _ => ?_
      by_cases hj : j ∈ S
      · simp [hj]
      · simp [hj, Smooth.pr, Smooth.flag]
    _ = _ := by rw [← prod_filter]; simp

theorem pr_many [Nonempty X] (E : X → Prop) [DecidablePred E] (b d : ℕ) :
    Smooth.pr (fun f : Fin b → X => d ≤ #{j | E (f j)}) ≤
      (2 : ℝ)^b * Smooth.pr E ^ d := by
  let H (f : Fin b → X) (S : Finset (Fin b)) := d ≤ #S ∧ ∀ j ∈ S, E (f j)
  have hS (S : Finset (Fin b)) : Smooth.pr (fun f => H f S) ≤ Smooth.pr E ^ d := by
    by_cases hd : d ≤ #S
    · refine (Smooth.pr_mono (fun f (h : H f S) => h.2)).trans ?_
      rw [pr_selected]
      exact pow_le_pow_of_le_one (Smooth.pr_nonneg _) (Smooth.pr_le_one _) hd
    · simpa [H, hd, Smooth.pr, Smooth.flag] using pow_nonneg (Smooth.pr_nonneg E) d
  have h := Smooth.pr_union H hS
  rw [Fintype.card_finset, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h
  exact (Smooth.pr_mono (fun f hf => ⟨univ.filter (fun j => E (f j)), hf,
    fun _ hj => (mem_filter.mp hj).2⟩)).trans h
end ProductLaw

theorem rare_bound (q L i r b : ℕ) [Fact q.Prime] :
    Smooth.pr (Rare L : (Fin b → G q i r) → Prop) ≤
      (q:ℝ)^(i*r) * 2^b * (1 / (q:ℝ)^L)^(b/2) := by
  let E (V : Fin b → G q i r) (ψ : AddChar (G q i r) ℂ) :=
    Rich L ψ ∧ b/2 ≤ #{j | Near L ψ (V j)}
  have hψ (ψ : AddChar (G q i r) ℂ) :
      Smooth.pr (fun V => E V ψ) ≤ 2^b * (1 / (q:ℝ)^L)^(b/2) := by
    by_cases h : Rich L ψ
    · exact (Smooth.pr_mono (fun V (he : E V ψ) => he.2)).trans
        ((pr_many (Near L ψ) b (b/2)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Smooth.pr_nonneg _) (near_bound h) _) (by positivity)))
    · have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
      simp only [E, h, false_and, Smooth.pr, Smooth.flag, ite_false, expect_const_zero]
      positivity
  have h := Smooth.pr_union E hψ
  rw [AddChar.card_eq, card_G, Nat.cast_pow, ← mul_assoc] at h
  exact h

theorem rare_blocks_bound (q L i r a b : ℕ) [Fact q.Prime] :
    Smooth.pr (fun V : Smooth.Blocks (G q i r) a b => Rare L V.2.1) ≤
      (q:ℝ)^(i*r) * 2^b * (1 / (q:ℝ)^L)^(b/2) := by
  have he (p : (Fin b → G q i r) → Prop) :
      Smooth.pr (fun V : Smooth.Blocks (G q i r) a b => p V.2.1) = Smooth.pr p := by
    rw [Smooth.pr_prod]
    change (𝔼 _ : Fin a → G q i r,
      Smooth.pr (fun V : (Fin b → G q i r) × (Fin b → G q i r) => p V.1)) = Smooth.pr p
    rw [Fintype.expect_const, Smooth.pr_prod]
    simp only [Smooth.pr, Fintype.expect_const]
  rw [he]
  exact rare_bound _ _ _ _ _

end JSS
