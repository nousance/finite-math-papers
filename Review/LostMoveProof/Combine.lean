module

public import Review.LostMoveProof.Plans
public import Mathlib.Logic.Relation

@[expose] public section

/-!
# Short moves inside components and few long moves
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostMove
open LostSample LostTypes LostRisk LostStable

variable {ι : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)}

/-- Points linked by steps of length at most r. -/
def linked (S : Finset (Types G)) (r : ℝ) : Types G → Types G → Prop :=
  Relation.ReflTransGen fun a b => a ∈ S ∧ b ∈ S ∧ typeDist G a b ≤ r

theorem linked_symm {S : Finset (Types G)} {r : ℝ} {x y : Types G} (h : linked S r x y) :
    linked S r y x := by
  induction h with
  | refl => exact .refl
  | tail _ st ih => exact .head ⟨st.2.1, st.1, by rw [typeDist_comm]; exact st.2.2⟩ ih

theorem linked_mem {S : Finset (Types G)} {r : ℝ} {x y : Types G} (hx : x ∈ S) (h : linked S r x y) :
    y ∈ S := by
  induction h with
  | refl => exact hx
  | tail _ h _ => exact h.2.1

theorem linked_close {S : Finset (Types G)} {N : ℕ} (hN : 0 < N) (cS : S.card ≤ N) {δ : ℝ}
    (δ0 : 0 ≤ δ) {x y : Types G} (hx : x ∈ S) (h : linked S (δ/N) x y) : typeDist G x y ≤ δ := by
  let Q := S.filter fun z => linked S (δ/N) x z
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have hs : 0 ≤ δ/N := by positivity
  have c := chain (d := typeDist G) typeDist_self typeDist_triangle (S := Q) hs (fun A hA Ane Bne => by
    by_contra! H
    obtain ⟨a, ha⟩ := Ane
    obtain ⟨b, hb⟩ := Bne
    have ab : linked S (δ/N) a b :=
      (linked_symm (Finset.mem_filter.mp (hA ha)).2).trans
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2
    have stay : ∀ z, linked S (δ/N) a z → z ∈ A := by
      intro z hz
      induction hz with
      | refl => exact ha
      | @tail u w hu st ih =>
        by_contra hw
        have wQ : w ∈ Q := Finset.mem_filter.mpr ⟨st.2.1,
          (Finset.mem_filter.mp (hA ih)).2.tail st⟩
        exact absurd st.2.2 (not_le.mpr (H u ih w (Finset.mem_sdiff.mpr ⟨wQ, hw⟩)))
    exact (Finset.mem_sdiff.mp hb).2 (stay b ab)) (x := x) (y := y)
    (Finset.mem_filter.mpr ⟨hx, .refl⟩) (Finset.mem_filter.mpr ⟨linked_mem hx h, h⟩)
  refine c.trans ?_
  have : (Q.card : ℝ) ≤ N := by exact_mod_cast (Finset.card_filter_le _ _).trans cS
  calc _ ≤ N * (δ/N) := mul_le_mul_of_nonneg_right this hs
    _ = δ := by field_simp

/-- Improve a plan for the truncated distance: few long moves and cheap short moves. -/
theorem combine {n N : ℕ} (hn : 1 ≤ n) (hN : 0 < N) {S : Finset (Types G)} (cS : S.card ≤ N)
    {u v : Types G → ℝ} {π : Types G → Types G → ℝ} (plan : Plan S u v π) {M Z : ℝ} (Z0 : 0 ≤ Z)
    (cost : ∑ x ∈ S, ∑ y ∈ S, π x y * short n x y ≤ M)
    (mass : ∀ A ⊆ S, (∀ a ∈ A, ∀ x ∈ S \ A, 1/(N:ℝ) ≤ short n a x) →
      |∑ a ∈ A, (u a - v a)| ≤ Z) :
    ∃ π', Plan S u v π' ∧
      ∑ x ∈ S, ∑ y ∈ S, (if 1/√n < typeDist G x y then π' x y else 0) ≤ K N * Z ∧
      ∑ x ∈ S, ∑ y ∈ S, (if typeDist G x y ≤ 1/√n then π' x y * typeDist G x y else 0) ≤
        1/√n * ((1 + N) * M) := by
  have n0 : (0:ℝ) < √n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have N1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  set δ := 1/√(n:ℝ) with hδ
  have δ0 : 0 < δ := by positivity
  have δn : √(n:ℝ) * δ = 1 := by rw [hδ]; field_simp
  let R := linked S (δ/N)
  have Rs {x y} : R x y → R y x := linked_symm
  have Rt {x y z} : R x y → R y z → R x z := Relation.ReflTransGen.trans
  have apart {x y} (hx : x ∈ S) (hy : y ∈ S) (h : ¬ R x y) : 1/(N:ℝ) ≤ short n x y := by
    have : δ/N < typeDist G x y := by
      by_contra! k
      exact h (.single ⟨hx, hy, k⟩)
    refine le_min (by rw [div_le_one N0]; exact N1) ?_
    calc 1/(N:ℝ) = √n * (δ/N) := by rw [← mul_div_assoc, δn]
      _ ≤ _ := mul_le_mul_of_nonneg_left this.le n0.le
  -- the part of the plan inside components, and the rest
  let ρ (x y : Types G) : ℝ := if R x y then π x y else 0
  let τ (x y : Types G) : ℝ := if R x y then 0 else π x y
  have ρτ (x y) : π x y = ρ x y + τ x y := by simp only [ρ, τ]; split_ifs <;> simp
  have ρ0 (x y) : 0 ≤ ρ x y := by simp only [ρ]; split_ifs; exacts [plan.nonneg _ _, le_rfl]
  have τ0 (x y) : 0 ≤ τ x y := by simp only [τ]; split_ifs; exacts [le_rfl, plan.nonneg _ _]
  let u' (x : Types G) : ℝ := ∑ y ∈ S, τ x y
  let v' (y : Types G) : ℝ := ∑ x ∈ S, τ x y
  have U : ∑ x ∈ S, u' x ≤ N * M := by
    calc _ ≤ ∑ x ∈ S, ∑ y ∈ S, N * (π x y * short n x y) := by
          refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
          simp only [τ]
          split_ifs with h
          · exact mul_nonneg N0.le (mul_nonneg (plan.nonneg _ _) (short_nonneg _ _ _))
          · have := mul_le_mul_of_nonneg_left (apart hx hy h) (mul_nonneg N0.le (plan.nonneg x y))
            calc π x y = N * π x y * (1/N) := by field_simp
              _ ≤ _ := this
              _ = _ := by ring
      _ = N * ∑ x ∈ S, ∑ y ∈ S, π x y * short n x y := by simp only [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left cost N0.le
  let d (x y : Types G) : ℝ := if R x y then 0 else 1
  have dn (x y) : 0 ≤ d x y := by simp only [d]; split_ifs <;> norm_num
  have bal : Balanced d S u' v' Z := by
    intro A hA _ _ s s0 cross
    rcases s0.eq_or_lt with rfl | sp
    · simpa using Z0
    have sepA (a) (ha : a ∈ A) (x) (hx : x ∈ S \ A) : ¬ R a x := fun h => by
      have := cross a ha x hx
      simp only [d, h, ite_true] at this
      linarith
    have sAx (a) (ha : a ∈ A) (x) (hx : x ∈ S \ A) : s ≤ 1 := by
      have := cross a ha x hx
      simp only [d, sepA a ha x hx, ite_false] at this
      exact this
    -- inside components both marginals agree on unions of components
    have eqs : ∑ a ∈ A, (u' a - v' a) = ∑ a ∈ A, (u a - v a) := by
      have h1 : ∑ a ∈ A, ∑ y ∈ S, ρ a y = ∑ a ∈ A, ∑ x ∈ S, ρ x a := by
        have r1 (a) (ha : a ∈ A) : ∑ y ∈ S, ρ a y = ∑ y ∈ A, ρ a y := by
          rw [← Finset.sum_sdiff hA, Finset.sum_eq_zero fun x hx => ite_eq_right (sepA a ha x hx), zero_add]
        have r2 (a) (ha : a ∈ A) : ∑ x ∈ S, ρ x a = ∑ x ∈ A, ρ x a := by
          rw [← Finset.sum_sdiff hA, Finset.sum_eq_zero fun x hx =>
            ite_eq_right fun h => sepA a ha x hx (Rs h), zero_add]
        rw [Finset.sum_congr rfl r1, Finset.sum_congr rfl r2, Finset.sum_comm]
      have hu (a) (ha : a ∈ A) : u a = ∑ y ∈ S, ρ a y + u' a := by
        rw [← plan.left a (hA ha), ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => ρτ a y
      have hv (a) (ha : a ∈ A) : v a = ∑ x ∈ S, ρ x a + v' a := by
        rw [← plan.right a (hA ha), ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => ρτ y a
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_congr rfl hu,
        Finset.sum_congr rfl hv, Finset.sum_add_distrib, Finset.sum_add_distrib, h1]
      ring
    rw [eqs]
    have m := mass A hA fun a ha x hx => apart (hA ha) (Finset.mem_sdiff.mp hx).1 (sepA a ha x hx)
    rename_i Ane Bne
    obtain ⟨a, ha⟩ := Ane
    obtain ⟨x, hx⟩ := Bne
    calc _ ≤ 1 * Z := mul_le_mul (sAx a ha x hx) m (abs_nonneg _) zero_le_one
      _ = Z := one_mul Z
  obtain ⟨σ, pσ, cσ⟩ := exists_plan dn (fun x => ite_eq_left .refl)
    (fun x y => if_congr ⟨Rs, Rs⟩ rfl rfl) (fun x y z => by
      by_cases h1 : R x y
      · by_cases h2 : R y z
        · simp [d, h1, h2, Rt h1 h2]
        · have : ¬ R x z := fun h => h2 (Rt (Rs h1) h)
          simp [d, h1, h2, this]
      · simp only [d, h1, ite_false]
        split_ifs <;> norm_num) S.card S rfl u' v' Z Z0
    (fun x _ => Finset.sum_nonneg fun y _ => τ0 x y) (fun y _ => Finset.sum_nonneg fun x _ => τ0 x y)
    Finset.sum_comm bal
  refine ⟨fun x y => ρ x y + σ x y, ⟨fun x y => add_nonneg (ρ0 x y) (pσ.nonneg x y), fun x hx => ?_,
    fun y hy => ?_, fun x y h => ?_⟩, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, pσ.left x hx, ← plan.left x hx, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => (ρτ x y).symm
  · rw [Finset.sum_add_distrib, pσ.right y hy, ← plan.right y hy, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => (ρτ x y).symm
  · rw [pσ.outside x y h, add_zero]
    simp only [ρ, plan.outside x y h, ite_self]
  · refine le_trans (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_)
      (cσ.trans (mul_le_mul_of_nonneg_right (K_mono cS) Z0))
    by_cases h : R x y
    · have := linked_close hN cS δ0.le hx h
      rw [ite_eq_right (not_lt.mpr this)]
      exact mul_nonneg (pσ.nonneg _ _) (dn _ _)
    · simp only [ρ, d, h, ite_false, zero_add, mul_one]
      split_ifs
      · exact le_rfl
      · exact pσ.nonneg _ _
  · have pt (x) (hx : x ∈ S) (y) (_ : y ∈ S) : (if typeDist G x y ≤ δ then
        (ρ x y + σ x y) * typeDist G x y else 0) ≤ δ * (π x y * short n x y) + δ * σ x y := by
      have a1 : 0 ≤ δ * (π x y * short n x y) :=
        mul_nonneg δ0.le (mul_nonneg (plan.nonneg _ _) (short_nonneg _ _ _))
      have a2 : 0 ≤ δ * σ x y := mul_nonneg δ0.le (pσ.nonneg _ _)
      split_ifs with h
      · have e : typeDist G x y = δ * short n x y := by
          rw [short, min_eq_right]
          · rw [← mul_assoc, mul_comm δ, δn, one_mul]
          · rw [← δn]; exact mul_le_mul_of_nonneg_left h n0.le
        rw [add_mul]
        refine add_le_add ?_ ?_
        · have : ρ x y ≤ π x y := by rw [ρτ x y]; exact le_add_of_nonneg_right (τ0 x y)
          rw [e]
          calc _ ≤ π x y * (δ * short n x y) :=
                mul_le_mul_of_nonneg_right this (mul_nonneg δ0.le (short_nonneg _ _ _))
            _ = _ := by ring
        · rw [mul_comm δ]
          exact mul_le_mul_of_nonneg_left h (pσ.nonneg _ _)
      · linarith
    refine (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => pt x hx y hy).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ δ0.le
    have : ∑ x ∈ S, ∑ y ∈ S, σ x y = ∑ x ∈ S, u' x := Finset.sum_congr rfl fun x hx => pσ.left x hx
    rw [this]
    linarith

end LostMove
