module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Review.SymmCountCollisionProof.Slow

@[expose] public section

/-! # Collision growth for spread laws -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset Module
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {W : Type} [AddCommGroup W] [Module (ZMod p) W] [Fintype W]

/-- The image law in a quotient. -/
def push (H : Submodule (ZMod p) W) (μ : W → ℝ) (z : W ⧸ H) : ℝ :=
  ∑ x ∈ univ.filter (fun x => H.mkQ x = z), μ x

theorem sum_push (H : Submodule (ZMod p) W) (μ : W → ℝ) (S : Finset (W ⧸ H)) :
    ∑ z ∈ S, push H μ z = ∑ x ∈ univ.filter (fun x => H.mkQ x ∈ S), μ x := by
  unfold push
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun x => H.mkQ x ∈ S) (t := S) (g := H.mkQ)
    (fun x hx => (mem_filter.1 hx).2)]
  refine sum_congr rfl fun z hz => sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro rfl; exact ⟨hz, rfl⟩
  · exact fun h => h.2

theorem IsLaw.push {μ : W → ℝ} (h : IsLaw μ) (H : Submodule (ZMod p) W) : IsLaw (push H μ) :=
  ⟨fun z => sum_nonneg fun x _ => h.nonneg x, by rw [sum_push]; simp [h.total]⟩

theorem push_conv (H : Submodule (ZMod p) W) (f g : W → ℝ) :
    push H (conv f g) = conv (push H f) (push H g) := by
  funext z
  have e : conv (push H f) (push H g) z = ∑ x, f x * push H g (z - H.mkQ x) := by
    unfold conv
    rw [← sum_fiberwise_of_maps_to (s := (univ : Finset W)) (t := (univ : Finset (W ⧸ H)))
      (g := H.mkQ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun y _ => ?_
    change (∑ x ∈ univ.filter (fun x => H.mkQ x = y), f x) * _ = _
    rw [sum_mul]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]
  rw [e]
  unfold push conv
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum]
  congr 1
  refine sum_bij (fun y _ => y - x) ?_ ?_ ?_ ?_
  · intro y hy
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [map_sub, (mem_filter.1 hy).2]
  · intro a _ b _ h; exact sub_left_injective h
  · intro y hy
    refine ⟨y + x, mem_filter.2 ⟨mem_univ _, ?_⟩, by abel⟩
    rw [map_add, (mem_filter.1 hy).2]; abel
  · intro y _; rfl

/-- The binary logarithm of the order of the quotient by `H`. -/
def bits (H : Submodule (ZMod p) W) : ℝ := finrank (ZMod p) (W ⧸ H) * Real.logb 2 p

theorem logp_pos : 0 < Real.logb 2 p :=
  Real.logb_pos one_lt_two (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem bits_nonneg (H : Submodule (ZMod p) W) : 0 ≤ bits H :=
  mul_nonneg (Nat.cast_nonneg _) logp_pos.le

theorem card_eq_bits {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V] :
    (Nat.card V : ℝ) = (2:ℝ)^(finrank (ZMod p) V * Real.logb 2 p) := by
  have : Nat.card V = p ^ finrank (ZMod p) V := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  rw [this, mul_comm, Real.rpow_mul two_pos.le,
    Real.rpow_logb two_pos (by norm_num) (by exact_mod_cast (Fact.out : p.Prime).pos)]
  push_cast; rw [Real.rpow_natCast]

theorem bits_comap (H : Submodule (ZMod p) W) (H' : Submodule (ZMod p) (W ⧸ H)) :
    bits (H'.comap H.mkQ) + finrank (ZMod p) H' * Real.logb 2 p = bits H := by
  have h1 : finrank (ZMod p) (W ⧸ H'.comap H.mkQ) + finrank (ZMod p) H' = finrank (ZMod p) (W ⧸ H) := by
    have e : LinearMap.ker (H'.mkQ.comp H.mkQ) = H'.comap H.mkQ := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    have q := LinearMap.quotKerEquivOfSurjective (H'.mkQ.comp H.mkQ)
      (H'.mkQ_surjective.comp H.mkQ_surjective)
    rw [e] at q
    rw [q.finrank_eq, Submodule.finrank_quotient_add_finrank]
  unfold bits
  rw [← h1]; push_cast; ring

/-- One doubling raises the slope of the entropy on every quotient. -/
theorem growth_step {C : ℕ} (hFR : FreimanRuzsa p C) (S : W → ℝ) (hS : IsLaw S) (β D θ : ℝ)
    (hβ : 0 < β) (hθ : 0 < θ) (hβθ : β ≤ 1 - θ) (hD : 0 ≤ D)
    (h : ∀ H : Submodule (ZMod p) W, collide (push H S) ≤ (2:ℝ)^(D - β * bits H))
    (H : Submodule (ZMod p) W) :
    collide (push H (conv S S)) ≤
      (2:ℝ)^((2*D+8) - (1 + θ/(2*(2*slowConstant C+4))) * β * bits H) := by
  have hC : 32 ≤ slowConstant C := by
    unfold slowConstant; have : (0:ℝ) ≤ C := Nat.cast_nonneg C; linarith
  set c := θ/(2*(2*slowConstant C+4)) with hc
  have hc0 : 0 < c := by positivity
  have hcC : c * (2*slowConstant C+4) = θ/2 := by rw [hc]; field_simp
  have hμ := hS.push H
  set n := bits H with hn
  have hn0 : 0 ≤ n := bits_nonneg H
  rw [push_conv]
  by_cases hcase : c * (β*n) ≤ D + 8
  · refine (collide_conv_law hμ).trans ((h H).trans (pow_two_le ?_))
    nlinarith
  push Not at hcase
  by_contra hcon
  have hcon := not_le.1 hcon
  obtain ⟨H', x, k1, k2⟩ := slow hFR (push H S) hμ (β*n) D (c*(β*n) - D - 8) hD (by linarith) (h H)
    (le_trans (pow_two_le (by linarith)) hcon.le)
  rw [show D + (c*(β*n) - D - 8) + 8 = c*(β*n) by ring] at k1 k2
  obtain ⟨x₀, rfl⟩ := H.mkQ_surjective x
  have hq := h (H'.comap H.mkQ)
  have e1 : push (H'.comap H.mkQ) S ((H'.comap H.mkQ).mkQ x₀) =
      ∑ y ∈ univ.filter (fun y => y - H.mkQ x₀ ∈ H'), push H S y := by
    rw [sum_push]
    unfold push
    refine sum_congr ?_ fun _ _ => rfl
    ext y
    simp only [mem_filter, mem_univ, true_and]
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, map_sub]
  have k3 : ((2:ℝ)^(-(slowConstant C * (c*(β*n)))))^2 ≤ collide (push (H'.comap H.mkQ) S) := by
    calc _ ≤ (push (H'.comap H.mkQ) S ((H'.comap H.mkQ).mkQ x₀))^2 := by
          rw [e1]; gcongr
      _ ≤ _ := single_le_sum (f := fun z => push (H'.comap H.mkQ) S z ^ 2)
          (fun _ _ => sq_nonneg _) (mem_univ _)
  have k4 := k3.trans hq
  rw [pow_two_nat, Real.rpow_le_rpow_left_iff one_lt_two] at k4
  rw [card_eq_bits (p := p), Real.rpow_le_rpow_left_iff one_lt_two] at k1
  have k5 := bits_comap H H'
  push_cast at k4
  have hh : 0 < β * n := by
    by_contra h0
    have : c * (β*n) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc0.le (not_lt.1 h0)
    linarith
  have hL : D ≤ c*(β*n) := by linarith
  have k6 : β * (n - β*n - 3*(c*(β*n))) ≤ D + slowConstant C * (c*(β*n)) * 2 := by
    have : β * (n - β*n - 3*(c*(β*n))) ≤ β * bits (H'.comap H.mkQ) := by
      refine mul_le_mul_of_nonneg_left ?_ hβ.le; linarith
    linarith
  have k7 : β * (3*(c*(β*n))) ≤ 3*(c*(β*n)) := by
    have : β ≤ 1 := by linarith
    have : 0 ≤ 3*(c*(β*n)) := by positivity
    nlinarith
  have k8 : (1-β)*(β*n) ≤ (c * (2*slowConstant C+4)) * (β*n) := by nlinarith
  rw [hcC] at k8
  have k9 : θ * (β*n) ≤ (1-β)*(β*n) := by gcongr; linarith
  nlinarith

end FiniteMath.SymmCount
