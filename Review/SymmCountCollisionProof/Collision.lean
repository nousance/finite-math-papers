module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Review.SymmCountCollisionProof.Growth

@[expose] public section

/-! # Collision entropy of repeated sums of a spread law -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset Module
open scoped Classical

section
variable {G : Type} [AddCommGroup G] [Fintype G]

/-- The law of a sum of `m` independent copies. -/
def sumLaw (μ : G → ℝ) : ℕ → G → ℝ
  | 0 => fun x => if x = 0 then 1 else 0
  | m+1 => conv μ (sumLaw μ m)

theorem conv_assoc (f g h : G → ℝ) : conv (conv f g) h = conv f (conv g h) := by
  funext z
  unfold conv
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  refine (Fintype.sum_equiv (Equiv.subRight x) _ _ fun y => ?_)
  simp only [Equiv.subRight_apply, mul_assoc]
  rw [show z - x - (y - x) = z - y by abel]

theorem zero_conv (f : G → ℝ) : conv (fun x => if x = 0 then 1 else 0) f = f := by
  funext z
  unfold conv
  rw [sum_eq_single 0 (fun x _ h => by simp [h]) (by simp)]
  simp

theorem sumLaw_add (μ : G → ℝ) (a b : ℕ) :
    sumLaw μ (a+b) = conv (sumLaw μ a) (sumLaw μ b) := by
  induction a with
  | zero => rw [Nat.zero_add]; exact (zero_conv _).symm
  | succ a ih =>
    rw [Nat.add_right_comm]
    change conv μ (sumLaw μ (a+b)) = conv (conv μ (sumLaw μ a)) _
    rw [ih, conv_assoc]

theorem IsLaw.sumLaw {μ : G → ℝ} (h : IsLaw μ) (m : ℕ) : IsLaw (sumLaw μ m) := by
  induction m with
  | zero => exact ⟨fun x => by simp only [SymmCount.sumLaw]; split_ifs <;> norm_num, by simp [SymmCount.sumLaw]⟩
  | succ m ih => exact h.conv ih

/-- More summands never raise the collision probability. -/
theorem collide_sumLaw_le {μ : G → ℝ} (h : IsLaw μ) (a b : ℕ) :
    collide (sumLaw μ (a+b)) ≤ collide (sumLaw μ b) := by
  rw [sumLaw_add]; exact collide_conv_law (h.sumLaw a)

theorem sumLaw_one (μ : G → ℝ) : sumLaw μ 1 = μ := by
  change conv μ (sumLaw μ 0) = μ
  rw [conv_comm]; exact zero_conv μ
end

variable {p : ℕ} [Fact p.Prime] {W : Type} [AddCommGroup W] [Module (ZMod p) W] [Fintype W]

/-- A law is `K`-spread, with the whole space as affine span, if an affine subspace of
codimension `c` has mass at most `2^(-c/K)`. -/
def Spread (p : ℕ) [Fact p.Prime] {W : Type} [AddCommGroup W] [Module (ZMod p) W] [Fintype W]
    (K : ℝ) (μ : W → ℝ) : Prop :=
  ∀ (H : Submodule (ZMod p) W) (x : W),
    ∑ y ∈ univ.filter (fun y => y - x ∈ H), μ y ≤ (2:ℝ)^(-(finrank (ZMod p) (W ⧸ H) : ℝ) / K)

/-- Entropy at slope `β` on every quotient after `j` doublings. -/
def Slope (p : ℕ) [Fact p.Prime] {W : Type} [AddCommGroup W] [Module (ZMod p) W] [Fintype W]
    (μ : W → ℝ) (j : ℕ) (β : ℝ) : Prop :=
  ∀ H : Submodule (ZMod p) W,
    collide (push H (sumLaw μ (2^j))) ≤ (2:ℝ)^(8*((2:ℝ)^j - 1) - β * bits H)

theorem Slope.mono {μ : W → ℝ} {j : ℕ} {β β' : ℝ} (h : Slope p μ j β) (hb : β' ≤ β) :
    Slope p μ j β' := fun H => (h H).trans (pow_two_le (by
  have := mul_le_mul_of_nonneg_right hb (bits_nonneg H); linarith))

theorem slope_zero {μ : W → ℝ} (hμ : IsLaw μ) {K : ℝ} (hs : Spread p K μ) :
    Slope p μ 0 (1/(K*Real.logb 2 p)) := by
  intro H
  rw [pow_zero, sumLaw_one, pow_zero, sub_self, mul_zero, zero_sub]
  have hl := logp_pos (p := p)
  have e : (2:ℝ)^(-(1/(K*Real.logb 2 p) * bits H)) = (2:ℝ)^(-(finrank (ZMod p) (W ⧸ H) : ℝ) / K) := by
    congr 1; unfold bits; field_simp
  rw [e]
  have atom : ∀ z, push H μ z ≤ (2:ℝ)^(-(finrank (ZMod p) (W ⧸ H) : ℝ) / K) := by
    intro z
    obtain ⟨x, rfl⟩ := H.mkQ_surjective z
    refine le_trans (le_of_eq ?_) (hs H x)
    unfold push
    refine sum_congr ?_ fun _ _ => rfl
    ext y
    simp only [mem_filter, mem_univ, true_and]
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  calc collide (push H μ) ≤ ∑ z, (2:ℝ)^(-(finrank (ZMod p) (W ⧸ H) : ℝ) / K) * push H μ z :=
        sum_le_sum fun z _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (atom z) ((hμ.push H).nonneg z)
    _ = _ := by rw [← mul_sum, (hμ.push H).total, mul_one]

theorem slope_succ {C : ℕ} (hFR : FreimanRuzsa p C) {μ : W → ℝ} (hμ : IsLaw μ) {j : ℕ} {β θ : ℝ}
    (hβ : 0 < β) (hθ : 0 < θ) (hβθ : β ≤ 1 - θ) (h : Slope p μ j β) :
    Slope p μ (j+1) ((1 + θ/(2*(2*slowConstant C+4))) * β) := by
  intro H
  have hj : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ one_le_two
  have := growth_step hFR (sumLaw μ (2^j)) (hμ.sumLaw _) β (8*((2:ℝ)^j - 1)) θ hβ hθ hβθ
    (by linarith) h H
  rw [← sumLaw_add] at this
  rw [show 2^(j+1) = 2^j + 2^j by ring]
  refine this.trans (le_of_eq ?_)
  congr 1; ring

theorem slope_low {C : ℕ} (hFR : FreimanRuzsa p C) {μ : W → ℝ} (hμ : IsLaw μ) {β : ℝ}
    (hβ : 0 < β) (h : Slope p μ 0 β) (a : ℕ) :
    Slope p μ a (min (1/2) ((1 + 1/(4*(2*slowConstant C+4)))^a * β)) := by
  have hC : 0 < 2*slowConstant C+4 := by unfold slowConstant; positivity
  induction a with
  | zero => exact h.mono (by simp)
  | succ a ih =>
    have := slope_succ hFR hμ (θ := 1/2) (by positivity) (by norm_num)
      (by have := min_le_left (1/2:ℝ) ((1 + 1/(4*(2*slowConstant C+4)))^a * β); linarith) ih
    refine this.mono ?_
    rw [show (1:ℝ)/2/(2*(2*slowConstant C+4)) = 1/(4*(2*slowConstant C+4)) by field_simp; ring]
    set r := 1 + 1/(4*(2*slowConstant C+4)) with hr
    have r1 : 1 ≤ r := by rw [hr]; have : 0 < 1/(4*(2*slowConstant C+4)) := by positivity
                          linarith
    rcases min_choice (1/2:ℝ) (r^a*β) with q | q <;> rw [q]
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (le_of_eq (by ring))

theorem slope_high {C : ℕ} (hFR : FreimanRuzsa p C) {μ : W → ℝ} (hμ : IsLaw μ) {a : ℕ}
    (h : Slope p μ a (1/2)) (b : ℕ) :
    Slope p μ (a+b) (1 - (1 - 1/(4*(2*slowConstant C+4)))^b / 2) := by
  have hC : 1 ≤ 2*slowConstant C+4 := by
    unfold slowConstant; have : (0:ℝ) ≤ C := Nat.cast_nonneg C; linarith
  set κ := 1/(4*(2*slowConstant C+4)) with hκ
  have k0 : 0 < κ := by positivity
  have k1 : κ < 1 := by rw [hκ, div_lt_one (by positivity)]; linarith
  induction b with
  | zero => exact h.mono (by norm_num)
  | succ b ih =>
    set g := (1-κ)^b / 2 with hg
    have g0 : 0 < g := by have : 0 < 1 - κ := by linarith
                          positivity
    have g1 : g ≤ 1/2 := by
      have := pow_le_one₀ (n := b) (by linarith : (0:ℝ) ≤ 1 - κ) (by linarith); rw [hg]; linarith
    have := slope_succ hFR hμ (θ := g) (by linarith) g0 le_rfl ih
    refine this.mono ?_
    rw [show g/(2*(2*slowConstant C+4)) = 2*κ*g by rw [hκ]; field_simp; ring,
      show (1-κ)^(b+1)/2 = g*(1-κ) by rw [hg]; ring]
    nlinarith [mul_nonneg (mul_nonneg k0.le g0.le) (by linarith : (0:ℝ) ≤ 1 - 2*g)]

theorem near_pow (x : ℝ) (hx : 1 ≤ x) : ∃ u : ℕ, x ≤ (2:ℝ)^u ∧ (2:ℝ)^u ≤ 2*x := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near hx one_lt_two
  exact ⟨n+1, h2.le, by rw [pow_succ]; linarith⟩

/-- Collision growth on every quotient at once, uniformly in `K` and `θ`. -/
theorem collision_slope (p : ℕ) [Fact p.Prime] (C : ℕ) (hFR : FreimanRuzsa p C) :
    ∃ c : ℕ, ∀ K θ : ℝ, 1 ≤ K → 0 < θ → θ < 1 → ∃ j : ℕ, (2:ℝ)^j ≤ (2*K/θ)^c ∧
      ∀ (W : Type) [AddCommGroup W] [Module (ZMod p) W] [Fintype W] (μ : W → ℝ),
        IsLaw μ → Spread p K μ →
        Slope p μ j (1-θ) := by
  have hC : 1 ≤ 2*slowConstant C+4 := by
    unfold slowConstant; have : (0:ℝ) ≤ C := Nat.cast_nonneg C; linarith
  set κ := 1/(4*(2*slowConstant C+4)) with hκ
  have k0 : 0 < κ := by positivity
  have k1 : κ < 1 := by rw [hκ, div_lt_one (by positivity)]; linarith
  have hl := logp_pos (p := p)
  obtain ⟨N, hN⟩ := exists_nat_ge (1/κ)
  have n1 : 2 ≤ (1+κ)^N := by
    have := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ κ) N
    have : 1 ≤ N * κ := by rwa [div_le_iff₀ k0] at hN
    linarith
  have n2 : (1-κ)^N ≤ 1/2 := by
    have h1 : (1-κ)^N * (1+κ)^N ≤ 1 := by
      rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
    have h0 : 0 ≤ (1-κ)^N := pow_nonneg (by linarith) N
    nlinarith
  obtain ⟨e, he⟩ : ∃ e : ℕ, 2 * max 1 (Real.logb 2 p) * 2 ≤ (2:ℝ)^e := by
    obtain ⟨u, hu, -⟩ := near_pow (2 * max 1 (Real.logb 2 p) * 2) (by
      have := le_max_left 1 (Real.logb 2 p); linarith)
    exact ⟨u, hu⟩
  refine ⟨N*(e+1), fun K θ hK h0 h1 => ?_⟩
  obtain ⟨u, u1, u2⟩ := near_pow (K * max 1 (Real.logb 2 p)) (by
    have := le_max_left 1 (Real.logb 2 p); nlinarith)
  obtain ⟨v, v1, v2⟩ := near_pow (1/θ) (by rw [le_div_iff₀ h0]; linarith)
  refine ⟨N*u + N*v, ?_, ?_⟩
  · have b2 : 2 ≤ 2*K/θ := by rw [le_div_iff₀ h0]; nlinarith
    have hm : (0:ℝ) < max 1 (Real.logb 2 p) := lt_of_lt_of_le one_pos (le_max_left _ _)
    calc (2:ℝ)^(N*u+N*v) = ((2:ℝ)^u * (2:ℝ)^v)^N := by rw [← pow_add, ← pow_mul]; congr 1; ring
      _ ≤ ((2 * (K * max 1 (Real.logb 2 p))) * (2 * (1/θ)))^N := by gcongr
      _ = ((2 * max 1 (Real.logb 2 p) * 2) * (K/θ))^N := by congr 1; ring
      _ ≤ ((2:ℝ)^e * (2*K/θ))^N := by
          gcongr
          linarith
      _ ≤ ((2*K/θ)^e * (2*K/θ))^N := by gcongr
      _ = _ := by rw [← pow_succ, ← pow_mul, Nat.mul_comm]
  · intro W _ _ _ μ hμ hs
    have hβ : 0 < 1/(K*Real.logb 2 p) := by positivity
    have s1 : Slope p μ (N*u) (1/2) := by
      refine (slope_low hFR hμ hβ (slope_zero hμ hs) (N*u)).mono (le_min le_rfl ?_)
      rw [← hκ]
      have : (2:ℝ)^u ≤ (1+κ)^(N*u) := by rw [pow_mul]; gcongr
      have h2 : K * Real.logb 2 p ≤ (2:ℝ)^u := le_trans (by gcongr; exact le_max_right _ _) u1
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      have : 0 < K * Real.logb 2 p := by positivity
      linarith
    refine (slope_high hFR hμ s1 (N*v)).mono ?_
    rw [← hκ]
    have : (1-κ)^(N*v) ≤ (1/2)^v := by
      rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg (by linarith) N) n2 v
    have h3 : (1/2:ℝ)^v ≤ θ := by
      rw [div_le_iff₀ h0] at v1
      rw [one_div, inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]; linarith
    linarith

/-- Collision growth, with the dependence on `K` and `θ` uniform. The number of summands is a
power of two at most `(2K/θ)^c`, where `c` depends on `p` and on the exponent in the
Freiman-Ruzsa theorem only. -/
theorem collision_growth (p : ℕ) [Fact p.Prime] (C : ℕ) (hFR : FreimanRuzsa p C) :
    ∃ c : ℕ, ∀ K θ : ℝ, 1 ≤ K → 0 < θ → θ < 1 → ∃ j : ℕ, (2:ℝ)^j ≤ (2*K/θ)^c ∧
      ∀ (W : Type) [AddCommGroup W] [Module (ZMod p) W] [Fintype W] (μ : W → ℝ),
        IsLaw μ → Spread p K μ →
        collide (sumLaw μ (2^j)) ≤
          (2:ℝ)^(8*(2:ℝ)^j - (1-θ) * (finrank (ZMod p) W * Real.logb 2 p)) := by
  obtain ⟨c, hc⟩ := collision_slope p C hFR
  refine ⟨c, fun K θ hK h0 h1 => ?_⟩
  obtain ⟨j, hj, hs⟩ := hc K θ hK h0 h1
  refine ⟨j, hj, fun W _ _ _ μ hμ hsp => ?_⟩
  · have := hs W μ hμ hsp ⊥
    have hb : bits (⊥ : Submodule (ZMod p) W) = finrank (ZMod p) W * Real.logb 2 p := by
      unfold bits; rw [(Submodule.quotEquivOfEqBot _ rfl).finrank_eq]
    have hc : collide (sumLaw μ (2^j)) =
        collide (push (⊥ : Submodule (ZMod p) W) (sumLaw μ (2^j))) := by
      refine Fintype.sum_equiv (Submodule.quotEquivOfEqBot _ rfl).symm.toEquiv _ _ fun x => ?_
      congr 1
      unfold push
      rw [sum_eq_single x]
      · intro y hy hne
        exact absurd ((Submodule.quotEquivOfEqBot (⊥ : Submodule (ZMod p) W) rfl).symm.injective
          (mem_filter.1 hy).2) hne
      · intro h; exact (h (mem_filter.2 ⟨mem_univ _, rfl⟩)).elim
    rw [hc, ← hb]
    exact this.trans (pow_two_le (by linarith))

end FiniteMath.SymmCount
