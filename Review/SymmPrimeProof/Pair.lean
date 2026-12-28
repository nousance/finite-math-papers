module

public import Review.SymmCountRectangleProof.Digit

@[expose] public section

/-! # Biased pairings over the field of order `p`

The bound of the paper with its constants: a pairing of two spread laws with bias `γ` has at most
`4(8m + m² log₂(1/γ))` bits, where `m` is a number of summands from collision growth. -/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section
namespace FiniteMath.SymmPrime
open FiniteMath.SymmCount Finset Module
open scoped Classical

/-- Collision growth at `θ = 1/4` with `m` summands. -/
def GrowthAt (p : ℕ) [Fact p.Prime] (K : ℝ) (m : ℕ) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module (ZMod p) W] [Fintype W] (μ : W → ℝ),
    IsLaw μ → Spread p K μ →
    collide (sumLaw μ m) ≤ (2:ℝ)^(8*(m:ℝ) - (1-1/4) * (finrank (ZMod p) W * Real.logb 2 p))

variable {p : ℕ} [Fact p.Prime]

theorem spread_of_mod {W : Type} [AddCommGroup W] [Module (ZMod p) W] [Fintype W] {K : ℝ}
    {μ : W → ℝ} (h : SpreadMod p K μ) : Spread p K μ := by
  intro H x
  have p1 : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have := h H.toAddSubgroup (fun x => by
    have : p • x = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
    rw [this]; exact H.zero_mem) x
  rw [index_eq, Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one p1, mul_one] at this
  exact this

theorem growth_group {K : ℝ} {m : ℕ} (hm : GrowthAt p K m) (G : Type) [AddCommGroup G] [Fintype G]
    (hG : ∀ x : G, p • x = 0) (μ : G → ℝ) (hμ : IsLaw μ) (h : SpreadMod p K μ) :
    collide (sumLaw μ m) ≤ (2:ℝ)^(8*(m:ℝ) - 3/4 * Real.logb 2 (Fintype.card G)) := by
  letI : Module (ZMod p) G := AddCommGroup.zmodModule hG
  have := hm G μ hμ (spread_of_mod h)
  refine this.trans (le_of_eq ?_)
  congr 1
  have e : (Fintype.card G : ℝ) = (2:ℝ)^(finrank (ZMod p) G * Real.logb 2 p) := by
    rw [← card_eq_bits, Nat.card_eq_fintype_card]
  rw [e, Real.logb_rpow two_pos (by norm_num)]; ring

/-- The number of bits of a biased pairing. -/
def cost (m : ℕ) (γ : ℝ) : ℝ := 4*(8*(m:ℝ) + (m:ℝ)^2 * Real.logb 2 (1/γ))

theorem character_pair {K : ℝ} {m : ℕ} (hm : GrowthAt p K m)
    (G : Type) [AddCommGroup G] [Fintype G] (hG : ∀ x : G, p • x = 0)
    (I J : Type) [Fintype I] [Fintype J] (P : I → ℝ) (Q : J → ℝ)
    (p0 : ∀ i, 0 ≤ P i) (p1 : ∑ i, P i = 1) (q0 : ∀ j, 0 ≤ Q j) (q1 : ∑ j, Q j = 1)
    (a : I → G) (b : J → AddChar G ℂ)
    (sa : SpreadMod p K (labelLaw a P)) (sb : SpreadMod p K (labelLaw b Q))
    (f : I → ℂ) (g : J → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ j, ‖g j‖ ≤ 1)
    (γ : ℝ) (h0 : 0 < γ) (hγ : γ ≤ ‖∑ i, ∑ j, (P i : ℂ) * Q j * (f i * g j * b j (a i))‖) :
    Real.logb 2 (Fintype.card G) ≤ cost m γ := by
  have lμ := labelLaw_isLaw a P p0 p1
  have lν := labelLaw_isLaw b Q q0 q1
  have e1 := growth_group hm G hG _ lμ sa
  have e2 := growth_group hm (AddChar G ℂ) (fun χ => by
    ext x
    rw [AddChar.nsmul_apply, ← AddChar.map_nsmul_eq_pow, hG, AddChar.map_zero_eq_one]; rfl) _ lν sb
  rw [AddChar.card_eq] at e2
  have key := pairing_bound (labelLaw a P) (labelLaw b Q) lμ lν
    (fun z => ∑ i ∈ univ.filter (fun i => a i = z), (P i : ℂ) * f i)
    (fun z => ∑ j ∈ univ.filter (fun j => b j = z), (Q j : ℂ) * g j)
    (label_norm a P p0 f hf) (label_norm b Q q0 g hg) m
  have hsum : ‖∑ χ : AddChar G ℂ, (∑ j ∈ univ.filter (fun j => b j = χ), (Q j : ℂ) * g j) *
      ∑ x, (∑ i ∈ univ.filter (fun i => a i = x), (P i : ℂ) * f i) * χ x‖ =
      ‖∑ i, ∑ j, (P i : ℂ) * Q j * (f i * g j * b j (a i))‖ := by
    congr 1
    rw [label_sum b (fun j => (Q j : ℂ) * g j)
      (fun χ => ∑ x, (∑ i ∈ univ.filter (fun i => a i = x), (P i : ℂ) * f i) * χ x)]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [label_sum a (fun i => (P i : ℂ) * f i) (fun x => b j x), mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [hsum] at key
  set V := Real.logb 2 (Fintype.card G) with hV
  have cG : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card G : ℝ) = (2:ℝ)^V := by
    rw [hV, Real.rpow_logb two_pos (by norm_num) cG]
  have hγ2 : γ = (2:ℝ)^(-Real.logb 2 (1/γ)) := by
    rw [one_div, Real.logb_inv, neg_neg, Real.rpow_logb two_pos (by norm_num) h0]
  have low : ((γ^m)^m)^2 ≤ (2:ℝ)^(V + ((8*(m:ℝ) - 3/4*V) + (8*(m:ℝ) - 3/4*V))) := by
    rw [Real.rpow_add two_pos, Real.rpow_add two_pos, ← hcard]
    calc ((γ^m)^m)^2 ≤ ((‖∑ i, ∑ j, (P i : ℂ) * Q j * (f i * g j * b j (a i))‖^m)^m)^2 := by gcongr
      _ ≤ _ := key
      _ ≤ _ := by
        have := collide_nonneg (sumLaw (labelLaw b Q) m)
        gcongr
  have e : ((γ^m)^m)^2 = (2:ℝ)^(-Real.logb 2 (1/γ) * ((m*m*2 : ℕ) : ℝ)) := by
    rw [Real.rpow_mul two_pos.le, Real.rpow_natCast, ← hγ2]
    ring
  rw [e, Real.rpow_le_rpow_left_iff one_lt_two] at low
  push_cast at low
  unfold cost
  nlinarith

variable {H J : Type} [AddCommGroup H] [Fintype H] [AddCommGroup J] [Fintype J]

/-- A biased bilinear form with values in the prime field has a small image. -/
theorem image_pair {K : ℝ} {m : ℕ} (hm : GrowthAt p K m) (T : H →+ J →+ ZMod p)
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ ≠ 1) (I₁ I₂ : Type) [Fintype I₁] [Fintype I₂]
    (P : I₁ → ℝ) (Q : I₂ → ℝ) (p0 : ∀ i, 0 ≤ P i) (p1 : ∑ i, P i = 1) (q0 : ∀ j, 0 ≤ Q j)
    (q1 : ∑ j, Q j = 1) (a : I₁ → H) (b : I₂ → J) (sa : SpreadMod p K (labelLaw a P))
    (sb : SpreadMod p K (labelLaw b Q)) (f : I₁ → ℂ) (g : I₂ → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1)
    (hg : ∀ j, ‖g j‖ ≤ 1) (γ : ℝ) (h0 : 0 < γ)
    (hγ : γ ≤ ‖∑ i, ∑ j, (P i : ℂ) * Q j * (f i * g j * ψ (T (a i) (b j)))‖) :
    Real.logb 2 (Nat.card T.range) ≤ cost m γ := by
  have hk : ∀ x : (rowChar T ψ).range, p • x = 0 := by
    rintro ⟨_, h, rfl⟩
    refine Subtype.ext (DFunLike.ext _ _ fun l => ?_)
    change (p • rowChar T ψ h) l = 1
    rw [← map_nsmul, rowChar_apply, map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]
  have key := character_pair hm (rowChar T ψ).range hk I₁ I₂ P Q p0 p1 q0 q1
    (fun i => (rowChar T ψ).rangeRestrict (a i)) (fun j => evalChar _ (b j))
    (sa.push _ (rowChar T ψ).rangeRestrict_surjective)
    (sb.push _ (evalChar_surjective _)) f g hf hg γ h0 hγ
  refine le_trans ?_ key
  have h1 : Nat.card T.range ≤ Nat.card (rowChar T ψ).range := by
    rw [← AddSubgroup.index_ker, ← AddSubgroup.index_ker]
    refine Nat.le_of_dvd (Nat.pos_of_ne_zero (AddSubgroup.index_ne_zero_of_finite))
      (AddSubgroup.index_dvd_of_le fun h hh => ?_)
    have hh' : ∀ l, ψ (T h l) = 1 := fun l => by
      rw [← rowChar_apply, (AddMonoidHom.mem_ker).1 hh]; rfl
    refine (AddMonoidHom.mem_ker).2 (AddMonoidHom.ext fun l => ?_)
    by_contra hne
    apply hψ
    ext z
    have e : z = T h ((z * (T h l)⁻¹).val • l) := by
      rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    rw [e, hh']; rfl
  rw [Nat.card_eq_fintype_card (α := (rowChar T ψ).range)] at h1
  exact Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast Nat.card_pos) (by exact_mod_cast h1)

/-- More zeros than at random force a biased character. -/
theorem fourier_gap {X Y : Type} (P : Finset X) (Q : Finset Y) (hP : P.Nonempty)
    (hQ : Q.Nonempty) (z : X → Y → ZMod p) (ρ : ℝ) (hρ : 1 < p * ρ)
    (hz : ρ * (P.card * Q.card) ≤ ((P ×ˢ Q).filter fun t => z t.1 t.2 = 0).card) :
    ∃ ψ : AddChar (ZMod p) ℂ, ψ ≠ 1 ∧
      (p*ρ-1)/p * (P.card * Q.card) ≤ ‖∑ x ∈ P, ∑ y ∈ Q, ψ (z x y)‖ := by
  by_contra hcon
  push Not at hcon
  have q0 : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have m0 : (0:ℝ) < P.card * Q.card := by
    have := hP.card_pos; have := hQ.card_pos; positivity
  have e : ∑ ψ : AddChar (ZMod p) ℂ, ∑ x ∈ P, ∑ y ∈ Q, ψ (z x y) =
      p * ((P ×ˢ Q).filter fun t => z t.1 t.2 = 0).card := by
    have e0 : ∀ ψ : AddChar (ZMod p) ℂ, ∑ x ∈ P, ∑ y ∈ Q, ψ (z x y) =
        ∑ t ∈ P ×ˢ Q, ψ (z t.1 t.2) := fun ψ =>
        (sum_product P Q (fun t => ψ (z t.1 t.2))).symm
    simp only [e0]
    rw [sum_comm]
    simp only [AddChar.sum_apply_eq_ite, ZMod.card]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have h1 : (p:ℝ) * ((P ×ˢ Q).filter fun t => z t.1 t.2 = 0).card ≤
      ∑ ψ : AddChar (ZMod p) ℂ, ‖∑ x ∈ P, ∑ y ∈ Q, ψ (z x y)‖ := by
    refine le_trans (le_of_eq ?_) (norm_sum_le _ _)
    rw [e, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  rw [← add_sum_erase _ _ (mem_univ (1 : AddChar (ZMod p) ℂ))] at h1
  have h2 : ‖∑ x ∈ P, ∑ y ∈ Q, (1 : AddChar (ZMod p) ℂ) (z x y)‖ = P.card * Q.card := by
    simp only [one_apply, sum_const, nsmul_eq_mul, mul_one, norm_mul, Complex.norm_natCast]
  have h3 : ∑ ψ ∈ univ.erase (1 : AddChar (ZMod p) ℂ), ‖∑ x ∈ P, ∑ y ∈ Q, ψ (z x y)‖ ≤
      ((p:ℝ) - 1) * ((p*ρ-1)/p * (P.card * Q.card)) := by
    calc _ ≤ ∑ _ψ ∈ univ.erase (1 : AddChar (ZMod p) ℂ), (p*ρ-1)/p * (P.card * Q.card : ℝ) :=
          sum_le_sum fun ψ hψ => (hcon ψ (ne_of_mem_erase hψ)).le
      _ = _ := by
          rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, AddChar.card_eq,
            ZMod.card, Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
  rw [h2] at h1
  have h5 := mul_le_mul_of_nonneg_left hz q0.le
  set M : ℝ := P.card * Q.card
  have h6 : (p:ℝ)*(ρ*M) ≤ M + (p-1)*((p*ρ-1)/p*M) := by linarith
  have h7 : (p-1)*((p*ρ-1)/p*M) = (p*ρ-1)*M - (p*ρ-1)*M/p := by field_simp
  have h8 : 0 < (p*ρ-1)*M/p := by
    have : 0 < p*ρ-1 := by linarith
    positivity
  rw [h7] at h6
  nlinarith

end FiniteMath.SymmPrime
