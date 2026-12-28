module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.Index
public import Review.SymmCountMixingProof.OneConv

@[expose] public section

/-! # Collision mixing in finite abelian groups of prime-power exponent -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset Module
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- The binary collision entropy. -/
def entropy {H : Type} [Fintype H] (μ : H → ℝ) : ℝ := -Real.logb 2 (collide μ)

theorem collide_eq {H : Type} [AddCommGroup H] [Fintype H] {μ : H → ℝ} (h : IsLaw μ) :
    collide μ = (2:ℝ)^(-entropy μ) := by
  rw [entropy, neg_neg, Real.rpow_logb two_pos (by norm_num) (collide_pos h)]

theorem le_entropy {H : Type} [AddCommGroup H] [Fintype H] {μ : H → ℝ} (h : IsLaw μ) {x : ℝ} :
    x ≤ entropy μ ↔ collide μ ≤ (2:ℝ)^(-x) := by
  rw [collide_eq h, Real.rpow_le_rpow_left_iff one_lt_two, neg_le_neg_iff]

theorem entropy_nonneg {H : Type} [AddCommGroup H] [Fintype H] {μ : H → ℝ} (h : IsLaw μ) :
    0 ≤ entropy μ := by
  rw [le_entropy h, neg_zero, Real.rpow_zero]; exact collide_le_one h

/-- The one-convolution inequality for entropies. -/
theorem one_convolution_entropy (p : ℕ) (N : AddSubgroup G) (S : G → ℝ) (hS : IsLaw S)
    (hN : ∀ x, S x ≠ 0 → p • x ∈ N) :
    entropy (image' (QuotientAddGroup.mk' N) S) + entropy (image' (nsmulAddMonoidHom p) S) ≤
      entropy S + layerConstant p * (entropy (conv S S) - entropy S + 8) := by
  have hc := hS.conv hS
  have hD : 0 ≤ entropy (conv S S) - entropy S := by
    rw [sub_nonneg, le_entropy hc, ← collide_eq hS]; exact collide_conv_law hS
  have h := one_convolution p N S hS hN _ hD (by
    rw [collide_eq hS, collide_eq hc, pow_two_mul]; exact pow_two_le (by linarith))
  rw [collide_eq hS, collide_eq (hS.image' _), collide_eq (hS.image' _), pow_two_mul, pow_two_mul,
    Real.rpow_le_rpow_left_iff one_lt_two] at h
  linarith

/-- The subgroup of multiples of `p^i`. -/
def multiples (G : Type) [AddCommGroup G] (p i : ℕ) : AddSubgroup G :=
  (nsmulAddMonoidHom (p^i) : G →+ G).range

/-- The reduction modulo `p G` is `K`-spread, with the whole quotient as affine span. The
subgroup `H` has index `p^c`, where `c` is the codimension. -/
def SpreadMod (p : ℕ) (K : ℝ) (μ : G → ℝ) : Prop :=
  ∀ (H : AddSubgroup G), (∀ x, p • x ∈ H) → ∀ x : G,
    ∑ y ∈ univ.filter (fun y => y - x ∈ H), μ y ≤ (2:ℝ)^(-(Real.logb p H.index) / K)

theorem multiples_succ_le (p i : ℕ) : multiples G p (i+1) ≤ multiples G p i := by
  rintro _ ⟨x, rfl⟩
  exact ⟨p • x, by simp [pow_succ, mul_smul]⟩

/-- The order of a layer. -/
theorem layer_card (p i : ℕ) :
    Nat.card (((QuotientAddGroup.mk' (multiples G p (i+1))).comp
      (nsmulAddMonoidHom (p^i) : G →+ G)).range) * Nat.card (multiples G p (i+1)) =
      Nat.card (multiples G p i) := by
  let φ : multiples G p i →+ G ⧸ multiples G p (i+1) :=
    (QuotientAddGroup.mk' (multiples G p (i+1))).comp (multiples G p i).subtype
  have h1 : φ.range = ((QuotientAddGroup.mk' (multiples G p (i+1))).comp
      (nsmulAddMonoidHom (p^i) : G →+ G)).range := by
    ext z
    constructor
    · rintro ⟨⟨_, x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨⟨_, x, rfl⟩, rfl⟩
  have h2 : Nat.card φ.ker = Nat.card (multiples G p (i+1)) := by
    refine Nat.card_congr ⟨fun x => ⟨x.1.1, (QuotientAddGroup.eq_zero_iff _).1 x.2⟩,
      fun x => ⟨⟨x.1, multiples_succ_le p i x.2⟩, (QuotientAddGroup.eq_zero_iff _).2 x.2⟩,
      fun x => rfl, fun x => rfl⟩
  rw [← h1, ← h2, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv]

/-- The collision probability of an image depends only on the fibres. -/
theorem collide_image' {H : Type} [AddCommGroup H] [Fintype H] (f : G →+ H) (μ : G → ℝ) :
    collide (image' f μ) = ∑ x, μ x * ∑ y ∈ univ.filter (fun y => f y = f x), μ y := by
  rw [← sum_image' f μ (fun z => ∑ y ∈ univ.filter (fun y => f y = z), μ y)]
  exact sum_congr rfl fun z _ => sq _

variable {p : ℕ} [Fact p.Prime]

section generic
variable {W V : Type} [AddCommGroup W] [Module (ZMod p) W] [Fintype W] [AddCommGroup V] [Fintype V]

theorem index_eq (H : Submodule (ZMod p) W) :
    H.toAddSubgroup.index = p ^ finrank (ZMod p) (W ⧸ H) := by
  have : H.toAddSubgroup.index = Nat.card (W ⧸ H) := rfl
  rw [this, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

/-- The kernel of a homomorphism as a subspace. -/
def kerSpace (p : ℕ) [Module (ZMod p) W] (g : W →+ V) : Submodule (ZMod p) W :=
  AddSubgroup.toZModSubmodule p g.ker

theorem mem_kerSpace (g : W →+ V) (x : W) : x ∈ kerSpace p g ↔ g x = 0 := Iff.rfl

theorem bits_ker (g : W →+ V) : bits (kerSpace p g) = Real.logb 2 (Nat.card g.range) := by
  have e1 : Nat.card (W ⧸ kerSpace p g) = Nat.card g.range := by
    have a : (kerSpace p g).toAddSubgroup.index = Nat.card (W ⧸ kerSpace p g) := rfl
    have b : (kerSpace p g).toAddSubgroup = g.ker := by ext x; rfl
    rw [← a, b, AddSubgroup.index_ker]
  rw [← e1, card_eq_bits (p := p), Real.logb_rpow two_pos (by norm_num)]
  rfl

theorem collide_ker (g : W →+ V) (κ : W → ℝ) :
    collide (image' g κ) = collide (push (kerSpace p g) κ) := by
  have a2 : push (kerSpace p g) κ = image' (kerSpace p g).mkQ.toAddMonoidHom κ := rfl
  rw [a2, collide_image', collide_image']
  refine sum_congr rfl fun x _ => ?_
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext y
  simp only [mem_filter, mem_univ, true_and]
  change g y = g x ↔ (kerSpace p g).mkQ y = (kerSpace p g).mkQ x
  rw [← sub_eq_zero, ← map_sub, ← sub_eq_zero (a := (kerSpace p g).mkQ y), ← map_sub,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_kerSpace]

theorem push_mono (H : Submodule (ZMod p) W) {ν : W → ℝ} (hν : IsLaw ν) (r m : ℕ) :
    collide (push H (sumLaw ν (r+m))) ≤ collide (push H (sumLaw ν m)) := by
  rw [sumLaw_add, push_conv]; exact collide_conv_law ((hν.sumLaw r).push H)

end generic

theorem image'_apply {V : Type} [AddCommGroup V] [Fintype V] (f : G →+ V) (μ : G → ℝ) (z : V) :
    image' f μ z = ∑ x, μ x * (if f x = z then 1 else 0) := by
  simp [image', sum_filter]

theorem image'_comp {V X : Type} [AddCommGroup V] [Fintype V] [AddCommGroup X] [Fintype X]
    (f : G →+ V) (g : V →+ X) (μ : G → ℝ) : image' g (image' f μ) = image' (g.comp f) μ := by
  funext z
  rw [image'_apply, sum_image' f μ fun y => if g y = z then 1 else 0, image'_apply]
  rfl

/-- Spreadness passes to the quotient modulo `p`, in the language of vector spaces. -/
theorem spread_quotient {W : Type} [AddCommGroup W] [Module (ZMod p) W] [Fintype W]
    (q : G →+ W) (hq : Function.Surjective q) (K : ℝ) (μ : G → ℝ) (hsp : SpreadMod p K μ) :
    Spread p K (image' q μ) := by
  intro H z
  obtain ⟨x, rfl⟩ := hq z
  have h := hsp (H.toAddSubgroup.comap q) (fun y => by
    change q (p • y) ∈ H
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
    exact H.zero_mem) x
  have hp1 : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [AddSubgroup.index_comap_of_surjective _ hq, index_eq] at h
  push_cast at h
  rw [Real.logb_pow, Real.logb_self_eq_one hp1, mul_one] at h
  refine le_trans (le_of_eq ?_) h
  have e := sum_image' q μ fun z => if z - q x ∈ H then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter] at e
  refine e.trans (sum_congr ?_ fun _ _ => rfl)
  ext y
  simp only [mem_filter, mem_univ, true_and]
  rw [← map_sub]; rfl

/-- One layer, seen through any realisation `W` of the quotient modulo `p`. -/
theorem layer_of_slope {W : Type} [AddCommGroup W] [Module (ZMod p) W] [Fintype W]
    (q : G →+ W) (hq : Function.Surjective q) (μ : G → ℝ) (hμ : IsLaw μ) (j : ℕ) (β : ℝ)
    (sl : Slope p (image' q μ) j β) (i m : ℕ) (hm : 2^j ≤ m)
    (g : W →+ G ⧸ multiples G p (i+1))
    (hg : g.comp q = (QuotientAddGroup.mk' (multiples G p (i+1))).comp (nsmulAddMonoidHom (p^i))) :
    β * (Real.logb 2 (Nat.card (multiples G p i)) -
        Real.logb 2 (Nat.card (multiples G p (i+1)))) - 8 * (2:ℝ)^j ≤
      entropy (image' (QuotientAddGroup.mk' (multiples G p (i+1)))
        (image' (nsmulAddMonoidHom (p^i)) (sumLaw μ m))) := by
  have hν := hμ.image' q
  have gr : g.range = ((QuotientAddGroup.mk' (multiples G p (i+1))).comp
      (nsmulAddMonoidHom (p^i) : G →+ G)).range := by
    rw [← hg]
    ext z; constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := hq y
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨q x, rfl⟩
  have hU : bits (kerSpace p g) = Real.logb 2 (Nat.card (multiples G p i)) -
      Real.logb 2 (Nat.card (multiples G p (i+1))) := by
    have e2 := layer_card (G := G) p i
    rw [← gr] at e2
    have p1 : (0:ℝ) < Nat.card g.range := by exact_mod_cast Nat.card_pos
    have p2 : (0:ℝ) < Nat.card (multiples G p (i+1)) := by exact_mod_cast Nat.card_pos
    rw [bits_ker, ← e2]; push_cast
    rw [Real.logb_mul p1.ne' p2.ne', add_sub_cancel_right]
  have hlaw := (hμ.sumLaw m).image' (nsmulAddMonoidHom (p^i))
  rw [le_entropy (hlaw.image' _), ← hU]
  have key : collide (image' (QuotientAddGroup.mk' (multiples G p (i+1)))
      (image' (nsmulAddMonoidHom (p^i)) (sumLaw μ m))) =
      collide (push (kerSpace p g) (sumLaw (image' q μ) m)) := by
    rw [← collide_ker, image'_comp, ← image'_sumLaw, image'_comp, hg]
  rw [key]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact (push_mono _ hν r (2^j)).trans ((sl _).trans (pow_two_le (by linarith)))

/-- Growth in every layer at once. -/
theorem layers (C : ℕ) (hFR : FreimanRuzsa p C) (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ c : ℕ, ∀ K : ℝ, 1 ≤ K → ∃ j : ℕ, (2:ℝ)^j ≤ (2*K/θ)^c ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G] (μ : G → ℝ), IsLaw μ → SpreadMod p K μ →
        ∀ i m, 2^j ≤ m →
        (1-θ) * (Real.logb 2 (Nat.card (multiples G p i)) -
          Real.logb 2 (Nat.card (multiples G p (i+1)))) - 8 * (2:ℝ)^j ≤
        entropy (image' (QuotientAddGroup.mk' (multiples G p (i+1)))
          (image' (nsmulAddMonoidHom (p^i)) (sumLaw μ m))) := by
  obtain ⟨c, hc⟩ := collision_slope p C hFR
  refine ⟨c, fun K hK => ?_⟩
  obtain ⟨j, hj, hs⟩ := hc K θ hK h0 h1
  refine ⟨j, hj, fun G _ _ μ hμ hsp i m hm => ?_⟩
  have hpN : ∀ x : G, p • x ∈ multiples G p 1 := fun x => ⟨x, by simp⟩
  have hQ : ∀ x : G ⧸ multiples G p 1, p • x = 0 := by
    intro x
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    rw [← map_nsmul]; exact (QuotientAddGroup.eq_zero_iff _).2 (hpN x)
  letI : Module (ZMod p) (G ⧸ multiples G p 1) := AddCommGroup.zmodModule hQ
  have hs' := QuotientAddGroup.mk'_surjective (multiples G p 1)
  have sl := hs _ _ (hμ.image' (QuotientAddGroup.mk' (multiples G p 1)))
    (spread_quotient _ hs' K μ hsp)
  refine layer_of_slope _ hs' μ hμ j (1-θ) sl i m hm (QuotientAddGroup.lift (multiples G p 1)
    ((QuotientAddGroup.mk' (multiples G p (i+1))).comp (nsmulAddMonoidHom (p^i))) ?_) ?_
  · rintro _ ⟨x, rfl⟩
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨x, ?_⟩
    simp [pow_succ, mul_smul]
  · ext x; rfl

end FiniteMath.SymmCount
