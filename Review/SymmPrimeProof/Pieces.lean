module

public import Review.SymmPrimeProof.Pair

@[expose] public section

/-! # Two spread pieces on which a bilinear form takes one value too often -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmPrime
open FiniteMath.SymmCount Finset Module
open scoped Classical

variable {p : ℕ} [Fact p.Prime]
variable {V V' : Type} [AddCommGroup V] [Fintype V] [AddCommGroup V'] [Fintype V']

/-- The form on two subgroups. -/
def restrict (B : V →+ V' →+ ZMod p) (H : AddSubgroup V) (J : AddSubgroup V') : H →+ J →+ ZMod p :=
  AddMonoidHom.mk' (fun h => (B h.1).comp J.subtype) (fun x y => by ext l; simp [map_add])

theorem restrict_apply (B : V →+ V' →+ ZMod p) (H : AddSubgroup V) (J : AddSubgroup V') (h : H)
    (l : J) : restrict B H J h l = B h.1 l.1 := rfl

/-- Phases remove the affine part of a form on two cosets. -/
theorem affine_image {K : ℝ} {m : ℕ} (hm : GrowthAt p K m) (B : V →+ V' →+ ZMod p)
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ ≠ 1) {I J : Type} [Fintype I] [Fintype J]
    (P : I → ℝ) (Q : J → ℝ) (p0 : ∀ i, 0 ≤ P i) (p1 : ∑ i, P i = 1) (q0 : ∀ j, 0 ≤ Q j)
    (q1 : ∑ j, Q j = 1) (u : I → V) (w : J → V')
    (H : AddSubgroup V) (a : V) (ha : ∀ i, u i - a ∈ H)
    (sH : SpreadMod p K (labelLaw (fun i => (⟨u i - a, ha i⟩ : H)) P))
    (L : AddSubgroup V') (b : V') (hb : ∀ j, w j - b ∈ L)
    (sL : SpreadMod p K (labelLaw (fun j => (⟨w j - b, hb j⟩ : L)) Q))
    (γ : ℝ) (h0 : 0 < γ) (hγ : γ ≤ ‖∑ i, ∑ j, (P i : ℂ) * Q j * ψ (B (u i) (w j))‖) :
    Real.logb 2 (Nat.card (restrict B H L).range) ≤ cost m γ := by
  have ez : ∀ i j, B (u i) (w j) = B (u i) b + (B a (w j) + - B a b) +
      restrict B H L ⟨u i - a, ha i⟩ ⟨w j - b, hb j⟩ := by
    intro i j
    rw [restrict_apply, map_sub, map_sub, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply]; abel
  refine image_pair hm (restrict B H L) ψ hψ I J P Q p0 p1 q0 q1 _ _ sH sL
    (fun i => ψ (B (u i) b)) (fun j => ψ (B a (w j) + - B a b))
    (fun _ => (AddChar.norm_apply _ _).le) (fun _ => (AddChar.norm_apply _ _).le) γ h0
    (hγ.trans (le_of_eq ?_))
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [ez, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul (x := B (u i) b)]

theorem pieces_image {K : ℝ} {m : ℕ} (hm : GrowthAt p K m) (B : V →+ V' →+ ZMod p) {X Y : Type}
    (u : X → V) (w : Y → V') (P : Finset X) (Q : Finset Y) (hP : P.Nonempty) (hQ : Q.Nonempty)
    (H : AddSubgroup V) (a : V) (ha : ∀ x ∈ P, u x - a ∈ H)
    (sH : SpreadMod p K (labelLaw (fun x : P => (⟨u x.1 - a, ha x.1 x.2⟩ : H))
      (fun _ => (1:ℝ) / P.card)))
    (L : AddSubgroup V') (b : V') (hb : ∀ y ∈ Q, w y - b ∈ L)
    (sL : SpreadMod p K (labelLaw (fun y : Q => (⟨w y.1 - b, hb y.1 y.2⟩ : L))
      (fun _ => (1:ℝ) / Q.card)))
    (v : ZMod p) (ρ : ℝ) (hρ : 1 < p * ρ)
    (hd : ρ * (P.card * Q.card) ≤ ((P ×ˢ Q).filter fun t => B (u t.1) (w t.2) = v).card) :
    Real.logb 2 (Nat.card (restrict B H L).range) ≤ cost m ((p*ρ-1)/p) := by
  have p0 : (0:ℝ) < P.card := by exact_mod_cast hP.card_pos
  have q0 : (0:ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  have pp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨ψ, hψ, hb'⟩ := fourier_gap P Q hP hQ (fun x y => B (u x) (w y) - v) ρ hρ (by
    simpa only [sub_eq_zero] using hd)
  refine affine_image hm B ψ hψ (I := P) (J := Q) (fun _ => (1:ℝ)/P.card) (fun _ => (1:ℝ)/Q.card)
    (fun _ => by positivity) (by simp [p0.ne']) (fun _ => by positivity) (by simp [q0.ne'])
    (fun x => u x.1) (fun y => w y.1) H a (fun x => ha x.1 x.2) sH L b (fun y => hb y.1 y.2) sL _
    (div_pos (by linarith) pp) ?_
  have e : ∑ i : P, ∑ j : Q, (((1:ℝ)/P.card : ℝ) : ℂ) * (((1:ℝ)/Q.card : ℝ) : ℂ) *
      ψ (B (u i.1) (w j.1)) =
      (((1:ℝ)/P.card * ((1:ℝ)/Q.card) : ℝ) : ℂ) * (ψ v * ∑ x ∈ P, ∑ y ∈ Q, ψ (B (u x) (w y) - v)) := by
    rw [← sum_coe_sort P, mul_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_coe_sort Q, mul_sum, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← AddChar.map_add_eq_mul, add_sub_cancel]
    push_cast; rfl
  rw [e, norm_mul, norm_mul, AddChar.norm_apply, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  calc (p*ρ-1)/p = 1/P.card * (1/Q.card) * ((p*ρ-1)/p * (P.card * Q.card)) := by field_simp
    _ ≤ _ := by gcongr

end FiniteMath.SymmPrime
