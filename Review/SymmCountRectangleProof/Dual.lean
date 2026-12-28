module

public import Review.SymmCountRectangleProof.Pieces

@[expose] public section

/-! # Biased pairings of two label groups

Passing to the quotients by the radicals makes the pairing perfect; Corollary 6.2
then bounds the quotient, and hence the rank of the pairing modulo `p`. -/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical

/-- The conclusion of the corollary "character bias" for one constant `c`. -/
def CharBound (p c : ℕ) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ (k : ℕ) (G : Type) [AddCommGroup G] [Fintype G],
      (∀ x : G, p^k • x = 0) →
      ∀ (I J : Type) [Fintype I] [Fintype J] (P : I → ℝ) (Q : J → ℝ),
      (∀ i, 0 ≤ P i) → ∑ i, P i = 1 → (∀ j, 0 ≤ Q j) → ∑ j, Q j = 1 →
      ∀ (a : I → G) (b : J → AddChar G ℂ),
      SpreadMod p K (labelLaw a P) → SpreadMod p K (labelLaw b Q) →
      ∀ (f : I → ℂ) (g : J → ℂ), (∀ i, ‖f i‖ ≤ 1) → (∀ j, ‖g j‖ ≤ 1) →
      ∀ γ : ℝ, 0 < γ → γ ≤ ‖∑ i, ∑ j, (P i : ℂ) * Q j * (f i * g j * b j (a i))‖ →
      Real.logb 2 (Fintype.card G) ≤
        4 * ((2*K)^(2*c) * ((p:ℝ)^k)^(2*c) * Real.logb 2 (1/γ) + k * (2*K)^c)

theorem SpreadMod.push {A B I : Type} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B]
    [Fintype I] {p : ℕ} {K : ℝ} (σ : A →+ B) (hσ : Function.Surjective σ) (a : I → A) (P : I → ℝ)
    (h : SpreadMod p K (labelLaw a P)) : SpreadMod p K (labelLaw (fun i => σ (a i)) P) := by
  intro H hH z
  obtain ⟨x, rfl⟩ := hσ z
  have := h (H.comap σ) (fun y => by
    rw [AddSubgroup.mem_comap, map_nsmul]; exact hH _) x
  rw [H.index_comap_of_surjective hσ, labelLaw_sum] at this
  rw [labelLaw_sum]
  refine le_trans (le_of_eq (sum_congr ?_ fun _ _ => rfl)) this
  ext i
  simp only [mem_filter, mem_univ, true_and, AddSubgroup.mem_comap, map_sub]

variable {H J : Type} [AddCommGroup H] [Fintype H] [AddCommGroup J] [Fintype J] {q : ℕ}

/-- The character of `J` given by an element of `H`. -/
def rowChar (T : H →+ J →+ ZMod q) (ψ : AddChar (ZMod q) ℂ) : H →+ AddChar J ℂ where
  toFun h := ψ.compAddMonoidHom (T h)
  map_zero' := by ext l; simp
  map_add' a b := by ext l; simp [AddChar.map_add_eq_mul]

theorem rowChar_apply (T : H →+ J →+ ZMod q) (ψ : AddChar (ZMod q) ℂ) (h : H) (l : J) :
    rowChar T ψ h l = ψ (T h l) := rfl

/-- Evaluation at an element of `J`. -/
def evalChar (G : AddSubgroup (AddChar J ℂ)) : J →+ AddChar G ℂ where
  toFun l := { toFun := fun χ => χ.1 l, map_zero_eq_one' := rfl, map_add_eq_mul' := fun _ _ => rfl }
  map_zero' := by ext χ; exact χ.1.map_zero_eq_one
  map_add' a b := by ext χ; exact χ.1.map_add_eq_mul a b

theorem evalChar_apply (G : AddSubgroup (AddChar J ℂ)) (l : J) (χ : G) : evalChar G l χ = χ.1 l := rfl

theorem evalChar_surjective (G : AddSubgroup (AddChar J ℂ)) : Function.Surjective (evalChar G) := by
  rw [← AddMonoidHom.range_eq_top]
  have h1 : Nat.card G ≤ Nat.card (evalChar G).range := by
    have : Nat.card (AddChar (evalChar G).range ℂ) = Nat.card (evalChar G).range := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq]
    rw [← this]
    refine Nat.card_le_card_of_injective (fun χ : G => ({
      toFun := fun r => r.1 χ, map_zero_eq_one' := rfl, map_add_eq_mul' := fun _ _ => rfl } :
        AddChar (evalChar G).range ℂ)) fun χ χ' h => ?_
    refine Subtype.ext (DFunLike.ext _ _ fun l => ?_)
    exact DFunLike.congr_fun h ⟨evalChar G l, l, rfl⟩
  have h2 : Nat.card (AddChar G ℂ) = Nat.card G := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq]
  exact AddSubgroup.eq_top_of_le_card _ (h2.trans_le h1)

/-- The image of `H` in the characters of `J` is small when the pairing is biased. -/
theorem image_bound {p c k : ℕ} (hc : CharBound p c) (T : H →+ J →+ ZMod (p^k))
    (ψ : AddChar (ZMod (p^k)) ℂ) (K : ℝ) (hK : 1 ≤ K) (I₁ I₂ : Type) [Fintype I₁] [Fintype I₂]
    (P : I₁ → ℝ) (Q : I₂ → ℝ) (p0 : ∀ i, 0 ≤ P i) (p1 : ∑ i, P i = 1) (q0 : ∀ j, 0 ≤ Q j)
    (q1 : ∑ j, Q j = 1) (a : I₁ → H) (b : I₂ → J) (sa : SpreadMod p K (labelLaw a P))
    (sb : SpreadMod p K (labelLaw b Q)) (f : I₁ → ℂ) (g : I₂ → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1)
    (hg : ∀ j, ‖g j‖ ≤ 1) (γ : ℝ) (h0 : 0 < γ)
    (hγ : γ ≤ ‖∑ i, ∑ j, (P i : ℂ) * Q j * (f i * g j * ψ (T (a i) (b j)))‖) :
    Real.logb 2 (Nat.card (rowChar T ψ).range) ≤
      4 * ((2*K)^(2*c) * ((p:ℝ)^k)^(2*c) * Real.logb 2 (1/γ) + k * (2*K)^c) := by
  have hk : ∀ x : (rowChar T ψ).range, p^k • x = 0 := by
    rintro ⟨_, h, rfl⟩
    refine Subtype.ext (DFunLike.ext _ _ fun l => ?_)
    change (p^k • rowChar T ψ h) l = 1
    rw [← map_nsmul, rowChar_apply, map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]
  rw [Nat.card_eq_fintype_card]
  exact hc K hK k (rowChar T ψ).range hk I₁ I₂ P Q p0 p1 q0 q1
    (fun i => (rowChar T ψ).rangeRestrict (a i)) (fun j => evalChar _ (b j))
    (sa.push _ (rowChar T ψ).rangeRestrict_surjective)
    (sb.push _ (evalChar_surjective _)) f g hf hg γ h0 hγ

/-- The reduction modulo `p` of the pairing. -/
def digits (p k : ℕ) (hk : k ≠ 0) (T : H →+ J →+ ZMod (p^k)) : H →+ (J → ZMod p) where
  toFun h l := ZMod.castHom (dvd_pow_self p hk) (ZMod p) (T h l)
  map_zero' := by ext l; simp
  map_add' a b := by
    ext l
    change ZMod.castHom (dvd_pow_self p hk) (ZMod p) (T (a+b) l) = _
    rw [map_add, AddMonoidHom.add_apply, map_add]; rfl

theorem digits_card {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : k ≠ 0) (T : H →+ J →+ ZMod (p^k))
    (ψ : AddChar (ZMod (p^k)) ℂ) (hψ : ψ ≠ 1) :
    Nat.card (digits p k hk T).range ≤ Nat.card (rowChar T ψ).range := by
  haveI : NeZero (p^k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [← AddSubgroup.index_ker, ← AddSubgroup.index_ker]
  refine Nat.le_of_dvd (Nat.pos_of_ne_zero (AddSubgroup.index_ne_zero_of_finite))
    (AddSubgroup.index_dvd_of_le fun h hh => ?_)
  have hh' : ∀ l, ψ (T h l) = 1 := fun l => by
    rw [← rowChar_apply, (AddMonoidHom.mem_ker).1 hh]; rfl
  refine (AddMonoidHom.mem_ker).2 (funext fun l => ?_)
  by_contra hne
  apply hψ
  have hu : IsUnit (T h l) := by
    rw [← ZMod.natCast_zmod_val (T h l), ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.pow_right k ((Fact.out : p.Prime).coprime_iff_not_dvd.2 fun hd => hne ?_).symm
    change ZMod.castHom (dvd_pow_self p hk) (ZMod p) (T h l) = 0
    rw [← ZMod.natCast_zmod_val (T h l), map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).2 hd
  ext z
  obtain ⟨y, hy⟩ := hu.exists_left_inv
  have e : z = T h ((z*y).val • l) := by
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, hy, mul_one]
  rw [e, hh']; rfl

/-- The rows modulo `p` span a space of dimension at most the logarithm of the image. -/
theorem digits_span {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : k ≠ 0) (T : H →+ J →+ ZMod (p^k))
    (ψ : AddChar (ZMod (p^k)) ℂ) (hψ : ψ ≠ 1) :
    ∃ W : Submodule (ZMod p) (J → ZMod p), (∀ h, digits p k hk T h ∈ W) ∧
      (Module.finrank (ZMod p) W : ℝ) ≤ Real.logb 2 (Nat.card (rowChar T ψ).range) := by
  let W : Submodule (ZMod p) (J → ZMod p) := AddSubgroup.toZModSubmodule p (digits p k hk T).range
  refine ⟨W, fun h => ⟨h, rfl⟩, ?_⟩
  have e : Nat.card W = p ^ Module.finrank (ZMod p) W := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have h1 : Nat.card W ≤ Nat.card (rowChar T ψ).range := digits_card k hk T ψ hψ
  rw [e] at h1
  have h2 : 2 ^ Module.finrank (ZMod p) W ≤ Nat.card (rowChar T ψ).range :=
    (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _).trans h1
  rw [Real.le_logb_iff_rpow_le one_lt_two (by exact_mod_cast Nat.card_pos), Real.rpow_natCast]
  exact_mod_cast h2

/-- Many zeros modulo `q` force one biased character. -/
theorem fourier_bias {X Y : Type} [NeZero q] (P : Finset X) (Q : Finset Y) (hP : P.Nonempty)
    (hQ : Q.Nonempty) (z : X → Y → ZMod q) (ρ : ℝ) (hρ : 2 ≤ q * ρ) (N : ℕ)
    (hN : ρ * (P.card * Q.card) ≤ N) (hz : N ≤ ((P ×ˢ Q).filter fun t => z t.1 t.2 = 0).card) :
    ∃ ψ : AddChar (ZMod q) ℂ, ψ ≠ 1 ∧
      ρ/2 * (P.card * Q.card) ≤ ‖∑ x ∈ P, ∑ y ∈ Q, ψ (z x y)‖ := by
  by_contra hcon
  push Not at hcon
  have q0 : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have m0 : (0:ℝ) < P.card * Q.card := by
    have := hP.card_pos; have := hQ.card_pos; positivity
  have e : ∑ ψ : AddChar (ZMod q) ℂ, ∑ x ∈ P, ∑ y ∈ Q, ψ (z x y) =
      q * ((P ×ˢ Q).filter fun t => z t.1 t.2 = 0).card := by
    have e0 : ∀ ψ : AddChar (ZMod q) ℂ, ∑ x ∈ P, ∑ y ∈ Q, ψ (z x y) =
        ∑ t ∈ P ×ˢ Q, ψ (z t.1 t.2) := fun ψ =>
        (sum_product P Q (fun t => ψ (z t.1 t.2))).symm
    simp only [e0]
    rw [sum_comm]
    simp only [AddChar.sum_apply_eq_ite, ZMod.card]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have h1 : (q:ℝ) * ((P ×ˢ Q).filter fun t => z t.1 t.2 = 0).card ≤
      ∑ ψ : AddChar (ZMod q) ℂ, ‖∑ x ∈ P, ∑ y ∈ Q, ψ (z x y)‖ := by
    refine le_trans (le_of_eq ?_) (norm_sum_le _ _)
    rw [e, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  rw [← add_sum_erase _ _ (mem_univ (1 : AddChar (ZMod q) ℂ))] at h1
  have h2 : ‖∑ x ∈ P, ∑ y ∈ Q, (1 : AddChar (ZMod q) ℂ) (z x y)‖ = P.card * Q.card := by
    simp only [one_apply, sum_const, nsmul_eq_mul, mul_one, norm_mul, Complex.norm_natCast]
  have h3 : ∑ ψ ∈ univ.erase (1 : AddChar (ZMod q) ℂ), ‖∑ x ∈ P, ∑ y ∈ Q, ψ (z x y)‖ ≤
      ((q:ℝ) - 1) * (ρ/2 * (P.card * Q.card)) := by
    calc _ ≤ ∑ _ψ ∈ univ.erase (1 : AddChar (ZMod q) ℂ), ρ/2 * (P.card * Q.card : ℝ) :=
          sum_le_sum fun ψ hψ => (hcon ψ (ne_of_mem_erase hψ)).le
      _ = _ := by
          rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, AddChar.card_eq,
            ZMod.card, Nat.cast_sub (NeZero.one_le), Nat.cast_one]
  rw [h2] at h1
  have h4 : ρ * (P.card * Q.card) ≤ ((P ×ˢ Q).filter fun t => z t.1 t.2 = 0).card :=
    hN.trans (by exact_mod_cast hz)
  have ρ0 : 0 < ρ := by
    by_contra h; push Not at h; nlinarith [mul_nonneg q0.le (neg_nonneg.2 h)]
  have h5 := mul_le_mul_of_nonneg_left h4 q0.le
  have h6 : (q:ℝ)*ρ*(P.card * Q.card) ≤ (P.card * Q.card) + (q-1)*(ρ/2*(P.card*Q.card)) := by
    linarith
  have h7 : 0 < ρ * (P.card*Q.card) := mul_pos ρ0 m0
  nlinarith [mul_le_mul_of_nonneg_right hρ m0.le]

end FiniteMath.SymmCount
