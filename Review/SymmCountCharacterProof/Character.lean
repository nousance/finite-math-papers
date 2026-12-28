module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.MeanInequalitiesPow
public import Review.SymmCountMixingProof.PrimePower

@[expose] public section

/-! # A biased character pairing forces a small group -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Convolution of complex functions. -/
def cconv (f g : G → ℂ) (z : G) : ℂ := ∑ x, f x * g (z - x)

def cpow (α : G → ℂ) : ℕ → G → ℂ
  | 0 => fun x => if x = 0 then 1 else 0
  | m+1 => cconv α (cpow α m)

theorem cpow_le {α : G → ℂ} {μ : G → ℝ} (h : ∀ x, ‖α x‖ ≤ μ x) (m : ℕ) (x : G) :
    ‖cpow α m x‖ ≤ sumLaw μ m x := by
  induction m generalizing x with
  | zero => simp only [cpow, sumLaw]; split_ifs <;> simp
  | succ m ih =>
    refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
    rw [norm_mul]
    exact mul_le_mul (h y) (ih _) (norm_nonneg _) ((norm_nonneg _).trans (h y))

/-- A multiplicative transform turns repeated convolution into powers. -/
theorem transform_pow (α : G → ℂ) (e : G → ℂ) (e0 : e 0 = 1) (he : ∀ x y, e (x+y) = e x * e y)
    (m : ℕ) : ∑ z, cpow α m z * e z = (∑ x, α x * e x)^m := by
  induction m with
  | zero => simp [cpow, e0]
  | succ m ih =>
    rw [pow_succ', ← ih, sum_mul]
    simp only [cpow, cconv, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun z => ?_
    simp only [Equiv.subRight_apply]
    have : e z = e x * e (z - x) := by rw [← he]; congr 1; abel
    rw [this]; ring

/-- One Jensen step: raise to a power on one side and absorb the phases on the other. -/
theorem jensen_step {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y] (β : X → ℂ) (ν : X → ℝ)
    (hν : ∀ x, 0 ≤ ν x) (h1 : ∑ x, ν x = 1) (hβ : ∀ x, ‖β x‖ ≤ ν x) (α : Y → ℂ) (e : X → Y → ℂ)
    (e0 : ∀ x, e x 0 = 1) (he : ∀ x y z, e x (y+z) = e x y * e x z) (m : ℕ) :
    ∃ β' : X → ℂ, (∀ x, ‖β' x‖ ≤ ν x) ∧
      ‖∑ x, β x * ∑ y, α y * e x y‖^m ≤ ‖∑ x, β' x * ∑ y, cpow α m y * e x y‖ := by
  let A : X → ℂ := fun x => ∑ y, α y * e x y
  have t : ∀ x, ∑ y, cpow α m y * e x y = A x ^ m := fun x =>
    transform_pow α (e x) (e0 x) (he x) m
  let u : ℂ → ℂ := fun z => if z = 0 then 1 else conj z / (‖z‖ : ℂ)
  have u1 : ∀ z, ‖u z‖ ≤ 1 := by
    intro z; simp only [u]; split_ifs with h
    · simp
    · rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]
  have u2 : ∀ z, u z * z = (‖z‖ : ℂ) := by
    intro z; simp only [u]; split_ifs with h
    · simp [h]
    · have hz : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
      rw [div_mul_eq_mul_div, div_eq_iff hz, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
  refine ⟨fun x => (ν x : ℂ) * u (A x ^ m), fun x => ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hν x)]
    exact mul_le_of_le_one_right (hν x) (u1 _)
  · have e1 : ∑ x, (ν x : ℂ) * u (A x ^ m) * ∑ y, cpow α m y * e x y =
        ((∑ x, ν x * ‖A x‖^m : ℝ) : ℂ) := by
      push_cast
      refine sum_congr rfl fun x _ => ?_
      rw [t, mul_assoc, u2, norm_pow]; push_cast; rfl
    rw [e1, Complex.norm_real, Real.norm_of_nonneg
      (sum_nonneg fun x _ => mul_nonneg (hν x) (by positivity))]
    calc ‖∑ x, β x * ∑ y, α y * e x y‖^m ≤ (∑ x, ν x * ‖A x‖)^m := by
          gcongr
          refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hβ x) (norm_nonneg _)
      _ ≤ ∑ x, ν x * ‖A x‖^m :=
          Real.pow_arith_mean_le_arith_mean_pow univ ν _ (fun x _ => hν x) h1
            (fun x _ => norm_nonneg _) m

/-- Parseval's identity for the characters. -/
theorem parseval (b : AddChar G ℂ → ℂ) :
    ∑ x, ‖∑ χ, b χ * χ x‖^2 = Fintype.card G * ∑ χ, ‖b χ‖^2 := by
  have h : ((∑ x, ‖∑ χ, b χ * χ x‖^2 : ℝ) : ℂ) = ((Fintype.card G * ∑ χ, ‖b χ‖^2 : ℝ) : ℂ) := by
    push_cast
    have e : ∀ z : ℂ, (‖z‖:ℂ)^2 = z * conj z := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    simp only [e, map_sum, map_mul]
    calc ∑ x, (∑ χ, b χ * χ x) * ∑ ψ, conj (b ψ) * conj (ψ x)
        = ∑ χ, ∑ ψ, b χ * conj (b ψ) * ∑ x, (χ - ψ) x := by
          simp only [sum_mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun χ _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun ψ _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun x _ => ?_
          rw [AddChar.sub_apply, AddChar.map_neg_eq_conj]; ring
      _ = ∑ χ, b χ * conj (b χ) * Fintype.card G := by
          refine sum_congr rfl fun χ _ => ?_
          rw [sum_eq_single χ]
          · rw [AddChar.sum_eq_ite, sub_self]; simp
          · intro ψ _ hne
            rw [AddChar.sum_eq_ite, ite_eq_right (sub_ne_zero.2 hne.symm), mul_zero]
          · intro h; exact absurd (mem_univ χ) h
      _ = _ := by rw [mul_sum]; exact sum_congr rfl fun χ _ => by ring
  exact_mod_cast h

/-- Two Jensen steps and Parseval's identity. -/
theorem pairing_bound (μ : G → ℝ) (ν : AddChar G ℂ → ℝ) (hμ : IsLaw μ) (hν : IsLaw ν)
    (α : G → ℂ) (β : AddChar G ℂ → ℂ) (hα : ∀ x, ‖α x‖ ≤ μ x) (hβ : ∀ χ, ‖β χ‖ ≤ ν χ) (m : ℕ) :
    ((‖∑ χ, β χ * ∑ x, α x * χ x‖^m)^m)^2 ≤
      Fintype.card G * (collide (sumLaw μ m) * collide (sumLaw ν m)) := by
  obtain ⟨β', hβ', h1⟩ := jensen_step β ν hν.nonneg hν.total hβ α (fun χ x => χ x)
    (fun χ => χ.map_zero_eq_one) (fun χ x y => χ.map_add_eq_mul x y) m
  have hs : ∑ χ, β' χ * ∑ x, cpow α m x * χ x = ∑ x, cpow α m x * ∑ χ, β' χ * χ x := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun χ _ => by ring
  rw [hs] at h1
  obtain ⟨α', hα', h2⟩ := jensen_step (cpow α m) (sumLaw μ m) (hμ.sumLaw m).nonneg
    (hμ.sumLaw m).total (cpow_le hα m) β' (fun x χ => χ x) (fun x => rfl)
    (fun x χ ψ => rfl) m
  have h3 : (‖∑ χ, β χ * ∑ x, α x * χ x‖^m)^m ≤ ‖∑ x, α' x * ∑ χ, cpow β' m χ * χ x‖ :=
    le_trans (by gcongr) h2
  have h4 : ‖∑ x, α' x * ∑ χ, cpow β' m χ * χ x‖ ≤
      ∑ x, sumLaw μ m x * ‖∑ χ, cpow β' m χ * χ x‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hα' x) (norm_nonneg _)
  calc _ ≤ (∑ x, sumLaw μ m x * ‖∑ χ, cpow β' m χ * χ x‖)^2 := by
        have := h3.trans h4; gcongr
    _ ≤ (∑ x, sumLaw μ m x ^2) * ∑ x, ‖∑ χ, cpow β' m χ * χ x‖^2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ = collide (sumLaw μ m) * (Fintype.card G * ∑ χ, ‖cpow β' m χ‖^2) := by rw [parseval]; rfl
    _ ≤ collide (sumLaw μ m) * (Fintype.card G * collide (sumLaw ν m)) := by
        have := collide_nonneg (sumLaw μ m)
        gcongr
        exact sum_le_sum fun χ _ => by
          have := cpow_le hβ' m χ; gcongr
    _ = _ := by ring

/-- The corollary "character bias". -/
theorem character_bias (p : ℕ) [Fact p.Prime] (C : ℕ) (hFR : FreimanRuzsa p C) :
    ∃ c : ℕ, ∀ K : ℝ, 1 ≤ K → ∀ (k : ℕ) (G : Type) [AddCommGroup G] [Fintype G]
      (μ : G → ℝ) (ν : AddChar G ℂ → ℝ), (∀ x : G, p^k • x = 0) →
      IsLaw μ → IsLaw ν → SpreadMod p K μ → SpreadMod p K ν →
      ∀ (α : G → ℂ) (β : AddChar G ℂ → ℂ), (∀ x, ‖α x‖ ≤ μ x) → (∀ χ, ‖β χ‖ ≤ ν χ) →
      ∀ γ : ℝ, 0 < γ → γ ≤ ‖∑ χ, β χ * ∑ x, α x * χ x‖ →
      Real.logb 2 (Fintype.card G) ≤
        4 * ((2*K)^(2*c) * ((p:ℝ)^k)^(2*c) * Real.logb 2 (1/γ) + k * (2*K)^c) := by
  obtain ⟨c, hc⟩ := mixing p C hFR (1/4) (by norm_num) (by norm_num)
  refine ⟨c, fun K hK k G _ _ μ ν hk hμ hν sμ sν α β hα hβ γ h0 hγ => ?_⟩
  obtain ⟨n, hn, h⟩ := hc K hK k
  have e1 := h G μ hk hμ sμ
  have e2 := h (AddChar G ℂ) ν (fun χ => by
    ext x
    rw [AddChar.nsmul_apply, ← AddChar.map_nsmul_eq_pow, hk, AddChar.map_zero_eq_one]; rfl) hν sν
  rw [AddChar.card_eq] at e2
  set V := Real.logb 2 (Fintype.card G) with hV
  have cG : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card G : ℝ) = (2:ℝ)^V := by
    rw [hV, Real.rpow_logb two_pos (by norm_num) cG]
  have key := pairing_bound μ ν hμ hν α β hα hβ (2^n)
  have γ1 : γ ≤ 1 := by
    refine hγ.trans ((norm_sum_le _ _).trans ?_)
    rw [← hν.total]
    refine sum_le_sum fun χ _ => ?_
    rw [norm_mul]
    have : ‖∑ x, α x * χ x‖ ≤ 1 := by
      rw [← hμ.total]
      refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
      rw [norm_mul, AddChar.norm_apply, mul_one]; exact hα x
    calc ‖β χ‖ * ‖∑ x, α x * χ x‖ ≤ ν χ * 1 :=
          mul_le_mul (hβ χ) this (norm_nonneg _) (hν.nonneg χ)
      _ = _ := mul_one _
  have l0 : 0 ≤ Real.logb 2 (1/γ) := Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ h0]; linarith)
  have hγ2 : γ = (2:ℝ)^(-Real.logb 2 (1/γ)) := by
    rw [one_div, Real.logb_inv, neg_neg, Real.rpow_logb two_pos (by norm_num) h0]
  have low : ((γ^(2^n))^(2^n))^2 ≤ (2:ℝ)^(V + (-entropy (sumLaw μ (2^n)) + -entropy (sumLaw ν (2^n)))) := by
    rw [← pow_two_mul, ← pow_two_mul, ← collide_eq (hμ.sumLaw _), ← collide_eq (hν.sumLaw _), ← hcard]
    refine le_trans ?_ key
    gcongr
  rw [hγ2, pow_two_nat, pow_two_nat, pow_two_nat, Real.rpow_le_rpow_left_iff one_lt_two] at low
  have hsq : ((2:ℝ)^n)^2 ≤ (2*K)^(2*c) * ((p:ℝ)^k)^(2*c) := by
    calc ((2:ℝ)^n)^2 ≤ ((2*K)^c * (p:ℝ)^(c*k))^2 := by gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; congr 2 <;> ring
  have := mul_le_mul_of_nonneg_right hsq l0
  push_cast at low
  nlinarith

end FiniteMath.SymmCount
