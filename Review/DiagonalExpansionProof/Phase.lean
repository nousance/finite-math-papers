module

public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

/-! # A bound for permanents of Gram matrices

For real X with orthogonal columns of squared norms σ_l,
Σ_φ Σ_σ c(φ) c(φσ) ≤ (e η)^(-n) ∏ (1 - η σ_l)^(-1), where c(φ) = ∏ X_{i φ(i)}. The left side is per(X X^t). -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalExpansion
open Finset
open scoped Nat Classical ComplexConjugate

variable {n : ℕ} {Λ : Type} [Fintype Λ]

/-- The weight of a word. -/
def word (X : Fin n → Λ → ℝ) (f : Fin n → Λ) : ℝ := ∏ i, X i (f i)

/-- The number of times that a word takes a value. -/
def cnt (f : Fin n → Λ) (a : Λ) : ℕ := #{i | f i = a}

theorem cnt_le (f : Fin n → Λ) (a : Λ) : cnt f a ≤ n := by
  rw [cnt]; exact (card_filter_le _ _).trans (by simp)

theorem cnt_comp (f : Fin n → Λ) (s : Equiv.Perm (Fin n)) : cnt (f ∘ s) = cnt f := by
  ext a
  exact card_bij' (fun i _ => s i) (fun i _ => s.symm i) (by simp) (by simp) (by simp) (by simp)

theorem count (f g : Fin n → Λ) : #{s : Equiv.Perm (Fin n) | f ∘ s = g} = if cnt f = cnt g then ∏ a, (cnt f a)! else 0 := by
  split_ifs with h
  · obtain ⟨t, ht⟩ : ∃ t : Equiv.Perm (Fin n), f ∘ t = g := by
      have e' : ∀ a, Nonempty ({i // g i = a} ≃ {i // f i = a}) := fun a => by
        refine ⟨Fintype.equivOfCardEq ?_⟩
        rw [Fintype.card_subtype, Fintype.card_subtype]
        exact (congrFun h a).symm
      let e := fun a => Classical.choice (e' a)
      refine ⟨(Equiv.sigmaFiberEquiv g).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv f)), ?_⟩
      ext i
      exact ((e (g i)) ⟨i, rfl⟩).2
    have h1 := DomMulAct.stabilizer_card f
    rw [Fintype.card_subtype] at h1
    have h2 : #{s : Equiv.Perm (Fin n) | f ∘ s = g} = #{s : Equiv.Perm (Fin n) | f ∘ s = f} := by
      refine card_bij' (fun s _ => t.symm.trans s) (fun s _ => t.trans s) ?_ ?_ ?_ ?_
      · intro s hs
        simp only [mem_filter, mem_univ, true_and] at hs ⊢
        ext i
        have := congrFun hs (t.symm i)
        simp only [Function.comp_apply, Equiv.trans_apply] at this ⊢
        rw [this, ← ht]; simp
      · intro s hs
        simp only [mem_filter, mem_univ, true_and] at hs ⊢
        ext i
        have := congrFun hs (t i)
        simp only [Function.comp_apply, Equiv.trans_apply] at this ⊢
        rw [this, ← ht]; simp
      · intro s _; ext i; simp
      · intro s _; ext i; simp
    rw [h2]
    convert h1 using 2
    · rw [Fintype.card_subtype]; rfl
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro s _ hs
    exact h (by rw [← hs, cnt_comp])

theorem prod_cnt {M : Type*} [CommMonoid M] (f : Fin n → Λ) (u : Λ → M) : ∏ i, u (f i) = ∏ a, u a ^ cnt f a := by
  rw [← prod_fiberwise_of_maps_to (s := univ) (t := univ) (g := f) (fun _ _ => mem_univ _)]
  refine prod_congr rfl fun a _ => ?_
  rw [prod_congr rfl (g := fun _ => u a) (fun i hi => by rw [(mem_filter.mp hi).2]), prod_const, cnt]

/-- Orthogonality of the powers of a root of unity. -/
theorem root_sum {w : ℂ} (hw : IsPrimitiveRoot w (n + 1)) {c d : ℕ} (hc : c ≤ n) (hd : d ≤ n) :
    ∑ a : Fin (n + 1), (w ^ (a : ℕ)) ^ c * (conj (w ^ (a : ℕ))) ^ d = if c = d then ((n + 1 : ℕ) : ℂ) else 0 := by
  have hu : w * conj w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw.norm'_eq_one (by omega)]; simp
  have hw0 : w ≠ 0 := hw.ne_zero (by omega)
  have e : ∀ a : ℕ, (w ^ a) ^ c * (conj (w ^ a)) ^ d = (w ^ c * (conj w) ^ d) ^ a := by
    intro a; rw [map_pow]; ring
  have h1 : (∑ a : Fin (n + 1), (w ^ (a : ℕ)) ^ c * (conj (w ^ (a : ℕ))) ^ d) = ∑ a ∈ range (n + 1), (w ^ c * (conj w) ^ d) ^ a := by
    rw [← Fin.sum_univ_eq_sum_range (fun a => (w ^ c * (conj w) ^ d) ^ a)]
    exact sum_congr rfl fun a _ => e a
  rw [h1]
  have hc' : conj w = w⁻¹ := (inv_eq_of_mul_eq_one_right hu).symm
  split_ifs with h
  · subst h; rw [← mul_pow, hu]; simp
  · set y := w ^ c * (conj w) ^ d with hy
    have y1 : y ≠ 1 := by
      intro h2
      rw [hy, hc', inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ hw0)] at h2
      exact h (hw.pow_inj (by omega) (by omega) h2)
    have yn : y ^ (n + 1) = 1 := by
      rw [hy, mul_pow, ← pow_mul, ← pow_mul, mul_comm c, mul_comm d, pow_mul, pow_mul, ← map_pow, hw.pow_eq_one]; simp
    have h3 := mul_neg_geom_sum y (n + 1)
    rw [yn, sub_self] at h3
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr (Ne.symm y1))

/-- The average of |∏ Σ X_il u_l ζ_l|^2 over phases. -/
theorem phase (X : Fin n → Λ → ℝ) (u : Λ → ℝ) {w : ℂ} (hw : IsPrimitiveRoot w (n + 1)) :
    ∑ a : Λ → Fin (n + 1), ‖∏ i, ∑ b, (X i b : ℂ) * (u b * w ^ (a b : ℕ))‖ ^ 2 =
      ((n + 1 : ℕ) : ℝ) ^ Fintype.card Λ * ∑ f, ∑ g, if cnt f = cnt g then word X f * word X g * ∏ b, (u b ^ 2) ^ cnt f b else 0 := by
  apply Complex.ofReal_injective
  push_cast
  have h1 : ∀ a : Λ → Fin (n + 1), ((‖∏ i, ∑ b, (X i b : ℂ) * (u b * w ^ (a b : ℕ))‖ : ℂ)) ^ 2 =
      ∑ f : Fin n → Λ, ∑ g : Fin n → Λ, (word X f * word X g * ((∏ b, (u b : ℂ) ^ cnt f b) * ∏ b, (u b : ℂ) ^ cnt g b)) *
        ∏ b, ((w ^ (a b : ℕ)) ^ cnt f b * (conj (w ^ (a b : ℕ))) ^ cnt g b) := by
    intro a
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, prod_univ_sum]
    rw [map_sum, Fintype.piFinset_univ, sum_mul_sum]
    refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
    simp only [map_prod, map_mul, prod_mul_distrib, Complex.conj_ofReal]
    rw [prod_cnt f (fun b => (u b : ℂ)), prod_cnt g (fun b => (u b : ℂ)), prod_cnt f (fun b => w ^ (a b : ℕ)),
      prod_cnt g (fun b => conj (w ^ (a b : ℕ))), word, word]
    push_cast; ring
  rw [sum_congr rfl fun a _ => h1 a, sum_comm, mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [← mul_sum]
  have h2 : ∑ a : Λ → Fin (n + 1), ∏ b, ((w ^ (a b : ℕ)) ^ cnt f b * (conj (w ^ (a b : ℕ))) ^ cnt g b) =
      if cnt f = cnt g then ((n + 1 : ℕ) : ℂ) ^ Fintype.card Λ else 0 := by
    have := (prod_univ_sum (fun _ : Λ => (univ : Finset (Fin (n + 1))))
      (fun b x => (w ^ (x : ℕ)) ^ cnt f b * (conj (w ^ (x : ℕ))) ^ cnt g b)).symm
    rw [Fintype.piFinset_univ] at this
    rw [this, prod_congr rfl fun b _ => root_sum hw (cnt_le f b) (cnt_le g b)]
    split_ifs with h
    · rw [prod_congr rfl (g := fun _ => ((n + 1 : ℕ) : ℂ)) (fun b _ => if_pos (congrFun h b)), prod_const, card_univ]
    · obtain ⟨b, hb⟩ : ∃ b, cnt f b ≠ cnt g b := by by_contra hc; push Not at hc; exact h (funext hc)
      exact prod_eq_zero (mem_univ b) (if_neg hb)
  rw [h2]
  split_ifs with h
  · rw [← h, ← prod_mul_distrib]
    simp only [← mul_pow, ← sq]
    push_cast; ring
  · simp

/-- The pointwise bound. -/
theorem pointwise (X : Fin n → Λ → ℝ) (s : Λ → ℝ) (hX : ∀ a b, ∑ i, X i a * X i b = if a = b then s a else 0) {η : ℝ} (hη : 0 < η)
    (t : Λ → ℝ) (ht : ∀ a, 0 ≤ t a) :
    (∑ f, ∑ g, if cnt f = cnt g then word X f * word X g * ∏ b, t b ^ cnt f b else 0) ≤
      (η * Real.exp 1)⁻¹ ^ n * Real.exp (η * ∑ b, s b * t b) := by
  set w := Complex.exp (2 * Real.pi * Complex.I / ((n + 1 : ℕ) : ℂ)) with hwd
  have hw : IsPrimitiveRoot w (n + 1) := Complex.isPrimitiveRoot_exp (n + 1) (by omega)
  have w1 : ‖w‖ = 1 := hw.norm'_eq_one (by omega)
  have h1 := phase X (fun b => √(t b)) hw
  simp only [Real.sq_sqrt (ht _)] at h1
  have h2 : ∀ a : Λ → Fin (n + 1), ‖∏ i, ∑ b, (X i b : ℂ) * (√(t b) * w ^ (a b : ℕ))‖ ^ 2 ≤
      (η * Real.exp 1)⁻¹ ^ n * Real.exp (η * ∑ b, s b * t b) := by
    intro a
    set x : Λ → ℂ := fun b => √(t b) * w ^ (a b : ℕ) with hx
    have nx : ∀ b, x b * conj (x b) = t b := by
      intro b
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hx]
      simp only [norm_mul, norm_pow, w1, one_pow, mul_one]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (ht b)]
    have h3 : ∑ i, ‖∑ b, (X i b : ℂ) * x b‖ ^ 2 = ∑ b, s b * t b := by
      apply Complex.ofReal_injective
      push_cast
      have : ∀ i, ((‖∑ b, (X i b : ℂ) * x b‖ : ℂ)) ^ 2 = ∑ b, ∑ c, ((X i b * X i c : ℝ) : ℂ) * (x b * conj (x c)) := by
        intro i
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul_sum]
        refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
        rw [map_mul, Complex.conj_ofReal]; push_cast; ring
      rw [sum_congr rfl fun i _ => this i, sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_comm, sum_eq_single b]
      · rw [← sum_mul, ← Complex.ofReal_sum, hX, if_pos rfl, nx]
      · intro c _ hc; rw [← sum_mul, ← Complex.ofReal_sum, hX, if_neg (Ne.symm hc)]; simp
      · simp
    rw [norm_prod, ← prod_pow, ← h3]
    have h4 : ∀ i ∈ univ, ‖∑ b, (X i b : ℂ) * x b‖ ^ 2 ≤ (η * Real.exp 1)⁻¹ * Real.exp (η * ‖∑ b, (X i b : ℂ) * x b‖ ^ 2) := by
      intro i _
      set y := ‖∑ b, (X i b : ℂ) * x b‖ ^ 2
      have := Real.add_one_le_exp (η * y - 1)
      rw [Real.exp_sub] at this
      have e1 := Real.exp_pos 1
      rw [mul_inv, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hη]
      calc y * η = η * y - 1 + 1 := by ring
        _ ≤ _ := this
        _ = _ := by rw [div_eq_inv_mul]
    refine (prod_le_prod₀ (fun _ _ => by positivity) h4).trans (le_of_eq ?_)
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_sum, mul_sum]
  have h5 := sum_le_sum fun a (_ : a ∈ univ) => h2 a
  rw [h1, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul] at h5
  push_cast at h5
  exact le_of_mul_le_mul_left h5 (by positivity)

end DiagonalExpansion
