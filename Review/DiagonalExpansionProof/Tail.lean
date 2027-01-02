module

public import Review.DiagonalExpansionProof.Gram
public import Review.DiagonalExpansionProof.Resolvent
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-! # Large degrees

|n^k (n-k)! / n! p_k| θ^k ≤ e (n + 1) exp(θ A √m / (1 - θ r)). -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalExpansion
open Finset
open scoped Nat Classical

variable {n : ℕ}

/-- The singular value decomposition in coordinates. -/
theorem svd (T : Matrix (Fin n) (Fin n) ℝ) : ∃ (v : Fin n → Fin n → ℝ) (μ : Fin n → ℝ), (∀ l, 0 ≤ μ l) ∧
    (∀ l l', ∑ j, v l j * v l' j = if l = l' then 1 else 0) ∧ (∀ i j, ∑ l, v l i * v l j = if i = j then 1 else 0) ∧
    (∀ l j, ∑ i, T i j * ∑ k, T i k * v l k = μ l * v l j) := by
  have hA : (T.transpose * T).IsHermitian := by
    have := Matrix.isHermitian_conjTranspose_mul_self T
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  set U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary.1 with hU
  have u1 : U.transpose * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have u2 : U * U.transpose = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have e4 : ∀ l j, ∑ i, T i j * ∑ k, T i k * U k l = hA.eigenvalues l * U j l := by
    intro l j
    have h := congrFun (hA.mulVec_eigenvectorBasis l) j
    simp only [Pi.smul_apply, smul_eq_mul] at h
    have h' : ∑ k, (T.transpose * T) j k * U k l = hA.eigenvalues l * U j l := h
    rw [← h']
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
  have e1 : ∀ l l', ∑ j, U j l * U j l' = if l = l' then 1 else 0 := by
    intro l l'
    have := congrFun (congrFun u1 l) l'
    rw [Matrix.mul_apply, Matrix.one_apply] at this; exact this
  refine ⟨fun l j => U j l, hA.eigenvalues, fun l => ?_, e1, ?_, e4⟩
  · have h : hA.eigenvalues l = ∑ i, (∑ k, T i k * U k l) ^ 2 := by
      have h1 : ∑ j, U j l * (hA.eigenvalues l * U j l) = hA.eigenvalues l := by
        have := e1 l l
        rw [if_pos rfl] at this
        calc _ = hA.eigenvalues l * ∑ j, U j l * U j l := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
          _ = _ := by rw [this, mul_one]
      rw [← h1]
      simp only [← e4, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sq, sum_mul_sum, sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
    rw [h]; positivity
  · intro i j
    have := congrFun (congrFun u2 i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at this; exact this

/-- The coefficients of the permanent of P + zθXY^t through words. -/
theorem words (X Y : Fin n → Option (Fin n) → ℝ) (z : ℝ) :
    ∑ s : Equiv.Perm (Fin n), ∏ i, (X i none * Y (s i) none + z * ∑ l, X i (some l) * Y (s i) (some l)) =
      ∑ k ∈ range (n + 1), (∑ f : Fin n → Option (Fin n) with n - cnt f none = k, word X f * sym Y f) * z ^ k := by
  have h1 : ∀ s : Equiv.Perm (Fin n), ∏ i, (X i none * Y (s i) none + z * ∑ l, X i (some l) * Y (s i) (some l)) =
      ∑ f : Fin n → Option (Fin n), z ^ (n - cnt f none) * (word X f * word Y (f ∘ s.symm)) := by
    intro s
    have e : ∀ i, X i none * Y (s i) none + z * ∑ l, X i (some l) * Y (s i) (some l) =
        ∑ b : Option (Fin n), (if b = none then 1 else z) * (X i b * Y (s i) b) := by
      intro i; rw [Fintype.sum_option, mul_sum]; simp
    rw [prod_congr rfl fun i _ => e i, prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun f _ => ?_
    rw [prod_mul_distrib, prod_mul_distrib]
    congr 1
    · rw [prod_ite, prod_const_one, one_mul, prod_const]
      congr 1
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => f i = none)
      rw [card_univ, Fintype.card_fin] at this
      rw [cnt]; convert (Nat.sub_eq_of_eq_add' this.symm).symm using 2; congr!
    · rw [word, word]
      congr 1
      rw [← Equiv.prod_comp s (fun i => Y i ((f ∘ s.symm) i))]
      refine prod_congr rfl fun i _ => ?_
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rw [sum_congr rfl fun s _ => h1 s, sum_comm]
  have h2 : ∀ f : Fin n → Option (Fin n), ∑ s : Equiv.Perm (Fin n), z ^ (n - cnt f none) * (word X f * word Y (f ∘ s.symm)) =
      z ^ (n - cnt f none) * (word X f * sym Y f) := by
    intro f
    rw [← mul_sum, ← mul_sum, sym]
    congr 2
    exact Fintype.sum_equiv (Equiv.symm (Equiv.refl _) |>.trans ⟨Equiv.symm, Equiv.symm, fun s => s.symm_symm, fun s => s.symm_symm⟩) _ _ fun s => rfl
  rw [sum_congr rfl fun f _ => h2 f]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (n + 1)) (g := fun f : Fin n → Option (Fin n) => n - cnt f none)
    (fun f _ => by simp)]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun f hf => by rw [(mem_filter.mp hf).2]; ring

theorem coeffs_eq {a b : ℕ → ℝ} {N : ℕ} (h : ∀ z : ℝ, ∑ k ∈ range N, a k * z ^ k = ∑ k ∈ range N, b k * z ^ k) :
    ∀ k < N, a k = b k := by
  intro k hk
  have : (∑ k ∈ range N, Polynomial.monomial k (a k)) = ∑ k ∈ range N, Polynomial.monomial k (b k) := by
    apply Polynomial.funext
    intro z
    simpa [Polynomial.eval_finsetSum, Polynomial.eval_monomial] using h z
  have := congrArg (fun p : Polynomial ℝ => p.coeff k) this
  simpa [Polynomial.finsetSum_coeff, Finsupp.single_apply, hk] using this

variable {T : Matrix (Fin n) (Fin n) ℝ} {m : ℕ} {A r : ℝ} (H : Good T m A r)
include H

theorem frob : ∑ i, ∑ j, T i j ^ 2 ≤ A ^ 2 * m / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast H.n1
  have h := sum_le_sum fun j (_ : j ∈ univ) => col_sq H (Sum.inr j)
  simp only [Fintype.sum_sum_type, blk, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, wt] at h
  rw [sum_comm]
  refine le_trans (le_of_eq (by simp)) (h.trans (le_of_eq ?_))
  simp; field_simp

/-- The bound for all degrees. -/
theorem tail {θ : ℝ} (h1 : 1 ≤ θ) (hr : θ * r < 1) {k : ℕ} (hk : k ≤ n) :
    |om n k * pk T k| * θ ^ k ≤ Real.exp 1 * (n + 1) * Real.exp (θ * (A * √m) / (1 - θ * r)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast H.n1
  have hθ : 0 < θ := by linarith
  have r0 := H.r0; have A0 := H.A0
  obtain ⟨v, μ, μ0, v1, v2, tv⟩ := svd T
  set y : Fin n → Fin n → ℝ := fun l i => ∑ j, T i j * v l j with hy
  have yy : ∀ l l', ∑ i, y l i * y l' i = if l = l' then μ l else 0 := by
    intro l l'
    calc _ = ∑ j, v l j * ∑ i, T i j * y l' i := by
          have : ∀ i, y l i * y l' i = ∑ j, v l j * (T i j * y l' i) := by
            intro i
            rw [show y l i = ∑ j, T i j * v l j from rfl, sum_mul]
            exact sum_congr rfl fun j _ => by ring
          rw [sum_congr rfl fun i _ => this i, sum_comm]
          exact sum_congr rfl fun j _ => by rw [mul_sum]
      _ = μ l' * ∑ j, v l j * v l' j := by
          rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [hy]; simp only [tv]; ring
      _ = _ := by rw [v1]; split_ifs with h <;> simp [h]
  have ysum : ∀ l, ∑ i, y l i = 0 := by
    intro l; simp only [hy]; rw [sum_comm]
    exact sum_eq_zero fun j _ => by rw [← sum_mul, H.colsum, zero_mul]
  have vsum : ∀ l, μ l * ∑ j, v l j = 0 := by
    intro l
    rw [mul_sum, sum_congr rfl fun j _ => (tv l j).symm, sum_comm]
    exact sum_eq_zero fun i _ => by rw [← sum_mul, H.rowsum, zero_mul]
  have μr : ∀ l, √(μ l) ≤ r := by
    intro l
    refine Real.sqrt_le_iff.mpr ⟨r0.le, ?_⟩
    have h := H.op (v l)
    have a1 : ∑ i, (∑ j, T i j * v l j) ^ 2 = μ l := by
      have := yy l l; rw [if_pos rfl] at this; rw [← this]; exact sum_congr rfl fun i _ => sq _
    have a2 : ∑ j, v l j ^ 2 = 1 := by
      have := v1 l l; rw [if_pos rfl] at this; rw [← this]; exact sum_congr rfl fun i _ => sq _
    rwa [a1, a2, mul_one] at h
  have μs : ∑ l, √(μ l) ≤ A * √m := by
    have b1 : ∑ l, μ l ≤ A ^ 2 * m / n := by
      refine le_trans (le_of_eq ?_) (frob H)
      have : ∀ l, μ l = ∑ i, ∑ j, ∑ k, T i j * T i k * (v l j * v l k) := by
        intro l
        have := yy l l; rw [if_pos rfl] at this; rw [← this]
        refine sum_congr rfl fun i _ => ?_
        simp only [hy]; rw [sum_mul_sum]
        exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
      rw [sum_congr rfl fun l _ => this l, sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      simp only [← mul_sum, v2]
      simp; ring
    have b2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := fun l => √(μ l))
    rw [card_univ, Fintype.card_fin, sum_congr rfl fun l _ => Real.sq_sqrt (μ0 l)] at b2
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine b2.trans ?_
    calc _ ≤ n * (A ^ 2 * m / n) := by gcongr
      _ = _ := by field_simp
  -- the factors
  set X : Fin n → Option (Fin n) → ℝ := fun i b => b.elim (1 / √n) fun l => √θ * y l i / √√(μ l) with hX
  set Y : Fin n → Option (Fin n) → ℝ := fun i b => b.elim (1 / √n) fun l => √θ * √√(μ l) * v l i with hY
  set s : Option (Fin n) → ℝ := fun b => b.elim 1 fun l => θ * √(μ l) with hs
  have s0 : ∀ l, 0 ≤ √(μ l) := fun l => Real.sqrt_nonneg _
  have sn : (1 / √(n : ℝ)) * (1 / √n) = 1 / n := by rw [div_mul_div_comm, Real.mul_self_sqrt hn.le, one_mul]
  have sθ : √θ * √θ = θ := Real.mul_self_sqrt hθ.le
  have qq : ∀ l, √√(μ l) * √√(μ l) = √(μ l) := fun l => Real.mul_self_sqrt (s0 l)
  have nn : ∑ _i : Fin n, (1 / √(n : ℝ)) * (1 / √n) = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sn]; field_simp
  have y0 : ∀ l, μ l = 0 → ∀ i, y l i = 0 := by
    intro l h i
    have := yy l l; rw [if_pos rfl, h] at this
    have h2 := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (y l i))).mp this i (mem_univ _)
    exact mul_self_eq_zero.mp h2
  have v0 : ∀ l, √√(μ l) * ∑ j, v l j = 0 := by
    intro l
    rcases mul_eq_zero.mp (vsum l) with h | h
    · rw [h]; simp
    · rw [h, mul_zero]
  have GX : ∀ a b, ∑ i, X i a * X i b = if a = b then s a else 0 := by
    have c1 : ∀ l, ∑ i, X i none * X i (some l) = 0 := by
      intro l
      calc _ = 1 / √n * (√θ / √√(μ l)) * ∑ i, y l i := by
            rw [mul_sum]; exact sum_congr rfl fun i _ => by simp only [hX, Option.elim]; ring
        _ = 0 := by rw [ysum, mul_zero]
    rintro (_ | l) (_ | l')
    · rw [if_pos rfl]; exact nn
    · rw [if_neg (by simp)]; exact c1 l'
    · rw [if_neg (by simp), ← c1 l]; exact sum_congr rfl fun i _ => mul_comm _ _
    · have : ∑ i, X i (some l) * X i (some l') = θ / (√√(μ l) * √√(μ l')) * ∑ i, y l i * y l' i := by
        rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
        simp only [hX, Option.elim]
        rw [div_mul_div_comm, show √θ * y l i * (√θ * y l' i) = √θ * √θ * (y l i * y l' i) by ring, sθ]; ring
      rw [this, yy]
      by_cases h : l = l'
      · subst h; rw [if_pos rfl, if_pos rfl, qq, div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt]; rfl
      · rw [if_neg h, if_neg (by simpa using h), mul_zero]
  have GY : ∀ a b, ∑ i, Y i a * Y i b = if a = b then s a else 0 := by
    have c1 : ∀ l, ∑ i, Y i none * Y i (some l) = 0 := by
      intro l
      calc _ = 1 / √n * √θ * (√√(μ l) * ∑ i, v l i) := by
            rw [mul_sum, mul_sum]; exact sum_congr rfl fun i _ => by simp only [hY, Option.elim]; ring
        _ = 0 := by rw [v0, mul_zero]
    rintro (_ | l) (_ | l')
    · rw [if_pos rfl]; exact nn
    · rw [if_neg (by simp)]; exact c1 l'
    · rw [if_neg (by simp), ← c1 l]; exact sum_congr rfl fun i _ => mul_comm _ _
    · have : ∑ i, Y i (some l) * Y i (some l') = θ * (√√(μ l) * √√(μ l')) * ∑ i, v l i * v l' i := by
        rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
        simp only [hY, Option.elim]
        rw [show √θ * √√(μ l) * v l i * (√θ * √√(μ l') * v l' i) = √θ * √θ * (√√(μ l) * √√(μ l')) * (v l i * v l' i) by ring, sθ]
      rw [this, v1]
      by_cases h : l = l'
      · subst h; rw [if_pos rfl, if_pos rfl, qq, mul_one]; rfl
      · rw [if_neg h, if_neg (by simpa using h), mul_zero]
  have XY : ∀ i j, ∑ l, X i (some l) * Y j (some l) = θ * T i j := by
    intro i j
    have c1 : ∀ l, X i (some l) * Y j (some l) = ∑ k, θ * (T i k * (v l k * v l j)) := by
      intro l
      have c2 : X i (some l) * Y j (some l) = θ * (y l i * v l j) := by
        simp only [hX, hY, Option.elim]
        by_cases h : μ l = 0
        · rw [y0 l h]; simp
        · have : √√(μ l) ≠ 0 := by
            have : 0 < μ l := lt_of_le_of_ne (μ0 l) (Ne.symm h)
            positivity
          calc _ = √θ * √θ * (y l i * v l j) * (√√(μ l) / √√(μ l)) := by ring
            _ = _ := by rw [sθ, div_self this, mul_one]
      rw [c2, show y l i = ∑ j, T i j * v l j from rfl, sum_mul, mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [sum_congr rfl fun l _ => c1 l, sum_comm]
    simp only [← mul_sum, v2]
    simp
  -- comparison of coefficients
  have co : om n k * pk T k * θ ^ k = (n : ℝ) ^ n / n ! * ∑ f : Fin n → Option (Fin n) with n - cnt f none = k, word X f * sym Y f := by
    have p := fun z : ℝ => permanent (RingHom.id ℝ) H.n1 T (z * θ)
    have w := words X Y
    have e : ∀ z : ℝ, ∑ k ∈ range (n + 1), (om n k * pk T k * θ ^ k) * z ^ k = ∑ k ∈ range (n + 1),
        ((n : ℝ) ^ n / n ! * ∑ f : Fin n → Option (Fin n) with n - cnt f none = k, word X f * sym Y f) * z ^ k := by
      intro z
      have p1 := p z
      have w1 := w z
      simp only [RingHom.id_apply] at p1
      have q : ∀ (s : Equiv.Perm (Fin n)) i, X i none * Y (s i) none + z * ∑ l, X i (some l) * Y (s i) (some l) =
          1 / n + z * θ * T i (s i) := by
        intro s i; rw [XY, ← sn]; simp only [hX, hY, Option.elim]; ring
      simp only [q] at w1
      rw [w1] at p1
      rw [sum_congr rfl fun k _ => mul_assoc ((n : ℝ) ^ n / n !) _ _, ← mul_sum, p1]
      exact sum_congr rfl fun k _ => by rw [mul_pow]; ring
    exact coeffs_eq e k (by omega)
  -- the Gram bound
  set η : ℝ := n / (n + 1) with hη
  have η0 : 0 < η := by positivity
  have η1 : η < 1 := by rw [hη, div_lt_one (by positivity)]; linarith
  have sr : ∀ l, θ * √(μ l) ≤ θ * r := fun l => mul_le_mul_of_nonneg_left (μr l) hθ.le
  have hs1 : ∀ a, η * s a < 1 := by
    intro a
    rcases a with _ | l
    · simpa [hs] using η1
    · have := sr l
      have : 0 ≤ θ * √(μ l) := by positivity
      simp only [hs, Option.elim]; nlinarith
  set Z : ℝ := (n + 1) * Real.exp (θ * (A * √m) / (1 - θ * r)) with hZ
  have pr : ∏ a, 1 / (1 - η * s a) ≤ Z := by
    rw [Fintype.prod_option]
    refine mul_le_mul ?_ ?_ (prod_nonneg fun l _ => ?_) (by positivity)
    · simp only [hs, Option.elim, hη]; apply le_of_eq; field_simp; ring
    · have d0 : 0 < 1 - θ * r := by linarith
      have : ∀ l ∈ univ, 1 / (1 - η * s (some l)) ≤ Real.exp (θ * √(μ l) / (1 - θ * r)) := by
        intro l _
        have a1 := sr l
        have a2 : 0 ≤ θ * √(μ l) := by positivity
        have a3 : 0 < 1 - θ * √(μ l) := by linarith
        simp only [hs, Option.elim]
        calc _ ≤ 1 / (1 - θ * √(μ l)) := one_div_le_one_div_of_le a3 (by nlinarith)
          _ = θ * √(μ l) / (1 - θ * √(μ l)) + 1 := by field_simp; ring
          _ ≤ θ * √(μ l) / (1 - θ * r) + 1 := by gcongr
          _ ≤ _ := Real.add_one_le_exp _
      refine (prod_le_prod₀ (fun l _ => ?_) this).trans ?_
      · have := hs1 (some l); exact (one_div_pos.mpr (by linarith)).le
      · rw [← Real.exp_sum]
        refine Real.exp_le_exp.mpr ?_
        rw [← sum_div, ← mul_sum]
        gcongr
    · have := hs1 (some l); exact (one_div_pos.mpr (by linarith)).le
  have en : (n : ℝ) ^ n / n ! * (η * Real.exp 1)⁻¹ ^ n ≤ Real.exp 1 := by
    have a1 := Real.pow_div_factorial_le_exp _ hn.le n
    have a2 : η⁻¹ ^ n ≤ Real.exp 1 := by
      have : η⁻¹ ≤ Real.exp (1 / n) := by
        refine le_trans (le_of_eq ?_) (Real.add_one_le_exp (1 / (n : ℝ)))
        rw [hη]; field_simp; ring
      calc _ ≤ Real.exp (1 / n) ^ n := pow_le_pow_left₀ (by positivity) this n
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; field_simp
    have a3 : (Real.exp 1)⁻¹ ^ n = Real.exp (-n) := by rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
    rw [mul_inv, mul_pow, a3]
    calc _ ≤ Real.exp n * (Real.exp 1 * Real.exp (-n)) := by gcongr
      _ = Real.exp 1 := by rw [mul_left_comm, ← Real.exp_add]; simp
  have fin : ∀ X' : Fin n → Option (Fin n) → ℝ, (∀ a b, ∑ i, X' i a * X' i b = if a = b then s a else 0) →
      (n : ℝ) ^ n / n ! * ∑ f : Fin n → Option (Fin n), word X' f * sym X' f ≤ Real.exp 1 * Z := by
    intro X' hX'
    have b1 := gram_le X' s (fun a b => by convert hX' a b) η0 hs1
    have b2 : ∑ f : Fin n → Option (Fin n), word X' f * sym X' f =
        ∑ f : Fin n → Option (Fin n), ∑ g : Equiv.Perm (Fin n), word X' f * word X' (f ∘ g) :=
      sum_congr rfl fun f _ => by rw [sym, mul_sum]
    have Z0 : 0 < Z := by positivity
    rw [b2]
    calc _ ≤ (n : ℝ) ^ n / n ! * ((η * Real.exp 1)⁻¹ ^ n * Z) := by gcongr; exact b1.trans (by gcongr)
      _ = (n : ℝ) ^ n / n ! * (η * Real.exp 1)⁻¹ ^ n * Z := by ring
      _ ≤ _ := by gcongr
  have mx := mixed X Y fun c => n - c none = k
  have np : (0 : ℝ) ≤ (n : ℝ) ^ n / n ! := by positivity
  rw [← abs_of_pos (pow_pos hθ k), ← abs_mul, co, abs_mul, abs_of_nonneg np]
  have := mul_le_mul_of_nonneg_left mx np
  have f1 := fin X GX
  have f2 := fin Y GY
  have e : Real.exp 1 * (n + 1) * Real.exp (θ * (A * √m) / (1 - θ * r)) = Real.exp 1 * Z := by rw [hZ]; ring
  rw [e]
  have d : (n : ℝ) ^ n / n ! * ((∑ f, word X f * sym X f + ∑ f, word Y f * sym Y f) / 2) =
      ((n : ℝ) ^ n / n ! * ∑ f, word X f * sym X f + (n : ℝ) ^ n / n ! * ∑ f, word Y f * sym Y f) / 2 := by ring
  rw [d] at this
  refine le_trans (le_of_eq ?_) (this.trans (by linarith))
  congr!

end DiagonalExpansion
