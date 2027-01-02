module

public import Review.LawEveryProof.ScalarCases
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Lemma 17.2, from one coordinate to many

The proof is that of Paper 1's `Restrict` with a finite set of letters in place of a bit. First the phases of the coefficients
are removed, by comparing the moments term by term. Then the scalar estimate is applied in one coordinate, at each frequency of
the others, and Minkowski's inequality joins the letters. The paper uses Hölder's inequality for `2 l` functions instead.
-/

noncomputable section
namespace FiniteMath.LawEvery
open Finset Filter
open scoped Classical ComplexConjugate

/-! ## Powers of a sum of characters -/

section Powers
variable {A G : Type*} [Fintype A] [AddCommGroup G]

theorem char_sum (ψ : AddChar G ℂ) {I : Type*} (s : Finset I) (f : I → G) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, ψ.map_add_eq_mul, ih]

theorem power_expand (ψ : AddChar G ℂ) (y : A → G) (v : A → ℂ) (k : ℕ) :
    (∑ a, v a * ψ (y a)) ^ k = ∑ s : Fin k → A, (∏ i, v (s i)) * ψ (∑ i, y (s i)) := by
  rw [Fintype.sum_pow]
  refine Fintype.sum_congr _ _ fun s => ?_
  rw [prod_mul_distrib, char_sum]

/-- The even power of the modulus is a double sum over tuples. -/
theorem norm_power_expand [Finite G] (ψ : AddChar G ℂ) (y : A → G) (v : A → ℂ) (k : ℕ) :
    ((‖∑ a, v a * ψ (y a)‖ ^ (2 * k) : ℝ) : ℂ) = ∑ s : Fin k → A, ∑ s' : Fin k → A,
      (∏ i, v (s i)) * conj (∏ i, v (s' i)) * ψ (∑ i, y (s i) - ∑ i, y (s' i)) := by
  rw [pow_mul, ← Complex.normSq_eq_norm_sq, Complex.ofReal_pow, ← Complex.mul_conj, mul_pow, ← map_pow,
    power_expand, map_sum, sum_mul_sum]
  refine Fintype.sum_congr _ _ fun s => Fintype.sum_congr _ _ fun s' => ?_
  rw [map_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  ring

end Powers

variable {ι : Type} [Fintype ι] {q : ℕ} [NeZero q]

/-! ## One coordinate with complex coefficients -/

theorem moment_expand (b : ι → ZMod q) (c : ι → ℂ) (l : ℕ) :
    ((∑ ζ : ZMod q, ‖∑ x, c x * ZMod.stdAddChar (ζ * b x)‖ ^ (2 * l) : ℝ) : ℂ) =
      ∑ s : Fin l → ι, ∑ s' : Fin l → ι, (∏ i, c (s i)) * conj (∏ i, c (s' i)) *
        (if ∑ i, b (s i) - ∑ i, b (s' i) = 0 then (q : ℂ) else 0) := by
  rw [Complex.ofReal_sum]
  simp_rw [norm_power_expand ZMod.stdAddChar (fun x => _ * b x) c l]
  rw [sum_comm]
  refine Fintype.sum_congr _ _ fun s => ?_
  rw [sum_comm]
  refine Fintype.sum_congr _ _ fun s' => ?_
  rw [← mul_sum]
  congr 1
  have h := AddChar.sum_mulShift (∑ i, b (s i) - ∑ i, b (s' i)) (ZMod.isPrimitive_stdAddChar q)
  rw [ZMod.card] at h
  simp only [mul_sub, mul_sum] at h
  rw [h]
  split_ifs <;> simp

theorem remove_phases (b : ι → ZMod q) (c : ι → ℂ) (l : ℕ) :
    ∑ ζ : ZMod q, ‖∑ x, c x * ZMod.stdAddChar (ζ * b x)‖ ^ (2 * l) ≤
      ∑ ζ : ZMod q, ‖∑ x, ((‖c x‖ : ℝ) : ℂ) * ZMod.stdAddChar (ζ * b x)‖ ^ (2 * l) := by
  have h1 := moment_expand b c l
  have h2 := moment_expand b (fun x => ((‖c x‖ : ℝ) : ℂ)) l
  have h3 : ∑ ζ : ZMod q, ‖∑ x, ((‖c x‖ : ℝ) : ℂ) * ZMod.stdAddChar (ζ * b x)‖ ^ (2 * l) =
      ∑ s : Fin l → ι, ∑ s' : Fin l → ι, (∏ i, ‖c (s i)‖) * (∏ i, ‖c (s' i)‖) *
        (if ∑ i, b (s i) - ∑ i, b (s' i) = 0 then (q : ℝ) else 0) := by
    refine Complex.ofReal_injective (h2.trans ?_)
    push_cast
    refine Fintype.sum_congr _ _ fun s => Fintype.sum_congr _ _ fun s' => ?_
    simp only [map_prod, Complex.conj_ofReal]
    congr 1
    split_ifs <;> simp
  have h4 : 0 ≤ ∑ ζ : ZMod q, ‖∑ x, c x * ZMod.stdAddChar (ζ * b x)‖ ^ (2 * l) :=
    sum_nonneg fun _ _ => by positivity
  rw [h3, ← Complex.norm_of_nonneg h4, h1]
  refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => (norm_sum_le _ _).trans (sum_le_sum fun s' _ => ?_))
  rw [norm_mul, norm_mul, Complex.norm_conj, norm_prod, norm_prod]
  refine le_of_eq (congrArg _ ?_)
  split_ifs <;> simp

/-- The scalar estimate for coefficients of any size and phase. -/
theorem homogeneous (b : ι → ZMod q) (d : ι → ℝ) (hd : ∀ x, 0 ≤ d x) (l : ℕ) (hl : 0 < l) (h : ℝ) (hh : 0 < h)
    (H : ∀ u : ι → ℝ, (∀ x, 0 ≤ u x) → ∑ x, u x = 1 →
      ∑ ζ, ‖S b (fun x => d x * u x ^ h) ζ‖ ^ (2 * l) ≤ (q : ℝ)) (g : ι → ℂ) :
    ∑ ζ : ZMod q, ‖∑ x, (d x : ℂ) * g x * ZMod.stdAddChar (ζ * b x)‖ ^ (2 * l) ≤
      q * (∑ x, ‖g x‖ ^ h⁻¹) ^ (h * ((2 * l : ℕ) : ℝ)) := by
  set P := ∑ x, ‖g x‖ ^ h⁻¹ with hP
  have hg (x) : 0 ≤ ‖g x‖ ^ h⁻¹ := Real.rpow_nonneg (norm_nonneg _) _
  have hP0 : 0 ≤ P := sum_nonneg fun x _ => hg x
  rcases hP0.eq_or_lt with h0 | hpos
  · have h1 (x) : g x = 0 := by
      have h2 := (sum_eq_zero_iff_of_nonneg fun x _ => hg x).1 (hP.symm.trans h0.symm) x (mem_univ x)
      exact norm_eq_zero.1 ((Real.rpow_eq_zero (norm_nonneg _) (inv_ne_zero hh.ne')).1 h2)
    simp only [h1, mul_zero, zero_mul, sum_const_zero, norm_zero]
    rw [zero_pow (by omega), sum_const_zero]
    positivity
  have h1 := H (fun x => ‖g x‖ ^ h⁻¹ / P) (fun x => div_nonneg (hg x) hP0) (by rw [← sum_div, ← hP, div_self hpos.ne'])
  refine (remove_phases b (fun x => (d x : ℂ) * g x) l).trans ?_
  rw [Real.rpow_mul_natCast hP0]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h1 (by positivity))
  rw [sum_mul]
  refine Fintype.sum_congr _ _ fun ζ => ?_
  rw [← mul_pow]
  congr 1
  have h2 : ‖((P ^ h : ℝ) : ℂ)‖ = P ^ h := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hP0 _)]
  rw [← h2, ← norm_mul, S, sum_mul]
  congr 1
  refine Fintype.sum_congr _ _ fun x => ?_
  have h3 : ‖(d x : ℂ) * g x‖ = d x * (‖g x‖ ^ h⁻¹ / P) ^ h * P ^ h := by
    rw [mul_assoc, ← Real.mul_rpow (div_nonneg (hg x) hP0) hP0, div_mul_cancel₀ _ hpos.ne',
      Real.rpow_inv_rpow (norm_nonneg _) hh.ne', norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd x)]
  rw [h3]
  push_cast
  ring

/-! ## Minkowski's inequality -/

theorem minkowski_two {I : Type*} [Fintype I] {r C A B : ℝ} (hr : 1 ≤ r) (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (f g : I → ℝ) (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ i, 0 ≤ g i) (hf : ∑ i, f i ^ r ≤ C * A ^ r)
    (hg : ∑ i, g i ^ r ≤ C * B ^ r) : ∑ i, (f i + g i) ^ r ≤ C * (A + B) ^ r := by
  have hr0 : 0 < r := by linarith
  have hroot (u : I → ℝ) (hu0 : ∀ i, 0 ≤ u i) (D : ℝ) (hD : 0 ≤ D) (hu : ∑ i, u i ^ r ≤ C * D ^ r) :
      (∑ i, u i ^ r) ^ (1 / r) ≤ C ^ r⁻¹ * D := by
    rw [one_div]
    refine (Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (hu0 i) _) hu (inv_nonneg.2 hr0.le)).trans_eq ?_
    rw [Real.mul_rpow hC (Real.rpow_nonneg hD _), Real.rpow_rpow_inv hD hr0.ne']
  have h1 := (Real.Lp_add_le_of_nonneg univ hr (fun i _ => hf0 i) fun i _ => hg0 i).trans
    (add_le_add (hroot f hf0 A hA hf) (hroot g hg0 B hB hg))
  have h0 : 0 ≤ ∑ i, (f i + g i) ^ r := sum_nonneg fun i _ => Real.rpow_nonneg (add_nonneg (hf0 i) (hg0 i)) _
  rw [one_div, ← mul_add] at h1
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) h1 hr0.le
  rwa [Real.rpow_inv_rpow h0 hr0.ne', Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_inv_rpow hC hr0.ne'] at h2

theorem minkowski_sum {I X : Type*} [Fintype I] {r C : ℝ} (hr : 1 ≤ r) (hC : 0 ≤ C) (s : Finset X) (f : X → I → ℝ)
    (A : X → ℝ) (hf0 : ∀ x i, 0 ≤ f x i) (hA : ∀ x, 0 ≤ A x) (hf : ∀ x, ∑ i, f x i ^ r ≤ C * A x ^ r) :
    ∑ i, (∑ x ∈ s, f x i) ^ r ≤ C * (∑ x ∈ s, A x) ^ r := by
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (by linarith : r ≠ 0)]
  | insert x s hx ih =>
    simp only [sum_insert hx]
    exact minkowski_two hr hC (hA x) (sum_nonneg fun x _ => hA x) _ _ (hf0 x)
      (fun i => sum_nonneg fun x _ => hf0 x i) (hf x) ih

/-! ## Many coordinates -/

theorem sum_cons {α M : Type*} [Fintype α] [AddCommMonoid M] {t : ℕ} (f : (Fin (t + 1) → α) → M) :
    ∑ x, f x = ∑ a, ∑ x : Fin t → α, f (Fin.cons a x : Fin (t + 1) → α) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t + 1) => α)) f, Fintype.sum_prod_type]
  rfl

/-- The sum of `f` times product weights times the character at `ξ · b(x)`. -/
def transform (b : ι → ZMod q) (d : ι → ℝ) {t : ℕ} (f : (Fin t → ι) → ℂ) (ξ : Fin t → ZMod q) : ℂ :=
  ∑ x : Fin t → ι, ((∏ i, d (x i) : ℝ) : ℂ) * f x * ZMod.stdAddChar (∑ i, ξ i * b (x i))

theorem transform_cons (b : ι → ZMod q) (d : ι → ℝ) {t : ℕ} (f : (Fin (t + 1) → ι) → ℂ) (ζ : ZMod q)
    (ξ : Fin t → ZMod q) : transform b d f (Fin.cons ζ ξ : Fin (t + 1) → ZMod q) =
      ∑ a, (d a : ℂ) * transform b d (fun x => f (Fin.cons a x : Fin (t + 1) → ι)) ξ * ZMod.stdAddChar (ζ * b a) := by
  unfold transform
  rw [sum_cons]
  refine Fintype.sum_congr _ _ fun a => ?_
  rw [mul_sum, sum_mul]
  refine Fintype.sum_congr _ _ fun x => ?_
  rw [Fin.prod_univ_succ, Fin.sum_univ_succ, AddChar.map_add_eq_mul]
  simp only [Fin.cons_zero, Fin.cons_succ]
  push_cast
  ring

/-- The estimate for all complex functions on words, by induction on the length. -/
theorem restriction_weighted (b : ι → ZMod q) (d : ι → ℝ) (hd : ∀ x, 0 ≤ d x) (l : ℕ) (hl : 0 < l) (h : ℝ)
    (hr : 1 ≤ h * ((2 * l : ℕ) : ℝ))
    (H : ∀ u : ι → ℝ, (∀ x, 0 ≤ u x) → ∑ x, u x = 1 →
      ∑ ζ, ‖S b (fun x => d x * u x ^ h) ζ‖ ^ (2 * l) ≤ (q : ℝ)) (t : ℕ) (f : (Fin t → ι) → ℂ) :
    ∑ ξ, ‖transform b d f ξ‖ ^ (2 * l) ≤
      (q : ℝ) ^ t * (∑ x, ‖f x‖ ^ h⁻¹) ^ (h * ((2 * l : ℕ) : ℝ)) := by
  have hh : 0 < h := pos_of_mul_pos_left (zero_lt_one.trans_le hr) (Nat.cast_nonneg _)
  have hpow (z : ℂ) : (‖z‖ ^ h⁻¹) ^ (h * ((2 * l : ℕ) : ℝ)) = ‖z‖ ^ (2 * l) := by
    rw [Real.rpow_mul_natCast (Real.rpow_nonneg (norm_nonneg _) _), Real.rpow_inv_rpow (norm_nonneg _) hh.ne']
  induction t with
  | zero =>
    rw [Fintype.sum_unique, Fintype.sum_unique, hpow]
    simp [transform]
  | succ t ih =>
    rw [sum_cons, sum_comm]
    simp_rw [transform_cons]
    refine (sum_le_sum fun ξ _ => homogeneous b d hd l hl h hh H _).trans ?_
    rw [← mul_sum, pow_succ', mul_assoc, sum_cons (fun x => ‖f x‖ ^ h⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q)
    refine minkowski_sum hr (by positivity) univ _ _ (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
      (fun _ => sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) fun a => ?_
    simp_rw [hpow]
    exact ih _

/-- Lemma 17.2 for one order `l` for which the scalar estimate holds. -/
theorem restriction_of_scalar (b : ι → ZMod q) (ω : ι → ℝ) (hω : ∀ x, 0 ≤ ω x) (l : ℕ) (hl : 0 < l) (α : ℝ)
    (hα : α ≤ l)
    (H : ∀ u : ι → ℝ, (∀ x, 0 ≤ u x) → ∑ x, u x = 1 →
      ∑ ζ, ‖S b (fun x => ω x ^ (α / l / 2) * u x ^ (1 - α / l / 2)) ζ‖ ^ (2 * l) ≤ (q : ℝ))
    (t : ℕ) (D : Finset (Fin t → ι)) :
    ∑ ξ : Fin t → ZMod q, ‖∑ x ∈ D, ((∏ i, ω (x i) : ℝ) : ℂ) * ZMod.stdAddChar (∑ i, ξ i * b (x i))‖ ^ (2 * l) ≤
      (q : ℝ) ^ t * (∑ x ∈ D, ∏ i, ω (x i)) ^ (2 * l - α) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  set h := 1 - α / l / 2 with hh
  have hexp : h * ((2 * l : ℕ) : ℝ) = 2 * l - α := by
    rw [hh]
    push_cast
    field_simp
  have h1 : 1 ≤ h * ((2 * l : ℕ) : ℝ) := by rw [hexp]; linarith
  have hpos : 0 < h := pos_of_mul_pos_left (zero_lt_one.trans_le h1) (Nat.cast_nonneg _)
  have hW (x : Fin t → ι) : 0 ≤ ∏ i, ω (x i) := prod_nonneg fun i _ => hω _
  have h2 := restriction_weighted b (fun x => ω x ^ (α / l / 2)) (fun x => Real.rpow_nonneg (hω x) _) l hl h h1 H t
    (fun x => if x ∈ D then (((∏ i, ω (x i)) ^ h : ℝ) : ℂ) else 0)
  rw [hexp] at h2
  refine (le_of_eq ?_).trans (h2.trans_eq ?_)
  · refine Fintype.sum_congr _ _ fun ξ => ?_
    congr 2
    unfold transform
    simp only [mul_ite, mul_zero, ite_mul, zero_mul]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun x _ => ?_
    congr 1
    rw [← Complex.ofReal_mul]
    congr 1
    rw [Real.finsetProd_rpow _ _ fun i _ => hω _]
    rcases (hW x).eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow hpos.ne', mul_zero]
    · rw [← Real.rpow_add h0, hh, add_sub_cancel, Real.rpow_one]
  · congr 2
    rw [← Fintype.sum_ite_mem D]
    refine Fintype.sum_congr _ _ fun x => ?_
    split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hW x) _), Real.rpow_rpow_inv (hW x) hpos.ne']
    · rw [norm_zero, Real.zero_rpow (inv_ne_zero hpos.ne')]

/-- Lemma 17.2. For all large `l` the display (43) holds for all lengths and all sets of words. -/
theorem restriction [Fact q.Prime] [Nonempty ι] (b : ι → ZMod q) (hb : Function.Injective b) (ω : ι → ℝ)
    (hω0 : ∀ x, 0 < ω x) (hω1 : ∀ x, ω x ≤ 1) (α : ℝ) (hα : 0 < α) (hΩ : (∑ x, ω x) ^ α < q) :
    ∀ᶠ l : ℕ in atTop, ∀ (t : ℕ) (D : Finset (Fin t → ι)),
      ∑ ξ : Fin t → ZMod q, ‖∑ x ∈ D, ((∏ i, ω (x i) : ℝ) : ℂ) * ZMod.stdAddChar (∑ i, ξ i * b (x i))‖ ^ (2 * l) ≤
        (q : ℝ) ^ t * (∑ x ∈ D, ∏ i, ω (x i)) ^ (2 * l - α) := by
  obtain ⟨N, hN⟩ := exists_nat_ge α
  filter_upwards [scalar_bound b hb ω hω0 hω1 α hα hΩ, eventually_ge_atTop N, eventually_gt_atTop 0] with l h1 h2 h3
  exact restriction_of_scalar b ω (fun x => (hω0 x).le) l h3 α (hN.trans (by exact_mod_cast h2)) h1

end FiniteMath.LawEvery
