module

public import FiniteMath.LostCycle.Fourier
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A polynomial that is nonnegative and vanishes at one type only

For every vector q of slot probabilities there is a polynomial of degree at most max(4, m),
unchanged by shifts, that is nonnegative on the simplex and vanishes there exactly at the
shifts of q.
-/

noncomputable section
open Finset
open scoped Classical
namespace LostCycle

variable {m : ℕ} [NeZero m]
set_option linter.unusedSectionVars false

/-- The function is given by a real polynomial of degree at most d. -/
def isPoly (d : ℕ) (f : (ZMod m → ℝ) → ℝ) : Prop :=
  ∃ P : MvPolynomial (ZMod m) ℝ, P.totalDegree ≤ d ∧ ∀ p, MvPolynomial.eval p P = f p

theorem isPoly_mono {d e : ℕ} (h : d ≤ e) {f : (ZMod m → ℝ) → ℝ} (hf : isPoly d f) :
    isPoly e f := by
  obtain ⟨P, hP, eP⟩ := hf
  exact ⟨P, hP.trans h, eP⟩

theorem isPoly_const (d : ℕ) (c : ℝ) : isPoly (m := m) d fun _ => c :=
  ⟨MvPolynomial.C c, by simp, by simp⟩

theorem isPoly_coord (i : ZMod m) : isPoly 1 fun p => p i :=
  ⟨MvPolynomial.X i, by simp, by simp⟩

theorem isPoly_add {d : ℕ} {f g : (ZMod m → ℝ) → ℝ} (hf : isPoly d f) (hg : isPoly d g) :
    isPoly d fun p => f p + g p := by
  obtain ⟨P, hP, eP⟩ := hf
  obtain ⟨Q, hQ, eQ⟩ := hg
  exact ⟨P + Q, (MvPolynomial.totalDegree_add _ _).trans (max_le hP hQ), by simp [eP, eQ]⟩

theorem isPoly_mul {d e : ℕ} {f g : (ZMod m → ℝ) → ℝ} (hf : isPoly d f) (hg : isPoly e g) :
    isPoly (d + e) fun p => f p * g p := by
  obtain ⟨P, hP, eP⟩ := hf
  obtain ⟨Q, hQ, eQ⟩ := hg
  exact ⟨P * Q, (MvPolynomial.totalDegree_mul _ _).trans (add_le_add hP hQ), by simp [eP, eQ]⟩

theorem isPoly_smul {d : ℕ} {f : (ZMod m → ℝ) → ℝ} (c : ℝ) (hf : isPoly d f) :
    isPoly d fun p => c * f p := by
  simpa using isPoly_mul (isPoly_const 0 c) hf

theorem isPoly_sub {d : ℕ} {f g : (ZMod m → ℝ) → ℝ} (hf : isPoly d f) (hg : isPoly d g) :
    isPoly d fun p => f p - g p := by
  simpa [sub_eq_add_neg] using isPoly_add hf (isPoly_smul (-1) hg)

theorem isPoly_sum {α : Type*} {d : ℕ} (s : Finset α) {f : α → (ZMod m → ℝ) → ℝ}
    (hf : ∀ i ∈ s, isPoly d (f i)) : isPoly d fun p => ∑ i ∈ s, f i p := by
  induction s using Finset.induction_on with
  | empty => simpa using isPoly_const d 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact isPoly_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Real and imaginary part are polynomials of degree at most d. -/
def isPolyC (d : ℕ) (f : (ZMod m → ℝ) → ℂ) : Prop :=
  isPoly d (fun p => (f p).re) ∧ isPoly d fun p => (f p).im

theorem isPolyC_mul {d e : ℕ} {f g : (ZMod m → ℝ) → ℂ} (hf : isPolyC d f) (hg : isPolyC e g) :
    isPolyC (d + e) fun p => f p * g p := by
  simp only [isPolyC, Complex.mul_re, Complex.mul_im]
  exact ⟨isPoly_sub (isPoly_mul hf.1 hg.1) (isPoly_mul hf.2 hg.2),
    isPoly_add (isPoly_mul hf.1 hg.2) (isPoly_mul hf.2 hg.1)⟩

theorem isPolyC_const (d : ℕ) (c : ℂ) : isPolyC (m := m) d fun _ => c :=
  ⟨isPoly_const d _, isPoly_const d _⟩

theorem isPolyC_coef (j : ZMod m) : isPolyC 1 fun p => coef p j := by
  simp only [isPolyC, coef, Complex.re_sum, Complex.im_sum, Complex.re_mul_ofReal,
    Complex.im_mul_ofReal]
  exact ⟨isPoly_sum _ fun i _ => isPoly_smul _ (isPoly_coord i),
    isPoly_sum _ fun i _ => isPoly_smul _ (isPoly_coord i)⟩

theorem isPolyC_term (J : List (ZMod m)) : isPolyC J.length (term J) := by
  induction J with
  | nil =>
    have e : term (m := m) [] = fun _ => 1 := funext fun p => by simp [term]
    rw [e]
    exact isPolyC_const _ 1
  | cons j J ih =>
    have := isPolyC_mul (isPolyC_coef j) ih
    have e : term (j :: J) = fun p => coef p j * term J p := funext fun p => by simp [term]
    rw [List.length_cons, add_comm, e]
    exact this

theorem isPoly_norm (j : ZMod m) : isPoly 2 fun p => ‖coef p j‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply]
  have h := isPolyC_coef (m := m) j
  exact isPoly_add (isPoly_mul h.1 h.1) (isPoly_mul h.2 h.2)

/-- On a bounded set a product is at most its first order part at (1, …, 1) plus a
constant times the squared distance. -/
theorem product_bound (k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ B, 0 ≤ B ∧ ∀ r : Fin k → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ R) →
      ∏ i, r i ≤ 1 + ∑ i, (r i - 1) + B * ∑ i, (r i - 1)^2 := by
  induction k with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ k ih =>
    obtain ⟨B, hB, h⟩ := ih
    refine ⟨R * B + k + 1, by positivity, fun r hr => ?_⟩
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h1 := h (fun i => r i.succ) fun i => hr _
    have h2 : (∑ i : Fin k, (r i.succ - 1))^2 ≤ k * ∑ i : Fin k, (r i.succ - 1)^2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i : Fin k => r i.succ - 1)
    have h3 : 0 ≤ ∑ i : Fin k, (r i.succ - 1)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    obtain ⟨h4, h5⟩ := hr 0
    generalize ∏ i : Fin k, r i.succ = Q at *
    generalize ∑ i : Fin k, (r i.succ - 1) = s at *
    generalize ∑ i : Fin k, (r i.succ - 1)^2 = t at *
    generalize r 0 = x at *
    have a1 : x * Q ≤ x * (1 + s + B * t) := mul_le_mul_of_nonneg_left h1 h4
    have a2 : x * (B * t) ≤ R * (B * t) := mul_le_mul_of_nonneg_right h5 (by positivity)
    have a3 : (x - 1) * s ≤ ((x - 1)^2 + s^2) / 2 := by nlinarith [sq_nonneg (x - 1 - s)]
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have a4 : 0 ≤ (R * B + k) * (x-1)^2 := by positivity
    have a5 : 0 ≤ (k:ℝ) * t := by positivity
    have a6 : 0 ≤ (x-1)^2 := sq_nonneg _
    nlinarith

/-- The same bound in terms of the squares of the factors. -/
theorem product_bound_sq (k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ B, 0 ≤ B ∧ ∀ r : Fin k → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ R) →
      ∏ i, r i ≤ 1 + ∑ i, ((r i)^2 - 1) / 2 + B * ∑ i, ((r i)^2 - 1)^2 := by
  obtain ⟨B, hB, h⟩ := product_bound k hR
  refine ⟨B, hB, fun r hr => (h r hr).trans ?_⟩
  have h1 : ∑ i, (r i - 1) ≤ ∑ i, ((r i)^2 - 1) / 2 :=
    Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (r i - 1)]
  have h2 : ∑ i, (r i - 1)^2 ≤ ∑ i, ((r i)^2 - 1)^2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have e : ((r i)^2 - 1)^2 = (r i - 1)^2 * (r i + 1)^2 := by ring
    rw [e]
    exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith [(hr i).1])
  have := mul_le_mul_of_nonneg_left h2 hB
  linarith

/-- One product of Fourier coefficients: a nonnegative function that vanishes at q, and
elsewhere only where the product has the same value as at q. -/
theorem peak_term {k : ℕ} (y : Fin k → ZMod m) (hy : ∑ i, y i = 0) (q : ZMod m → ℝ)
    (hq : ∀ i, coef q (y i) ≠ 0) :
    ∃ f : (ZMod m → ℝ) → ℝ, isPoly (max 4 k) f ∧ (∀ p p', sameType p p' → f p = f p') ∧
      (∀ p ∈ simplex m, 0 ≤ f p) ∧ f q = 0 ∧
      ∀ p ∈ simplex m, f p = 0 → term (List.ofFn y) p = term (List.ofFn y) q := by
  have t (p : ZMod m → ℝ) : term (List.ofFn y) p = ∏ i, coef p (y i) := by
    simp [term, List.map_ofFn, List.prod_ofFn]
  have nz : term (List.ofFn y) q ≠ 0 := by
    rw [t]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hq i
  obtain ⟨B, hB, bound⟩ := product_bound_sq k (R := ∑ i, ‖coef q (y i)‖⁻¹) (by positivity)
  let r (p : ZMod m → ℝ) (i : Fin k) : ℝ := ‖coef p (y i)‖ / ‖coef q (y i)‖
  have rq (i : Fin k) : r q i = 1 := div_self (norm_ne_zero_iff.mpr (hq i))
  have prod_r (p : ZMod m → ℝ) :
      ∏ i, r p i = ‖term (List.ofFn y) p * (term (List.ofFn y) q)⁻¹‖ := by
    rw [t, t, norm_mul, norm_inv, norm_prod, norm_prod, ← div_eq_mul_inv, ← Finset.prod_div_distrib]
  have le (p : ZMod m → ℝ) (hp : p ∈ simplex m) :
      ‖term (List.ofFn y) p * (term (List.ofFn y) q)⁻¹‖ ≤
        1 + ∑ i, ((r p i)^2 - 1) / 2 + B * ∑ i, ((r p i)^2 - 1)^2 := by
    rw [← prod_r]
    refine bound _ fun i => ⟨by positivity, ?_⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ‖coef q (y i)‖⁻¹)
      (fun j _ => by positivity) (Finset.mem_univ i))
    change _ / _ ≤ _
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (norm_coef_le hp _)
  refine ⟨fun p => 1 + ∑ i, ((r p i)^2 - 1) / 2 + (B + 1) * ∑ i, ((r p i)^2 - 1)^2 -
    (term (List.ofFn y) p * (term (List.ofFn y) q)⁻¹).re, ?_, ?_, ?_, ?_, ?_⟩
  · have hr (i : Fin k) : isPoly 2 fun p => (r p i)^2 - 1 := by
      refine isPoly_sub ?_ (isPoly_const 2 1)
      have := isPoly_smul (‖coef q (y i)‖^2)⁻¹ (isPoly_norm (y i))
      have e (p : ZMod m → ℝ) : (r p i)^2 = (‖coef q (y i)‖^2)⁻¹ * ‖coef p (y i)‖^2 := by
        simp only [r]
        rw [div_pow, div_eq_inv_mul]
      simpa only [e] using this
    refine isPoly_sub (isPoly_add (isPoly_add (isPoly_const _ 1) ?_) ?_) ?_
    · refine isPoly_sum _ fun i _ => isPoly_mono (by omega : 2 ≤ max 4 k) ?_
      simpa only [div_eq_inv_mul] using isPoly_smul (2:ℝ)⁻¹ (hr i)
    · refine isPoly_smul _ (isPoly_sum _ fun i _ => isPoly_mono (by omega : 2 + 2 ≤ max 4 k) ?_)
      simpa only [sq] using isPoly_mul (hr i) (hr i)
    · refine isPoly_mono (by simp : (List.ofFn y).length + 0 ≤ max 4 k) ?_
      exact (isPolyC_mul (isPolyC_term (List.ofFn y))
        (isPolyC_const 0 (term (List.ofFn y) q)⁻¹)).1
  · intro p p' h
    have hs : (List.ofFn y).sum = 0 := by rw [List.sum_ofFn, hy]
    simp only [r, norm_coef_same h, term_same hs h]
  · intro p hp
    have h1 := le p hp
    have h2 := Complex.re_le_norm (term (List.ofFn y) p * (term (List.ofFn y) q)⁻¹)
    have h3 : 0 ≤ ∑ i, ((r p i)^2 - 1)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    dsimp only
    linarith
  · simp only [rq, mul_inv_cancel₀ nz, Complex.one_re]
    simp
  · intro p hp h0
    have h1 := le p hp
    have h2 := Complex.re_le_norm (term (List.ofFn y) p * (term (List.ofFn y) q)⁻¹)
    have h3 : 0 ≤ ∑ i, ((r p i)^2 - 1)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    dsimp only at h0
    have h4 : ∑ i, ((r p i)^2 - 1)^2 = 0 := by linarith
    have h5 : (term (List.ofFn y) p * (term (List.ofFn y) q)⁻¹).re =
        ‖term (List.ofFn y) p * (term (List.ofFn y) q)⁻¹‖ := by linarith
    have h6 (i : Fin k) : r p i = 1 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp h4 i (Finset.mem_univ i)
      have := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
      exact (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).mp this
    have h7 := prod_r p
    simp only [h6, Finset.prod_const_one] at h7
    rw [← h7] at h5
    have h8 : term (List.ofFn y) p * (term (List.ofFn y) q)⁻¹ = 1 := by
      have n := Complex.sq_norm (term (List.ofFn y) p * (term (List.ofFn y) q)⁻¹)
      rw [← h7, Complex.normSq_apply, h5] at n
      refine Complex.ext h5 ?_
      rw [Complex.one_im]
      nlinarith
    rw [← div_eq_mul_inv, div_eq_one_iff_eq nz] at h8
    exact h8

/-- For every type there is a polynomial of degree at most max(4, m), unchanged by shifts,
that is nonnegative on the simplex and vanishes there only at this type. -/
theorem peak (q : ZMod m → ℝ) :
    ∃ P : MvPolynomial (ZMod m) ℝ, P.totalDegree ≤ max 4 m ∧
      (∀ p p', sameType p p' → MvPolynomial.eval p P = MvPolynomial.eval p' P) ∧
      (∀ p ∈ simplex m, 0 ≤ MvPolynomial.eval p P) ∧
      ∀ p ∈ simplex m, MvPolynomial.eval p P = 0 ↔ sameType q p := by
  have one (J : Σ k : Fin (m+1), Fin k → ZMod m) :
      ∃ f : (ZMod m → ℝ) → ℝ, isPoly (max 4 m) f ∧ (∀ p p', sameType p p' → f p = f p') ∧
      (∀ p ∈ simplex m, 0 ≤ f p) ∧ f q = 0 ∧
      ∀ p ∈ simplex m, f p = 0 → (∀ j, coef q j = 0 → coef p j = 0) → ∑ i, J.2 i = 0 →
        term (List.ofFn J.2) p = term (List.ofFn J.2) q := by
    by_cases h : ∑ i, J.2 i = 0 ∧ ∀ i, coef q (J.2 i) ≠ 0
    · obtain ⟨f, h1, h2, h3, h4, h5⟩ := peak_term J.2 h.1 q h.2
      exact ⟨f, isPoly_mono (max_le_max le_rfl (Nat.lt_succ_iff.mp J.1.2)) h1, h2, h3, h4,
        fun p hp h0 _ _ => h5 p hp h0⟩
    · refine ⟨fun _ => 0, isPoly_const _ 0, fun _ _ _ => rfl, fun _ _ => le_rfl, rfl, ?_⟩
      intro p _ _ hc hs
      push Not at h
      obtain ⟨i, hi⟩ := h hs
      simp only [term, List.map_ofFn, List.prod_ofFn, Function.comp]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (hc _ hi),
        Finset.prod_eq_zero (Finset.mem_univ i) hi]
  choose f h1 h2 h3 h4 h5 using one
  obtain ⟨P, dP, eP⟩ : isPoly (max 4 m) fun p =>
      ∑ J, f J p + ∑ j with coef q j = 0, ‖coef p j‖^2 :=
    isPoly_add (isPoly_sum _ fun J _ => h1 J)
      (isPoly_sum _ fun j _ => isPoly_mono (by omega) (isPoly_norm j))
  have inv (p p' : ZMod m → ℝ) (h : sameType p p') :
      MvPolynomial.eval p P = MvPolynomial.eval p' P := by
    rw [eP, eP]
    simp only [norm_coef_same h, fun J => h2 J p p' h]
  have n1 (p : ZMod m → ℝ) (hp : p ∈ simplex m) : 0 ≤ ∑ J, f J p :=
    Finset.sum_nonneg fun J _ => h3 J p hp
  have n2 (p : ZMod m → ℝ) : 0 ≤ ∑ j with coef q j = 0, ‖coef p j‖^2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  refine ⟨P, dP, inv, fun p hp => ?_, fun p hp => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [eP]
    exact add_nonneg (n1 p hp) (n2 p)
  · rw [eP] at h
    have a1 : ∑ J, f J p = 0 := by linarith [n1 p hp, n2 p]
    have a2 : ∑ j with coef q j = 0, ‖coef p j‖^2 = 0 := by linarith [n1 p hp, n2 p]
    have b1 := (Finset.sum_eq_zero_iff_of_nonneg (fun J _ => h3 J p hp)).mp a1
    have b2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp a2
    have c (j : ZMod m) (hj : coef q j = 0) : coef p j = 0 := by
      have := b2 j (by simp [hj])
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
    refine sameType_symm (same_of_terms fun J hJ hl => ?_)
    have := h5 ⟨⟨J.length, by omega⟩, J.get⟩ p hp (b1 _ (Finset.mem_univ _)) c
      (by rw [← List.sum_ofFn, List.ofFn_get, hJ])
    simpa using this
  · rw [← inv q p h, eP]
    dsimp only
    rw [Finset.sum_eq_zero fun J _ => h4 J, zero_add]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [(Finset.mem_filter.mp hj).2]
    simp

end LostCycle
