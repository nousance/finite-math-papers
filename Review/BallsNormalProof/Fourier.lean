module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-! # Word counts and the products of standardized bits

Words on the lines S are given by their supports. -/

noncomputable section
namespace BallsNormal
open Finset
open scoped Classical

variable {S : Type} [Fintype S]

/-- The standardized bit. -/
def bit (p : ℝ) (b : Prop) : ℝ := if b then Real.sqrt ((1 - p) / p) else -Real.sqrt (p / (1 - p))

/-- The probability of a word. -/
def lam (p : ℝ) (x : Finset S) : ℝ := ∏ i, if i ∈ x then p else 1 - p

/-- The product of the standardized bits on A. -/
def chi (p : ℝ) (A x : Finset S) : ℝ := ∏ i ∈ A, bit p (i ∈ x)

lemma lam_pos {p : ℝ} (p0 : 0 < p) (p1 : p < 1) (x : Finset S) : 0 < lam p x :=
  prod_pos fun i _ => by split_ifs <;> linarith

lemma lam_ge {η p : ℝ} (η0 : 0 < η) (p0 : η ≤ p) (p1 : p ≤ 1 - η) (x : Finset S) :
    η ^ Fintype.card S ≤ lam p x := by
  unfold lam
  rw [← card_univ, ← prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => η0.le) fun i _ => by split_ifs <;> linarith

lemma lam_le {p : ℝ} (p0 : 0 < p) (p1 : p < 1) (x : Finset S) : lam p x ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => by split_ifs <;> linarith) fun i _ => by split_ifs <;> linarith

/-- The products are complete. -/
lemma complete {p : ℝ} (p0 : 0 < p) (p1 : p < 1) (x y : Finset S) :
    ∑ A : Finset S, chi p A x * chi p A y * lam p y = if x = y then 1 else 0 := by
  have q0 : 0 < 1 - p := by linarith
  have e : ∀ A : Finset S, chi p A x * chi p A y = ∏ i ∈ A, bit p (i ∈ x) * bit p (i ∈ y) := by
    intro A; unfold chi; rw [prod_mul_distrib]
  simp only [e]
  rw [← sum_mul, ← powerset_univ, ← prod_one_add]
  unfold lam
  rw [← prod_mul_distrib]
  have s1 : Real.sqrt ((1 - p) / p) * Real.sqrt ((1 - p) / p) = (1 - p) / p := Real.mul_self_sqrt (by positivity)
  have s2 : Real.sqrt (p / (1 - p)) * Real.sqrt (p / (1 - p)) = p / (1 - p) := Real.mul_self_sqrt (by positivity)
  have s3 : Real.sqrt ((1 - p) / p) * Real.sqrt (p / (1 - p)) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have : (1 - p) / p * (p / (1 - p)) = 1 := by field_simp
    rw [this, Real.sqrt_one]
  have h : ∀ i, (1 + bit p (i ∈ x) * bit p (i ∈ y)) * (if i ∈ y then p else 1 - p) =
      if (i ∈ x ↔ i ∈ y) then 1 else 0 := by
    intro i
    unfold bit
    by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> simp only [hx, hy, ite_true, ite_false, iff_true, iff_false, not_true]
    · rw [s1]; field_simp; ring
    · rw [mul_neg, s3]; simp
    · rw [neg_mul, mul_comm, mul_comm (Real.sqrt _), s3]; simp
    · rw [neg_mul_neg, s2]; field_simp; simp
  rw [prod_congr rfl fun i _ => h i]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ x ↔ i ∈ y) := by
      by_contra hcon; push Not at hcon; exact hxy (Finset.ext hcon)
    exact prod_eq_zero (mem_univ i) (if_neg hi)

/-- The coordinates of a list of cell counts. -/
def coord (p : ℝ) (N : Finset S → ℝ) (A : Finset S) : ℝ := ∑ x, N x * chi p A x

lemma inversion {p : ℝ} (p0 : 0 < p) (p1 : p < 1) (N : Finset S → ℝ) (y : Finset S) :
    N y = lam p y * ∑ A, coord p N A * chi p A y := by
  unfold coord
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  have : ∀ x, ∑ A, lam p y * (N x * chi p A x * chi p A y) = N x * if x = y then 1 else 0 := by
    intro x
    rw [← complete p0 p1 x y, mul_sum]
    exact sum_congr rfl fun A _ => by ring
  simp only [this]
  simp

lemma parseval {p : ℝ} (p0 : 0 < p) (p1 : p < 1) (N : Finset S → ℝ) :
    ∑ x, N x ^ 2 / lam p x = ∑ A, coord p N A ^ 2 := by
  have h : ∀ x, N x ^ 2 / lam p x = ∑ A, coord p N A * (N x * chi p A x) := by
    intro x
    have l0 := (lam_pos p0 p1 x).ne'
    rw [sq, mul_div_assoc]
    nth_rewrite 2 [inversion p0 p1 N x]
    rw [mul_div_assoc, mul_div_cancel₀ _ l0, mul_sum]
    exact sum_congr rfl fun A _ => by ring
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [← mul_sum]; unfold coord; ring

lemma lam_sum (p : ℝ) : ∑ x : Finset S, lam p x = 1 := by
  have : ∀ x : Finset S, lam p x = (∏ i ∈ x, p) * ∏ i ∈ univ \ x, (1 - p) := by
    intro x
    unfold lam
    rw [prod_ite]
    congr 1
    · congr 1; ext; simp
    · congr 1; ext; simp
  simp only [this]
  rw [← powerset_univ, ← prod_add]
  simp

lemma coord_empty (p : ℝ) (N : Finset S → ℝ) : coord p N ∅ = ∑ x, N x := by simp [coord, chi]

lemma bit_bound {η p : ℝ} (η0 : 0 < η) (p0 : η ≤ p) (p1 : p ≤ 1 - η) (b : Prop) : |bit p b| ≤ 1 / η := by
  have key : ∀ a c : ℝ, 0 < a → 0 < c → η ≤ c → a ≤ 1 → Real.sqrt (a / c) ≤ 1 / η := by
    intro a c a0 c0 h1 h2
    have η1 : η ≤ 1 := by linarith
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : a / c ≤ 1 / η := by gcongr
    have : 1 / η ≤ (1 / η) ^ 2 := by
      have : 1 ≤ 1 / η := by rw [one_le_div η0]; exact η1
      nlinarith
    linarith
  unfold bit
  split_ifs
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact key _ _ (by linarith) (by linarith) p0 (by linarith)
  · rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact key _ _ (by linarith) (by linarith) (by linarith) (by linarith)

lemma chi_bound {η p : ℝ} (η0 : 0 < η) (p0 : η ≤ p) (p1 : p ≤ 1 - η) (A x : Finset S) :
    |chi p A x| ≤ (1 / η) ^ Fintype.card S := by
  have h1 : 1 ≤ 1 / η := by rw [one_le_div η0]; linarith
  unfold chi
  rw [abs_prod]
  calc _ ≤ ∏ _i ∈ A, 1 / η := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => bit_bound η0 p0 p1 _
    _ = (1 / η) ^ #A := by rw [prod_const]
    _ ≤ _ := pow_le_pow_right₀ h1 (card_le_univ A)

/-! ## The slice of prescribed weights -/

/-- The free cells, and at the same time the free products: sets with at least two lines. -/
abbrev Free (S : Type) := {A : Finset S // 2 ≤ #A}

lemma split_cells (f : Finset S → ℝ) : ∑ x, f x = f ∅ + ∑ i, f {i} + ∑ A : Free S, f A := by
  have h1 : ∑ A : Free S, f A = ∑ x with 2 ≤ #x, f x :=
    (Finset.sum_subtype (univ.filter fun x : Finset S => 2 ≤ #x) (by simp) f).symm
  have h2 : (univ.filter fun x : Finset S => ¬ 2 ≤ #x) = insert ∅ (univ.image fun i : S => ({i} : Finset S)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image]
    constructor
    · intro h
      have : #x = 0 ∨ #x = 1 := by omega
      rcases this with h | h
      · exact Or.inl (card_eq_zero.1 h)
      · obtain ⟨a, ha⟩ := card_eq_one.1 h; exact Or.inr ⟨a, ha.symm⟩
    · rintro (rfl | ⟨a, rfl⟩) <;> simp
  rw [← sum_filter_add_sum_filter_not univ (fun x : Finset S => 2 ≤ #x) f, h1, h2, sum_insert (by simp),
    sum_image (fun a _ b _ h => singleton_injective h)]
  ring

/-- The number of singletons {i}. -/
def single (w : S → ℝ) (t : Free S → ℝ) (i : S) : ℝ := w i - ∑ A : Free S, if i ∈ A.1 then t A else 0

/-- All cell counts from the free ones, the number k of places and the weights w. -/
def full (k : ℝ) (w : S → ℝ) (t : Free S → ℝ) (x : Finset S) : ℝ :=
  if h : 2 ≤ #x then t ⟨x, h⟩ else if x = ∅ then k - ∑ i, single w t i - ∑ A, t A else ∑ i ∈ x, single w t i

lemma full_empty (k : ℝ) (w : S → ℝ) (t : Free S → ℝ) :
    full k w t ∅ = k - ∑ i, single w t i - ∑ A, t A := by simp [full]

lemma full_single (k : ℝ) (w : S → ℝ) (t : Free S → ℝ) (i : S) : full k w t {i} = single w t i := by simp [full]

lemma full_free (k : ℝ) (w : S → ℝ) (t : Free S → ℝ) (A : Free S) : full k w t A = t A := by simp [full, A.2]

lemma full_sum (k : ℝ) (w : S → ℝ) (t : Free S → ℝ) : ∑ x, full k w t x = k := by
  rw [split_cells, full_empty]
  simp only [full_single, full_free]; ring

lemma full_line (k : ℝ) (w : S → ℝ) (t : Free S → ℝ) (i : S) :
    ∑ x, (if i ∈ x then full k w t x else 0) = w i := by
  rw [split_cells]
  simp only [full_single, full_free, mem_singleton]
  simp [single]

lemma full_unique {k : ℝ} {w : S → ℝ} {N : Finset S → ℝ} (h1 : ∑ x, N x = k)
    (h2 : ∀ i, ∑ x, (if i ∈ x then N x else 0) = w i) : full k w (fun A => N A) = N := by
  have hs : ∀ i, single w (fun A => N A) i = N {i} := by
    intro i
    have := h2 i
    rw [split_cells] at this
    simp only [mem_singleton] at this
    simp at this
    simp only [single]
    linarith
  funext x
  unfold full
  split_ifs with h h'
  · rfl
  · subst h'
    rw [split_cells] at h1
    simp only [hs]; linarith
  · have : #x = 1 := by
      have : #x ≠ 0 := by rw [Ne, card_eq_zero]; exact h'
      omega
    obtain ⟨a, rfl⟩ := card_eq_one.1 this
    simp [hs]

lemma single_add (w w' : S → ℝ) (t t' : Free S → ℝ) (i : S) :
    single (w + w') (t + t') i = single w t i + single w' t' i := by
  simp only [single, Pi.add_apply]
  have : ∀ A : Free S, (if i ∈ A.1 then t A + t' A else 0) = (if i ∈ A.1 then t A else 0) + if i ∈ A.1 then t' A else 0 := by
    intro A; split_ifs <;> simp
  simp only [this, sum_add_distrib]; ring

lemma full_add (k k' : ℝ) (w w' : S → ℝ) (t t' : Free S → ℝ) (x : Finset S) :
    full (k + k') (w + w') (t + t') x = full k w t x + full k' w' t' x := by
  unfold full
  split_ifs
  · rfl
  · simp only [single_add, sum_add_distrib, Pi.add_apply]; ring
  · simp only [single_add, sum_add_distrib]

lemma full_smul (c : ℝ) (t : Free S → ℝ) (x : Finset S) : full 0 0 (c • t) x = c * full 0 0 t x := by
  have h : ∀ i, single 0 (c • t) i = c * single 0 t i := by
    intro i
    simp only [single, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, zero_sub, mul_neg, mul_sum, mul_ite, mul_zero]
  unfold full
  split_ifs
  · rfl
  · simp only [h, ← mul_sum, Pi.smul_apply, smul_eq_mul]; ring
  · simp only [h, ← mul_sum]

lemma full_bound (t : Free S → ℝ) {τ : ℝ} (h : ∀ A, |t A| ≤ τ) (τ0 : 0 ≤ τ) (x : Finset S) :
    |full 0 0 t x| ≤ (Fintype.card S + 1) * 2 ^ Fintype.card S * τ := by
  have cF : (Fintype.card (Free S) : ℝ) ≤ 2 ^ Fintype.card S := by
    have := Fintype.card_subtype_le (fun A : Finset S => 2 ≤ #A)
    rw [Fintype.card_finset] at this; exact_mod_cast this
  have p2 : (1 : ℝ) ≤ 2 ^ Fintype.card S := one_le_pow₀ one_le_two
  have hs : ∀ i, |single 0 t i| ≤ 2 ^ Fintype.card S * τ := by
    intro i
    simp only [single, Pi.zero_apply, zero_sub, abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _A : Free S, τ := sum_le_sum fun A _ => by split_ifs; exacts [h A, by simpa using τ0]
      _ = Fintype.card (Free S) * τ := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have ht : |∑ A, t A| ≤ 2 ^ Fintype.card S * τ := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _A : Free S, τ := sum_le_sum fun A _ => h A
      _ = Fintype.card (Free S) * τ := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have hx : ∀ x : Finset S, |∑ i ∈ x, single 0 t i| ≤ Fintype.card S * (2 ^ Fintype.card S * τ) := by
    intro x
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i ∈ x, 2 ^ Fintype.card S * τ := sum_le_sum fun i _ => hs i
      _ = #x * (2 ^ Fintype.card S * τ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr; exact card_le_univ x
  have e : ((Fintype.card S : ℝ) + 1) * 2 ^ Fintype.card S * τ =
      Fintype.card S * (2 ^ Fintype.card S * τ) + 2 ^ Fintype.card S * τ := by ring
  have z1 : (0 : ℝ) ≤ Fintype.card S * (2 ^ Fintype.card S * τ) := by positivity
  have z2 : (0 : ℝ) ≤ 2 ^ Fintype.card S * τ := by positivity
  rw [e]
  unfold full
  split_ifs with h1 h2
  · refine (h _).trans ?_
    nlinarith
  · rw [zero_sub]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    exact add_le_add (hx univ) ht
  · exact (hx x).trans (by linarith)

lemma coord_single {p : ℝ} (N : Finset S → ℝ) (i : S) : coord p N {i} =
    (∑ x, if i ∈ x then N x else 0) * bit p True + (∑ x, N x - ∑ x, if i ∈ x then N x else 0) * bit p False := by
  unfold coord chi
  simp only [prod_singleton]
  rw [← sum_sub_distrib, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : i ∈ x <;> simp [h]

end BallsNormal
