module

public import FiniteMath.LostCycle.Average
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Short products of Fourier coefficients determine the type

A shift multiplies the Fourier coefficient z_j by the j-th power of a root of unity. So the
product of z_j over a list of indices with sum zero modulo m does not change. Every such list
splits into lists of length at most m with sum zero, and these products determine the type.
-/

noncomputable section
open Finset
open scoped Classical
namespace LostCycle

variable {m : ℕ} [NeZero m]
set_option linter.unusedSectionVars false

/-- A primitive m-th root of unity. -/
theorem root_primitive (m : ℕ) [NeZero m] :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / m)) m :=
  Complex.isPrimitiveRoot_exp m (NeZero.ne m)

/-- The character a ↦ e^(2πia/m) of the integers modulo m. It is the same function as
Mathlib's `ZMod.stdAddChar`. That one is not used because its file imports inner product
spaces, and then the integral in the reviewed definition of `report` is read differently. -/
def turn : AddChar (ZMod m) ℂ where
  toFun a := Complex.exp (2 * Real.pi * Complex.I / m) ^ a.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    rw [← pow_add, ZMod.val_add]
    conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) m, pow_add, pow_mul,
      (root_primitive m).pow_eq_one, one_pow, mul_one]

theorem norm_turn (a : ZMod m) : ‖turn a‖ = 1 := by
  change ‖Complex.exp (2 * Real.pi * Complex.I / m) ^ a.val‖ = 1
  rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one (root_primitive m).pow_eq_one (NeZero.ne m),
    one_pow]

theorem turn_ne_one {a : ZMod m} (ha : a ≠ 0) : turn a ≠ 1 := by
  intro h
  have d := (root_primitive m).dvd_of_pow_eq_one a.val h
  exact ha ((ZMod.val_eq_zero a).mp (Nat.eq_zero_of_dvd_of_lt d (ZMod.val_lt a)))

/-- The powers of a root of unity other than 1 cancel. -/
theorem sum_turn (b : ZMod m) : ∑ x : ZMod m, turn (x * b) = if b = 0 then (m : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · have e : ∑ x : ZMod m, turn (x * b) = turn b * ∑ x : ZMod m, turn (x * b) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight 1)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← AddChar.map_add_eq_mul, Equiv.coe_addRight]
      congr 1
      ring
    have z : (turn b - 1) * ∑ x : ZMod m, turn (x * b) = 0 := by linear_combination -e
    exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr (turn_ne_one h))

/-- The Fourier coefficient z_j of a vector of slot probabilities. -/
def coef (p : ZMod m → ℝ) (j : ZMod m) : ℂ := ∑ k, turn (j * k) * (p k : ℂ)

/-- The product of the Fourier coefficients with indices in a list. -/
def term (J : List (ZMod m)) (p : ZMod m → ℝ) : ℂ := (J.map (coef p)).prod

theorem term_append (A B : List (ZMod m)) (p : ZMod m → ℝ) :
    term (A ++ B) p = term A p * term B p := by
  simp [term]

theorem coef_shift (p : ZMod m → ℝ) (a j : ZMod m) :
    coef (fun i => p (i + a)) j = turn (-(j * a)) * coef p j := by
  unfold coef
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight a) (fun k => _ * (_ * (p k : ℂ)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← AddChar.map_add_eq_mul, Equiv.coe_addRight]
  congr 2
  ring

theorem term_shift (J : List (ZMod m)) (p : ZMod m → ℝ) (a : ZMod m) :
    term J (fun i => p (i + a)) = turn (-(J.sum * a)) * term J p := by
  induction J with
  | nil => simp [term]
  | cons j J ih =>
    have e (q : ZMod m → ℝ) : term (j :: J) q = coef q j * term J q := by simp [term]
    rw [e, e, ih, coef_shift, List.sum_cons, add_mul, neg_add, AddChar.map_add_eq_mul]
    ring

/-- Lists with sum zero give products that do not change under shifts. -/
theorem term_same {J : List (ZMod m)} (hJ : J.sum = 0) {p q : ZMod m → ℝ} (h : sameType p q) :
    term J p = term J q := by
  obtain ⟨a, ha⟩ := h
  rw [← funext ha, term_shift, hJ]
  simp

theorem norm_coef_same {p q : ZMod m → ℝ} (h : sameType p q) (j : ZMod m) :
    ‖coef p j‖ = ‖coef q j‖ := by
  obtain ⟨a, ha⟩ := h
  rw [← funext ha, coef_shift, norm_mul, norm_turn, one_mul]

theorem norm_coef_le {p : ZMod m → ℝ} (hp : p ∈ simplex m) (j : ZMod m) : ‖coef p j‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  rw [← hp.2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [norm_mul, norm_turn, one_mul, Complex.norm_real, Real.norm_of_nonneg (hp.1 k)]

/-- Fourier inversion. -/
theorem inversion (p : ZMod m → ℝ) (i : ZMod m) :
    (p i : ℂ) = 1 / m * ∑ j, turn (-(j * i)) * coef p j := by
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have e : ∑ j, turn (-(j * i)) * coef p j = m * (p i : ℂ) := by
    unfold coef
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have t (k : ZMod m) : ∑ j, turn (-(j * i)) * (turn (j * k) * (p k : ℂ)) =
        if k = i then m * (p k : ℂ) else 0 := by
      have h := sum_turn (k - i)
      simp only [← mul_assoc, ← AddChar.map_add_eq_mul]
      rw [← Finset.sum_mul]
      have r (j : ZMod m) : -(j * i) + j * k = j * (k - i) := by ring
      simp only [r, h, sub_eq_zero]
      split_ifs <;> simp
    simp [t]
  rw [e]
  field_simp

/-- A long list with sum zero contains a short piece with sum zero: two of the first m+1
partial sums agree. -/
theorem short_piece (L : List (ZMod m)) (hl : m < L.length) :
    ∃ A B C, L = A ++ B ++ C ∧ B.sum = 0 ∧ 0 < B.length ∧ B.length ≤ m := by
  obtain ⟨i, j, hij, e⟩ : ∃ i j : Fin (m+1), i < j ∧ (L.take i).sum = (L.take j).sum := by
    obtain ⟨i, j, hij, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (m+1) => (L.take i).sum) (by simp [ZMod.card])
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, e⟩
    · exact ⟨j, i, h, e.symm⟩
  have hij' : (i : ℕ) < j := hij
  have hj : (j : ℕ) ≤ m := by omega
  have s : L.take j = L.take i ++ (L.take j).drop i := by
    conv_lhs => rw [← List.take_append_drop i (L.take j)]
    rw [List.take_take, min_eq_left hij'.le]
  refine ⟨L.take i, (L.take j).drop i, L.drop j, ?_, ?_, ?_, ?_⟩
  · rw [← s, List.take_append_drop]
  · rw [s, List.sum_append] at e
    exact left_eq_add.mp e
  · rw [List.length_drop, List.length_take]
    omega
  · rw [List.length_drop, List.length_take]
    omega

/-- Agreement on short lists with sum zero gives agreement on all lists with sum zero. -/
theorem terms_all {p q : ZMod m → ℝ}
    (h : ∀ J : List (ZMod m), J.sum = 0 → J.length ≤ m → term J p = term J q) :
    ∀ (k : ℕ) (J : List (ZMod m)), J.length = k → J.sum = 0 → term J p = term J q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro J hk hJ
    by_cases hl : J.length ≤ m
    · exact h J hJ hl
    · obtain ⟨A, B, C, rfl, hB, h0, h1⟩ := short_piece J (not_le.mp hl)
      have hAC : (A ++ C).sum = 0 := by
        simpa [hB] using hJ
      have e := ih (A ++ C).length (by simp at hk ⊢; omega) (A ++ C) rfl hAC
      rw [term_append, term_append] at e
      simp only [term_append]
      rw [h B hB h1]
      linear_combination term B q * e

/-- The sum over all shifts of a polynomial in the Fourier coefficients only depends on the
products with index sum zero. -/
theorem sum_shifts {p q : ZMod m → ℝ}
    (h : ∀ J : List (ZMod m), J.sum = 0 → term J p = term J q) (P : MvPolynomial (ZMod m) ℂ) :
    ∑ a, MvPolynomial.eval (coef fun i => p (i + a)) P =
    ∑ a, MvPolynomial.eval (coef fun i => q (i + a)) P := by
  simp only [MvPolynomial.eval_eq']
  rw [Finset.sum_comm, Finset.sum_comm (s := univ) (t := P.support)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  let J := (Finsupp.toMultiset d).toList
  have e (z : ZMod m → ℂ) : ∏ i, z i ^ d i = (J.map z).prod := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList, Finsupp.toMultiset_map,
      Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index (by simp) (by simp [pow_add]),
      Finsupp.prod_fintype _ _ (by simp)]
  have t (r : ZMod m → ℝ) : ∑ a, ∏ i, coef (fun i => r (i + a)) i ^ d i =
      (∑ a, turn (-(J.sum * a))) * term J r := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [e, ← term_shift]
    rfl
  rw [t, t]
  by_cases hJ : J.sum = 0
  · rw [h J hJ]
  · have z := sum_turn (-J.sum)
    rw [ite_eq_right (neg_ne_zero.mpr hJ)] at z
    have z' : ∑ a : ZMod m, (turn (-(J.sum * a)) : ℂ) = 0 := by
      rw [← z]
      exact Finset.sum_congr rfl fun a _ => by congr 1; ring
    rw [z', zero_mul, zero_mul]

/-- Two vectors are the same type when the products of at most m Fourier coefficients with
index sum zero agree. -/
theorem same_of_terms {p q : ZMod m → ℝ}
    (h : ∀ J : List (ZMod m), J.sum = 0 → J.length ≤ m → term J p = term J q) :
    sameType p q := by
  -- a polynomial that vanishes exactly at the shifts of q
  let P : MvPolynomial (ZMod m) ℂ := ∏ a : ZMod m, ∑ i,
    (MvPolynomial.C (1 / (m : ℂ)) * ∑ j, MvPolynomial.C (turn (-(j * (i + a)))) *
      MvPolynomial.X j - MvPolynomial.C (q i : ℂ))^2
  have vP (r : ZMod m → ℝ) : MvPolynomial.eval (coef r) P =
      ((∏ a : ZMod m, ∑ i, (r (i + a) - q i)^2 : ℝ) : ℂ) := by
    simp only [P, map_prod, map_sum, map_pow, map_sub, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, ← inversion]
    push_cast
    rfl
  have s := sum_shifts (fun J hJ => terms_all h _ J rfl hJ) P
  simp only [vP] at s
  have z : ∀ a : ZMod m, ∏ b : ZMod m, ∑ i, (q (i + b + a) - q i)^2 = 0 := by
    intro a
    refine Finset.prod_eq_zero (Finset.mem_univ (-a)) ?_
    simp
  simp only [z] at s
  have s' : ∑ a : ZMod m, ∏ b : ZMod m, ∑ i, (p (i + b + a) - q i)^2 = 0 := by
    have : ((∑ a : ZMod m, ∏ b : ZMod m, ∑ i, (p (i + b + a) - q i)^2 : ℝ) : ℂ) = 0 := by
      push_cast at s ⊢
      simpa using s
    exact_mod_cast this
  have s0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.prod_nonneg fun b _ =>
    Finset.sum_nonneg fun i _ => sq_nonneg _)).mp s' 0 (Finset.mem_univ 0)
  obtain ⟨b, _, hb⟩ := Finset.prod_eq_zero_iff.mp s0
  refine ⟨b, fun i => ?_⟩
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hb i (Finset.mem_univ i)
  have := pow_eq_zero_iff two_ne_zero |>.mp this
  rw [add_zero] at this
  exact sub_eq_zero.mp this

end LostCycle
