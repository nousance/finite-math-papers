module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Choose.Basic

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Sum of absolute coefficients, and division by linear factors -/

noncomputable section
open Finset
open scoped Classical
namespace ChangingBlocks

variable {ι : Type*} [Fintype ι]

/-! ## The norm -/

/-- Sum of the absolute values of the coefficients. -/
def nrm (f : MvPolynomial ι ℝ) : ℝ := ∑ m ∈ f.support, |f.coeff m|

theorem nrm_nonneg (f : MvPolynomial ι ℝ) : 0 ≤ nrm f := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem nrm_eq {f : MvPolynomial ι ℝ} {S : Finset (ι →₀ ℕ)} (h : f.support ⊆ S) :
    nrm f = ∑ m ∈ S, |f.coeff m| :=
  Finset.sum_subset h fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm, abs_zero]

theorem nrm_zero : nrm (0 : MvPolynomial ι ℝ) = 0 := by simp [nrm]

theorem nrm_add (f g : MvPolynomial ι ℝ) : nrm (f+g) ≤ nrm f + nrm g := by
  rw [nrm_eq (MvPolynomial.support_add (p := f) (q := g)),
    nrm_eq (Finset.subset_union_left (s₁ := f.support) (s₂ := g.support)),
    nrm_eq (Finset.subset_union_right (s₁ := f.support) (s₂ := g.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by exact abs_add_le (f.coeff m) (g.coeff m)

theorem nrm_sum {α : Type*} (s : Finset α) (f : α → MvPolynomial ι ℝ) :
    nrm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, nrm (f a) := by
  induction s using Finset.induction_on with
  | empty => simp [nrm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nrm_add _ _).trans (by linarith)

theorem nrm_monomial (m : ι →₀ ℕ) (c : ℝ) : nrm (MvPolynomial.monomial m c) = |c| := by
  rw [nrm_eq (S := {m}) MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, ite_eq_left rfl]

theorem nrm_mul (f g : MvPolynomial ι ℝ) : nrm (f*g) ≤ nrm f * nrm g := by
  have e : f * g = ∑ a ∈ f.support, ∑ c ∈ g.support,
      MvPolynomial.monomial (a+c) (f.coeff a * g.coeff c) := by
    conv_lhs => rw [f.as_sum, g.as_sum, Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul_monomial]
  rw [e]
  refine (nrm_sum _ _).trans ?_
  unfold nrm
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (nrm_sum _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [nrm_monomial, abs_mul]

theorem nrm_one : nrm (1 : MvPolynomial ι ℝ) = 1 := by
  have := nrm_monomial (ι := ι) 0 1
  simpa using this

theorem nrm_neg (f : MvPolynomial ι ℝ) : nrm (-f) = nrm f := by
  unfold nrm; rw [MvPolynomial.support_neg]; simp

theorem nrm_prod {α : Type*} (s : Finset α) (f : α → MvPolynomial ι ℝ) :
    nrm (∏ a ∈ s, f a) ≤ ∏ a ∈ s, nrm (f a) := by
  induction s using Finset.induction_on with
  | empty => simp [nrm_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (nrm_mul _ _).trans (mul_le_mul_of_nonneg_left ih (nrm_nonneg _))

/-- The linear form with coefficients p. -/
def linear (p : ι → ℝ) : MvPolynomial ι ℝ := ∑ i, MvPolynomial.C (p i) * MvPolynomial.X i

theorem nrm_linear (p : ι → ℝ) : nrm (linear p) ≤ ∑ i, |p i| := by
  refine (nrm_sum _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [MvPolynomial.C_mul_X_eq_monomial, nrm_monomial]

theorem linear_sub (p q : ι → ℝ) : linear p - linear q = linear fun i => p i - q i := by
  unfold linear
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [MvPolynomial.C_sub, sub_mul]

/-! ## Complete homogeneous sums -/

section
variable {A : Type*} [CommRing A]

/-- Sum of all monomials of degree d in the entries of the list. -/
def full : List A → ℕ → A
  | [], d => if d = 0 then 1 else 0
  | a :: l, d => ∑ i ∈ range (d+1), a ^ i * full l (d-i)

theorem full_zero (l : List A) : full l 0 = 1 := by
  induction l with
  | nil => simp [full]
  | cons a l ih => simp [full, ih]

theorem full_succ (a : A) (l : List A) (d : ℕ) :
    full (a::l) (d+1) = a * full (a::l) d + full l (d+1) := by
  simp only [full]
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, one_mul, Nat.sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.add_sub_add_right, pow_succ]; ring

theorem full_single (x : A) (d : ℕ) : full [x] d = x ^ d := by
  induction d with
  | zero => rw [full_zero, pow_zero]
  | succ d ih => rw [full_succ, ih]; simp [full, pow_succ, mul_comm]

theorem full_sub (x a : A) (l : List A) (d : ℕ) :
    full (x::l) (d+1) - full (a::l) (d+1) = (x-a) * full (x::a::l) d := by
  induction d with
  | zero => simp only [full_succ, full_zero]; ring
  | succ d ih =>
    rw [full_succ x (a::l), mul_add, mul_left_comm, ← ih, full_succ x l (d+1), full_succ a l (d+1)]
    ring

/-- The first j points, the last one first. -/
def pts (a : ℕ → A) : ℕ → List A
  | 0 => []
  | j+1 => a j :: pts a j

theorem pts_length (a : ℕ → A) (j : ℕ) : (pts a j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [pts, ih]

theorem mem_pts {a : ℕ → A} {j : ℕ} {y : A} (h : y ∈ pts a j) : ∃ t, y = a t := by
  induction j with
  | zero => simp [pts] at h
  | succ j ih =>
    rcases List.mem_cons.mp h with h | h
    · exact ⟨j, h⟩
    · exact ih h

/-- Division of a power by the products of the factors x - a. -/
theorem divide (x : A) (a : ℕ → A) (n : ℕ) : ∀ j ≤ n, x ^ n =
    ∑ i ∈ range j, full (pts a (i+1)) (n-i) * ∏ t ∈ range i, (x - a t) +
      full (x :: pts a j) (n-j) * ∏ t ∈ range j, (x - a t) := by
  intro j
  induction j with
  | zero => intro _; simp [pts, full_single]
  | succ j ih =>
    intro hj
    rw [ih (by omega), Finset.sum_range_succ, Finset.prod_range_succ, add_assoc]
    congr 1
    obtain ⟨d, hd⟩ : ∃ d, n - j = d+1 := ⟨n-j-1, by omega⟩
    have := full_sub x (a j) (pts a j) d
    rw [show n - (j+1) = d by omega, hd]
    simp only [pts]
    rw [sub_eq_iff_eq_add.mp this]
    ring

end

theorem nrm_full {l : List (MvPolynomial ι ℝ)} (hl : ∀ a ∈ l, nrm a ≤ 1) (d : ℕ) :
    nrm (full l d) ≤ (Nat.multichoose l.length d : ℝ) := by
  induction l generalizing d with
  | nil =>
    cases d with
    | zero => rw [full_zero, nrm_one]; simp
    | succ d => simp [full, nrm_zero]
  | cons a l ih =>
    have ih := ih fun c hc => hl c (List.mem_cons_of_mem _ hc)
    induction d with
    | zero => rw [full_zero, nrm_one]; simp
    | succ d id =>
      rw [full_succ, List.length_cons, Nat.multichoose_succ_succ]
      push_cast
      have h1 := (nrm_mul a (full (a::l) d)).trans
        (mul_le_of_le_one_left (nrm_nonneg _) (hl a List.mem_cons_self))
      have h2 := nrm_add (a * full (a::l) d) (full l (d+1))
      have h3 := ih (d+1)
      rw [List.length_cons] at id
      linarith

/-- The same number as a binomial coefficient. -/
theorem multichoose_choose {j n : ℕ} (h : j ≤ n) : Nat.multichoose (j+1) (n-j) = n.choose j := by
  rw [Nat.multichoose_eq, show j+1+(n-j)-1 = n by omega, Nat.choose_symm h]

end ChangingBlocks
