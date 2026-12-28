module

public import Review.ExpansionProof.MarkedDefs

@[expose] public section

/-!
# Formal series for the transition polynomial

The coefficient of each power of `z` is a polynomial in `X`. All
operations below are finite at a given degree. For a series without
constant term the exponential at degree `n` stabilizes after power `n`.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Marked.Series

open Finset Polynomial
open scoped Classical

/-- Polynomial coefficients indexed by the exponent of `z`. -/
abbrev ZSeries := ℕ → ℝ[X]

/-- The Cauchy product in the defect variable. -/
def multiply (F G : ZSeries) : ZSeries :=
  fun n => ∑ i ∈ range (n+1), F i * G (n-i)

def unit : ZSeries := fun n => if n = 0 then 1 else 0

/-- The single term `p z`. -/
def linear (p : ℝ[X]) : ZSeries := fun n => if n = 1 then p else 0

def power (F : ZSeries) : ℕ → ZSeries
  | 0 => unit
  | r+1 => multiply F (power F r)

/-- Formal exponential, restricted to series with vanishing constant term. -/
def exponential (F : ZSeries) (_h : F 0 = 0) : ZSeries :=
  fun n => ∑ r ∈ range (n+1), C ((r.factorial : ℝ)⁻¹) * power F r n

theorem multiply_from (F G : ZSeries) (b : ℕ) (h : ∀ i < b, F i = 0) (n : ℕ) :
    multiply F G n = ∑ i ∈ Icc b n, F i * G (n-i) := by
  symm
  apply sum_subset
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)
  · intro i hi hb
    rw [mem_range] at hi
    rw [mem_Icc] at hb
    rw [h i (by omega),zero_mul]

theorem power_vanish {F : ZSeries} (h : F 0 = 0) {r n : ℕ} (hr : n < r) :
    power F r n = 0 := by
  induction r generalizing n with
  | zero => omega
  | succ r ih =>
    rw [power,multiply_from F _ 1 (by simpa)]
    apply sum_eq_zero
    intro i hi
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hi
    rw [ih (by omega),mul_zero]

/-- The same coefficient results from any sufficiently long Taylor polynomial. -/
theorem exponential_stable (F : ZSeries) (h : F 0 = 0) {n r : ℕ} (hr : n ≤ r) :
    exponential F h n = ∑ i ∈ range (r+1), C ((i.factorial : ℝ)⁻¹) * power F i n := by
  apply sum_subset (range_mono (Nat.succ_le_succ hr))
  intro i _ hi
  rw [mem_range] at hi
  rw [power_vanish h (by omega),mul_zero]

theorem multiply_unit (F : ZSeries) : multiply F unit = F := by
  funext n
  rw [multiply,sum_eq_single_of_mem n (mem_range.mpr (by omega))]
  · simp [unit]
  · intro i hi hn
    rw [mem_range] at hi
    simp [unit,show n-i ≠ 0 by omega]

theorem unit_multiply (F : ZSeries) : multiply unit F = F := by
  funext n
  rw [multiply,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp [unit]
  · intro i _ hn
    simp [unit,hn]

theorem multiply_sub (F G H : ZSeries) :
    multiply F (G-H) = multiply F G - multiply F H := by
  funext n
  simp only [multiply,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem sub_multiply (F G H : ZSeries) :
    multiply (F-G) H = multiply F H - multiply G H := by
  funext n
  simp only [multiply,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem linear_multiply_zero (p : ℝ[X]) (F : ZSeries) : multiply (linear p) F 0 = 0 := by
  simp [multiply,linear]

theorem linear_multiply_succ (p : ℝ[X]) (F : ZSeries) (n : ℕ) :
    multiply (linear p) F (n+1) = p * F n := by
  rw [multiply,sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
  · simp [linear]
  · intro i _ hi
    simp [linear,hi]

theorem power_linear (p : ℝ[X]) (r n : ℕ) :
    power (linear p) r n = if n = r then p ^ r else 0 := by
  induction r generalizing n with
  | zero => simp [power,unit]
  | succ r ih =>
    cases n with
    | zero => simp [power,linear_multiply_zero]
    | succ n => simp [power,linear_multiply_succ,ih,pow_succ',mul_ite]

/-- The series `exp(p z)`. -/
def expLinear (p : ℝ[X]) : ZSeries := exponential (linear p) (by simp [linear])

theorem expLinear_apply (p : ℝ[X]) (n : ℕ) :
    expLinear p n = C ((n.factorial : ℝ)⁻¹) * p ^ n := by
  rw [expLinear,exponential,sum_eq_single_of_mem n (mem_range.mpr (by omega))]
  · simp [power_linear]
  · intro i _ hi
    simp [power_linear,hi.symm]

private theorem inv_factorial_pair {n i : ℕ} (h : i ≤ n) :
    (i.factorial : ℝ)⁻¹ * ((n-i).factorial : ℝ)⁻¹ =
      (n.factorial : ℝ)⁻¹ * (n.choose i : ℝ) := by
  rw [Nat.cast_choose ℝ h]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [← mul_div_assoc,inv_mul_cancel₀ hn,one_div,mul_inv]

/-- The binomial theorem in each degree of the Cauchy product. -/
theorem expLinear_add (p q : ℝ[X]) :
    multiply (expLinear p) (expLinear q) = expLinear (p+q) := by
  funext n
  rw [multiply,expLinear_apply,add_pow,mul_sum]
  apply sum_congr rfl
  intro i hi
  have h := inv_factorial_pair (Nat.le_of_lt_succ (mem_range.mp hi))
  have he := congrArg (C : ℝ →+* ℝ[X]) h
  rw [map_mul,map_mul,map_natCast] at he
  rw [expLinear_apply,expLinear_apply]
  calc
    _ = (C ((i.factorial : ℝ)⁻¹) * C (((n-i).factorial : ℝ)⁻¹)) *
        (p ^ i * q ^ (n-i)) := by ring
    _ = _ := by rw [he]; ring

/-- Remove the absent constant term and divide the shifted coefficients by two. -/
def divTwoZ (F : ZSeries) : ZSeries := fun n => C (1/2 : ℝ) * F (n+1)

theorem multiply_divTwoZ (F : ZSeries) (h : F 0 = 0) :
    multiply (linear (C 2)) (divTwoZ F) = F := by
  funext n
  cases n with
  | zero => rw [linear_multiply_zero,h]
  | succ n =>
    rw [linear_multiply_succ,divTwoZ,← mul_assoc,← map_mul]
    norm_num

end FiniteMath.Boundary.Expansion.Marked.Series
end
