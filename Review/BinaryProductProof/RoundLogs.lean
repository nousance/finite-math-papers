module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! # Rational bounds for six logarithms

`log (a/b) = -log (1 - x)` with `x = 1 - b/a`, and Mathlib bounds the remainder of the series
`∑ x^(i+1)/(i+1)`. The kernel evaluates the partial sums as rational numbers. -/

namespace SignProjection.Round

/-- `∑_{i<n} x^(i+1)/(i+1)`. -/
def ser (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => ser x n + x^(n+1)/(n+1)

theorem ser_cast (x : ℚ) (n : ℕ) :
    ((ser x n : ℚ) : ℝ) = ∑ i ∈ Finset.range n, (x : ℝ)^(i+1)/(i+1) := by
  induction n with
  | zero => simp [ser]
  | succ n ih => rw [ser, Finset.sum_range_succ, ← ih]; push_cast; ring

theorem log_between {x lo hi : ℚ} (n : ℕ) (h0 : 0 ≤ x) (h1 : x < 1)
    (hlo : lo ≤ ser x n - x^(n+1)/(1-x)) (hhi : ser x n + x^(n+1)/(1-x) ≤ hi) :
    (lo : ℝ) ≤ -Real.log (1 - x) ∧ -Real.log (1 - x) ≤ hi := by
  have h0' : (0 : ℝ) ≤ x := by exact_mod_cast h0
  have h1' : (x : ℝ) < 1 := by exact_mod_cast h1
  have key := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_nonneg h0']; exact h1') n
  rw [abs_of_nonneg h0', ← ser_cast, abs_le] at key
  have a : ((lo : ℚ) : ℝ) ≤ ((ser x n - x^(n+1)/(1-x) : ℚ) : ℝ) := by exact_mod_cast hlo
  have b : ((ser x n + x^(n+1)/(1-x) : ℚ) : ℝ) ≤ ((hi : ℚ) : ℝ) := by exact_mod_cast hhi
  push_cast at a b
  constructor <;> linarith [key.1, key.2]

/-- Lower and upper bound for `log (85/84)`. -/
def loA6 : ℚ := 1183445764700283951523172781725560467822881072914136077 / 10^56

def hiA6 : ℚ := 1183445764700283951523172781725560467822881072914136078 / 10^56

theorem serA6 : loA6 ≤ ser (1/85) 30 - (1/85)^(30+1)/(1-1/85) ∧
    ser (1/85) 30 + (1/85)^(30+1)/(1-1/85) ≤ hiA6 := by
  decide +kernel

theorem logA6 : (1183445764700283951523172781725560467822881072914136077 / 10^56 : ℝ) ≤ Real.log (85/84) ∧ Real.log (85/84) ≤ 1183445764700283951523172781725560467822881072914136078 / 10^56 := by
  have h := log_between (x := 1/85) 30 (by norm_num) (by norm_num) serA6.1 serA6.2
  have e : (1 : ℝ) - ((1/85 : ℚ) : ℝ) = ((85 : ℝ)/84)⁻¹ := by norm_num
  rw [e, Real.log_inv, neg_neg] at h
  simp only [loA6, hiA6] at h
  push_cast at h
  exact h

/-- Lower and upper bound for `log (10/3)`. -/
def loB6 : ℚ := 120397280432593599262274621776159319263474329025600105934 / 10^56

def hiB6 : ℚ := 120397280432593599262274621776208141175500462692416860799 / 10^56

theorem serB6 : loB6 ≤ ser (7/10) 200 - (7/10)^(200+1)/(1-7/10) ∧
    ser (7/10) 200 + (7/10)^(200+1)/(1-7/10) ≤ hiB6 := by
  decide +kernel

theorem logB6 : (120397280432593599262274621776159319263474329025600105934 / 10^56 : ℝ) ≤ Real.log (10/3) ∧ Real.log (10/3) ≤ 120397280432593599262274621776208141175500462692416860799 / 10^56 := by
  have h := log_between (x := 7/10) 200 (by norm_num) (by norm_num) serB6.1 serB6.2
  have e : (1 : ℝ) - ((7/10 : ℚ) : ℝ) = ((10 : ℝ)/3)⁻¹ := by norm_num
  rw [e, Real.log_inv, neg_neg] at h
  simp only [loB6, hiB6] at h
  push_cast at h
  exact h

/-- Lower and upper bound for `log (24/17)`. -/
def loC6 : ℚ := 34484048629172953939740698342392887328578794831777042679 / 10^56

def hiC6 : ℚ := 34484048629172953939740698342392887328578794831777042680 / 10^56

theorem serC6 : loC6 ≤ ser (7/24) 110 - (7/24)^(110+1)/(1-7/24) ∧
    ser (7/24) 110 + (7/24)^(110+1)/(1-7/24) ≤ hiC6 := by
  decide +kernel

theorem logC6 : (34484048629172953939740698342392887328578794831777042679 / 10^56 : ℝ) ≤ Real.log (24/17) ∧ Real.log (24/17) ≤ 34484048629172953939740698342392887328578794831777042680 / 10^56 := by
  have h := log_between (x := 7/24) 110 (by norm_num) (by norm_num) serC6.1 serC6.2
  have e : (1 : ℝ) - ((7/24 : ℚ) : ℝ) = ((24 : ℝ)/17)⁻¹ := by norm_num
  rw [e, Real.log_inv, neg_neg] at h
  simp only [loC6, hiC6] at h
  push_cast at h
  exact h

/-- Lower and upper bound for `log (33/32)`. -/
def loA7 : ℚ := 3077165866675368837102820759677216409169673995889035634 / 10^56

def hiA7 : ℚ := 3077165866675368837102820759677216409169673995889035635 / 10^56

theorem serA7 : loA7 ≤ ser (1/33) 40 - (1/33)^(40+1)/(1-1/33) ∧
    ser (1/33) 40 + (1/33)^(40+1)/(1-1/33) ≤ hiA7 := by
  decide +kernel

theorem logA7 : (3077165866675368837102820759677216409169673995889035634 / 10^56 : ℝ) ≤ Real.log (33/32) ∧ Real.log (33/32) ≤ 3077165866675368837102820759677216409169673995889035635 / 10^56 := by
  have h := log_between (x := 1/33) 40 (by norm_num) (by norm_num) serA7.1 serA7.2
  have e : (1 : ℝ) - ((1/33 : ℚ) : ℝ) = ((33 : ℝ)/32)⁻¹ := by norm_num
  rw [e, Real.log_inv, neg_neg] at h
  simp only [loA7, hiA7] at h
  push_cast at h
  exact h

/-- Lower and upper bound for `log (5/1)`. -/
def loB7 : ℚ := 160943791243410037460075933322618763951869695455066014157 / 10^56

def hiB7 : ℚ := 160943791243410037460075933322618763953247173811576874207 / 10^56

theorem serB7 : loB7 ≤ ser (4/5) 400 - (4/5)^(400+1)/(1-4/5) ∧
    ser (4/5) 400 + (4/5)^(400+1)/(1-4/5) ≤ hiB7 := by
  decide +kernel

theorem logB7 : (160943791243410037460075933322618763951869695455066014157 / 10^56 : ℝ) ≤ Real.log (5/1) ∧ Real.log (5/1) ≤ 160943791243410037460075933322618763953247173811576874207 / 10^56 := by
  have h := log_between (x := 4/5) 400 (by norm_num) (by norm_num) serB7.1 serB7.2
  have e : (1 : ℝ) - ((4/5 : ℚ) : ℝ) = ((5 : ℝ)/1)⁻¹ := by norm_num
  rw [e, Real.log_inv, neg_neg] at h
  simp only [loB7, hiB7] at h
  push_cast at h
  exact h

/-- Lower and upper bound for `log (16/11)`. -/
def loC7 : ℚ := 37469344944141069360698490786757697248029368350360384126 / 10^56

def hiC7 : ℚ := 37469344944141069360698490786757697248029368350360384127 / 10^56

theorem serC7 : loC7 ≤ ser (5/16) 160 - (5/16)^(160+1)/(1-5/16) ∧
    ser (5/16) 160 + (5/16)^(160+1)/(1-5/16) ≤ hiC7 := by
  decide +kernel

theorem logC7 : (37469344944141069360698490786757697248029368350360384126 / 10^56 : ℝ) ≤ Real.log (16/11) ∧ Real.log (16/11) ≤ 37469344944141069360698490786757697248029368350360384127 / 10^56 := by
  have h := log_between (x := 5/16) 160 (by norm_num) (by norm_num) serC7.1 serC7.2
  have e : (1 : ℝ) - ((5/16 : ℚ) : ℝ) = ((16 : ℝ)/11)⁻¹ := by norm_num
  rw [e, Real.log_inv, neg_neg] at h
  simp only [loC7, hiC7] at h
  push_cast at h
  exact h

end SignProjection.Round
