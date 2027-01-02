module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
Local results for the single hyperplane construction in Section 10.5.

A row index contains all entries except the bit at the chosen address.
The summations restore this bit independently in both rows. All digit
weights at other positions can be arbitrary. Agreement of the row sums
and of the residues is the only condition on a pair after the product
tables have been eliminated. The coefficient of the selected digit is a
sum of squares over these classes.

The Fourier computation is finite. It ends at the exact product formula,
before the estimates at small and large frequencies. The final sections
address equation packing, square tables and division separately.
-/

namespace HyperplaneDigits

open Finset

/-- Parity on signed integers, including negative quotients. -/
def parity (z : ℤ) : ℤ := if z % 2 = 0 then 1 else -1

theorem parity_sub (x y : ℤ) : parity (x - y) = parity x * parity y := by
  unfold parity
  split_ifs <;> first | rfl | omega

theorem parity_step (x : ℤ) (u : Bool) :
    parity (x + u.toInt) = parity x * (1 - 2 * u.toInt) := by
  cases u <;> simp [parity, Bool.toInt]
  split_ifs <;> first | rfl | omega

theorem same_remainder (N a b : ℤ) (u v : Bool) :
    (a + N*u.toInt) % N = (b + N*v.toInt) % N ↔ a % N = b % N := by
  simp

theorem quotient (N a b x y : ℤ) (hn : N ≠ 0) (hab : a % N = b % N) :
    (a + N*x - (b + N*y)) / N = (a/N + x) - (b/N + y) := by
  apply Int.ediv_eq_of_eq_mul_right hn
  have ha := Int.emod_add_mul_ediv a N
  have hb := Int.emod_add_mul_ediv b N
  rw [hab] at ha
  linarith only [ha, hb]

theorem restores_sign (N a b : ℤ) (u v : Bool) (hn : N ≠ 0)
    (hab : a % N = b % N) :
    parity ((a + N*u.toInt - (b + N*v.toInt)) / N) =
      parity (a/N) * parity (b/N) * (1 - 2*u.toInt) * (1 - 2*v.toInt) := by
  rw [quotient N _ _ _ _ hn hab, parity_sub, parity_step, parity_step]
  ring

/-- A fixed pair of rows with the address bits restored.
The two background contributions r and s exclude those bits. -/
def paired (N a b c r s t : ℤ) : ℤ :=
  ∑ u : Bool, ∑ v : Bool,
    (c + parity ((a + N*u.toInt - (b + N*v.toInt)) / N) * (r + t*u.toInt)) *
      (1 + s + v.toInt)

/-- The multiplier of t does not depend on r, s or c. -/
theorem cancel (N a b c r s t : ℤ) (hn : N ≠ 0) (hab : a % N = b % N) :
    paired N a b c r s t = 2*c*(3 + 2*s) + t*(parity (a/N) * parity (b/N)) := by
  have h := fun u v => restores_sign N a b u v hn hab
  simp only [paired, h]
  simp [Bool.toInt]
  ring

section Matching

variable {ι κ : Type*} [DecidableEq κ]

def signedSum (s : Finset ι) (key : ι → κ) (wt : ι → ℤ) (k : κ) : ℤ :=
  ∑ a ∈ s, if key a = k then wt a else 0

def response (s : Finset ι) (key : ι → κ) (wt : ι → ℤ) : ℤ :=
  ∑ k ∈ s.image key, (signedSum s key wt k)^2

theorem match_square (s : Finset ι) (key : ι → κ) (wt : ι → ℤ) :
    (∑ a ∈ s, ∑ b ∈ s, if key a = key b then wt a * wt b else 0) =
      response s key wt := by
  unfold response signedSum
  simp only [sq, sum_mul_sum]
  rw [sum_comm (s := s.image key)]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm (s := s.image key)]
  refine sum_congr rfl fun b _ => ?_
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq, ite_eq_left (mem_image_of_mem key ha)]
  by_cases h : key a = key b
  · simp [h]
  · simp [h, Ne.symm h]

theorem response_nonneg (s : Finset ι) (key : ι → κ) (wt : ι → ℤ) :
    0 ≤ response s key wt :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem response_zero (s : Finset ι) (key : ι → κ) (wt : ι → ℤ) :
    response s key wt = 0 ↔ ∀ k ∈ s.image key, signedSum s key wt k = 0 := by
  unfold response
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp

end Matching

section Address

variable {ι : Type*}

/-- The two statistics of a row before its addressed bit is restored. -/
def signature (N : ℤ) (S T : ι → ℤ) (i : ι) : ℤ × ℤ :=
  (S i, T i % N)

def weight (N : ℤ) (T : ι → ℤ) (i : ι) : ℤ := parity (T i / N)

/-- The ordinary count on one address, weighted by 1 plus the number of
ones on the second row. The address bits are already summed out. -/
def base (s : Finset ι) (N : ℤ) (S T ones : ι → ℤ) : ℤ :=
  ∑ i ∈ s, ∑ j ∈ s,
    if signature N S T i = signature N S T j then 2*(3 + 2*ones j) else 0

/-- Section 10.5, the isolation step before normalizing or spacing.
The arbitrary function other contains every coefficient except t.
All its contributions disappear, leaving t times a sum of squares. -/
theorem matched (s : Finset ι) (N c t : ℤ) (S T other ones : ι → ℤ) (hn : N ≠ 0) :
    (∑ i ∈ s, ∑ j ∈ s,
      if signature N S T i = signature N S T j then
        paired N (T i) (T j) c (other i) (ones j) t else 0) =
    c * base s N S T ones +
      t * response s (signature N S T) (weight N T) := by
  rw [← match_square, base]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : signature N S T i = signature N S T j
  · have hab : T i % N = T j % N := congrArg Prod.snd h
    simp only [h, ite_true, weight, cancel N _ _ _ _ _ _ hn hab]
    ring
  · simp [h]

end Address

noncomputable section Fourier

open ComplexConjugate

/-- The equality filter at a primitive root, for signed input. -/
theorem root_filter {n : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z n) (x : ℤ) :
    (∑ j ∈ range n, (z ^ x)^j) = if (n : ℤ) ∣ x then (n : ℂ) else 0 := by
  by_cases h : (n : ℤ) ∣ x
  · rw [ite_eq_left h, (hz.zpow_eq_one_iff_dvd x).2 h]
    simp
  · have hn : z ^ x ≠ 1 := mt (hz.zpow_eq_one_iff_dvd x).1 h
    have hpow : (z ^ x)^n = 1 := by
      rw [← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast, hz.pow_eq_one, one_zpow]
    rw [ite_eq_right h, geom_sum_eq hn, hpow, sub_self, zero_div]

theorem neg_power (x : ℤ) : (-1 : ℂ) ^ x = (parity x : ℂ) := by
  have h : x = x % 2 + 2 * (x / 2) := (Int.emod_add_mul_ediv x 2).symm
  have hf : (-1 : ℂ) ^ x = (-1 : ℂ) ^ (x % 2) := by
    conv_lhs => rw [h, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
    norm_num
  rw [hf, parity]
  by_cases he : x % 2 = 0
  · simp [he]
  · have ho : x % 2 = 1 := by omega
    simp [ho]

theorem odd_filter {n : ℕ} {z : ℂ} (hn : 0 < n) (hz : IsPrimitiveRoot z (2*n)) (x : ℤ) :
    (∑ j ∈ range n, (z ^ x)^(2*j+1)) =
      if (n : ℤ) ∣ x then n * (parity (x / n) : ℂ) else 0 := by
  have hz2 : IsPrimitiveRoot (z^2) n := hz.pow (by omega) rfl
  have hn2 : IsPrimitiveRoot (z^n) 2 := hz.pow (by omega) (Nat.mul_comm 2 n)
  have hswap : (z ^ x)^2 = (z^2)^x := by
    rw [sq, sq, mul_zpow]
  have aux (j : ℕ) : (z ^ x)^(2*j+1) = ((z^2)^x)^j * z^x := by
    rw [pow_succ, pow_mul, hswap]
  simp only [aux, ← sum_mul, root_filter hz2]
  split_ifs with hd
  · have hx : x = (n : ℤ) * (x / n) := (Int.mul_ediv_cancel' hd).symm
    have hw : z^x = (parity (x / n) : ℂ) := by
      conv_lhs => rw [hx, zpow_mul, zpow_natCast, hn2.eq_neg_one_of_two_right, neg_power]
    rw [hw]
  · exact zero_mul _

/-- S and T are statistics of the row without its addressed bit.
For the displayed product of squared cosines in the paper the remaining
average over that bit supplies a separate factor of one quarter. -/
def phase (z w : ℂ) (a u : ℕ) (S T : ℤ) : ℂ :=
  (z^S)^a * (w^T)^(2*u+1)

theorem difference (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (a u : ℕ) (A B C D : ℤ) :
    phase z w a u A B * conj (phase z w a u C D) =
      phase z w a u (A-C) (B-D) := by
  have z0 : z ≠ 0 := by intro h; simp [h] at hz
  have w0 : w ≠ 0 := by intro h; simp [h] at hw
  simp only [phase, zpow_sub₀ z0, zpow_sub₀ w0, map_mul, map_pow, map_zpow₀,
    ← Complex.inv_eq_conj hz, ← Complex.inv_eq_conj hw, div_eq_mul_inv,
    inv_zpow, inv_pow]
  ring

theorem equal_phase {Q N : ℕ} {z w : ℂ} (hQ : 0 < Q) (hN : 0 < N)
    (hz : IsPrimitiveRoot z Q) (hw : IsPrimitiveRoot w (2*N))
    (A B C D : ℤ) (bound : (A-C).natAbs < Q) :
    (∑ a ∈ range Q, ∑ u ∈ range N,
      phase z w a u A B * conj (phase z w a u C D)) =
      if (A, B % N) = (C, D % N) then
        (Q:ℂ) * N * (parity (B/N) * parity (D/N) : ℤ) else 0 := by
  simp only [difference z w (hz.norm'_eq_one hQ.ne') (hw.norm'_eq_one (by omega))]
  unfold phase
  rw [← sum_mul_sum, root_filter hz, odd_filter hN hw]
  have divA : ((Q : ℤ) ∣ A-C) ↔ A = C := by
    refine ⟨fun hd => sub_eq_zero.mp ?_, by rintro rfl; simp⟩
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa)
  have divB : ((N : ℤ) ∣ B-D) ↔ B % N = D % N := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.dvd_iff_emod_eq_zero]
  by_cases h : A = C
  · by_cases hm : B % N = D % N
    · have hd := quotient N B D 0 0 (by omega) hm
      simp only [mul_zero, add_zero] at hd
      simp [divB, h, hm, hd, parity_sub]
      ring
    · simp [divB, hm]
  · simp [divA, h]

variable {ι : Type*}

/-- Exact finite Fourier identity for the signed row coefficient.
The supplied bound on differences makes congruence in S detect equality. -/
theorem square_average (s : Finset ι) (S T : ι → ℤ)
    {Q N : ℕ} {z w : ℂ} (hQ : 0 < Q) (hN : 0 < N)
    (hz : IsPrimitiveRoot z Q) (hw : IsPrimitiveRoot w (2*N))
    (bound : ∀ i ∈ s, ∀ j ∈ s, (S i - S j).natAbs < Q) :
    (∑ a ∈ range Q, ∑ u ∈ range N,
      ‖∑ i ∈ s, phase z w a u (S i) (T i)‖^2) =
      (Q:ℝ) * N * response s (signature N S T) (weight N T) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_intCast, Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul_sum]
  rw [← match_square]
  simp only [Int.cast_sum, mul_sum]
  rw [← sum_product']
  rw [sum_comm (s := range Q ×ˢ range N)]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm (s := range Q ×ˢ range N)]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_product, equal_phase hQ hN hz hw _ _ _ _ (bound i hi j hj)]
  unfold signature weight
  split_ifs <;> simp_all

/-- A single term gives a lower bound on the unnormalized coefficient. -/
theorem one_frequency (s : Finset ι) (S T : ι → ℤ)
    {Q N : ℕ} {z w : ℂ} (hQ : 0 < Q) (hN : 0 < N)
    (hz : IsPrimitiveRoot z Q) (hw : IsPrimitiveRoot w (2*N))
    (bound : ∀ i ∈ s, ∀ j ∈ s, (S i - S j).natAbs < Q)
    {a u : ℕ} (ha : a < Q) (hu : u < N) :
    ‖∑ i ∈ s, phase z w a u (S i) (T i)‖^2 ≤
      (Q:ℝ) * N * response s (signature N S T) (weight N T) := by
  rw [← square_average s S T hQ hN hz hw bound]
  exact le_trans (single_le_sum (f := fun r => ‖∑ i ∈ s, phase z w a r (S i) (T i)‖^2)
    (fun _ _ => sq_nonneg _) (mem_range.mpr hu))
      (single_le_sum (f := fun r =>
        ∑ m ∈ range N, ‖∑ i ∈ s, phase z w r m (S i) (T i)‖^2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_range.mpr ha))

end Fourier

noncomputable section Independent

theorem phase_add (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) (a u : ℕ) (S T S' T' : ℤ) :
    phase z w a u (S + S') (T + T') =
    phase z w a u S T * phase z w a u S' T' := by
  simp only [phase, zpow_add₀ hz, zpow_add₀ hw, mul_pow]
  ring

theorem phase_sum {ι : Type*} (s : Finset ι) (S T : ι → ℤ)
    (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) (a u : ℕ) :
    phase z w a u (∑ i ∈ s, S i) (∑ i ∈ s, T i) =
      ∏ i ∈ s, phase z w a u (S i) (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, prod_insert hi, phase_add z w hz hw, ih]

theorem independent_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (S T : ∀ i, X i → ℤ)
    (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) (a u : ℕ) :
    (∑ x : ∀ i, X i, phase z w a u (∑ i, S i (x i)) (∑ i, T i (x i))) =
      ∏ i, ∑ v, phase z w a u (S i v) (T i v) := by
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun _ _ => phase_sum _ _ _ z w hz hw _ _

theorem cosine_sq (x : ℝ) :
    ‖1 + Complex.exp (((2*x : ℝ) : ℂ) * Complex.I)‖^2 =
      4 * Real.cos x ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.exp_ofReal_mul_I, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, sub_zero, zero_add]
  nlinarith [Real.sin_sq_add_cos_sq (2*x), Real.cos_two_mul x]

def wave (v : ℝ) : ℂ := Complex.exp ((v : ℂ) * Complex.I)

theorem wave_ne (v : ℝ) : wave v ≠ 0 := Complex.exp_ne_zero _

def angle (x y : ℝ) (a u : ℕ) (S T : ℤ) : ℝ :=
  (x * a * S + y * (2*u + 1) * T) / 2

theorem phase_at (x y : ℝ) (a u : ℕ) (S T : ℤ) :
    phase (wave x) (wave y) a u S T = wave (2 * angle x y a u S T) := by
  unfold phase wave angle
  rw [← Complex.exp_intCast_mul, ← Complex.exp_intCast_mul,
    ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Squared unnormalized transform of one binary entry. -/
theorem one_bit (x y : ℝ) (a u : ℕ) (S T : ℤ) :
    ‖∑ v : Bool, phase (wave x) (wave y) a u (S * v.toInt) (T * v.toInt)‖^2 =
      4 * Real.cos (angle x y a u S T)^2 := by
  have he : phase (wave x) (wave y) a u 0 0 = 1 := by simp [phase]
  simp [Bool.toInt, he]
  rw [phase_at, add_comm]
  exact cosine_sq _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def dotRow (S : ι → ℤ) (v : ι → Bool) : ℤ :=
  ∑ i, S i * (v i).toInt

theorem bit_product (S T : ι → ℤ) (x y : ℝ) (a u : ℕ) :
    ‖∑ v : ι → Bool, phase (wave x) (wave y) a u (dotRow S v) (dotRow T v)‖^2 =
      ∏ i, (4 * Real.cos (angle x y a u (S i) (T i))^2) := by
  unfold dotRow
  rw [independent_sum (X := fun _ => Bool) (fun i v => S i * v.toInt)
    (fun i v => T i * v.toInt) _ _ (wave_ne x) (wave_ne y)]
  rw [norm_prod, ← prod_pow]
  exact prod_congr rfl fun _ _ => one_bit _ _ _ _ _ _

/-- Sum of r uniform digits in [0,D). -/
def digitSum {r D : ℕ} (v : Fin r → Fin D) : ℤ := ∑ i, ((v i).val : ℤ)

def digitWave (x : ℝ) (a D : ℕ) : ℂ :=
  ∑ v : Fin D, (wave x ^ (v.val : ℤ))^a

theorem power_of_digit (x y : ℝ) (a u r D : ℕ) :
    (∑ v : Fin r → Fin D, phase (wave x) (wave y) a u (digitSum v) 0) =
      (digitWave x a D)^r := by
  have hs := independent_sum (ι := Fin r) (X := fun _ => Fin D)
    (fun _ v => (v.val : ℤ)) (fun _ _ => 0) _ _ (wave_ne x) (wave_ne y) a u
  simpa [phase, digitWave, digitSum] using hs

abbrev Row (ι : Type*) (r D : ℕ) := (ι → Bool) × (Fin r → Fin D)

def statS (S : ι → ℤ) {r D : ℕ} (p : Row ι r D) : ℤ :=
  dotRow S p.1 + digitSum p.2

def statT (T : ι → ℤ) {r D : ℕ} (p : Row ι r D) : ℤ :=
  dotRow T p.1

theorem row_product (S T : ι → ℤ) (x y : ℝ) (a u r D : ℕ) :
    ‖∑ p : Row ι r D, phase (wave x) (wave y) a u (statS S p) (statT T p)‖^2 =
      ‖digitWave x a D‖^(2*r) *
        ∏ i, (4 * Real.cos (angle x y a u (S i) (T i))^2) := by
  have h (v : ι → Bool) (d : Fin r → Fin D) :
      phase (wave x) (wave y) a u (statS S (v,d)) (statT T (v,d)) =
        phase (wave x) (wave y) a u (dotRow S v) (dotRow T v) *
          phase (wave x) (wave y) a u (digitSum d) 0 := by
    simpa [statS, statT] using
      phase_add _ _ (wave_ne x) (wave_ne y) a u (dotRow S v) (dotRow T v) (digitSum d) 0
  rw [Fintype.sum_prod_type]
  simp only [h]
  rw [← sum_mul_sum, power_of_digit, norm_mul, mul_pow, bit_product, norm_pow,
      ← pow_mul, Nat.mul_comm r 2, mul_comm]

theorem wave_primitive {q : ℕ} (hq : 0 < q) :
    IsPrimitiveRoot (wave (2*Real.pi/q)) q := by
  convert Complex.isPrimitiveRoot_exp q hq.ne' using 1
  unfold wave
  congr 1
  push_cast
  ring

/-- The finite frequency formula of Lemma 10.5, without normalization.
The coordinates indexed by ι omit the addressed bit. The paper takes
S j = j - h, T j = the leading power of two in j, and r = 8 J. -/
theorem response_formula (S T : ι → ℤ) (r D Q N : ℕ) (hQ : 0 < Q) (hN : 0 < N)
    (bound : ∀ i j : Row ι r D, (statS S i - statS S j).natAbs < Q) :
    (Q : ℝ) * N * response (univ : Finset (Row ι r D))
        (signature N (statS S) (statT T)) (weight N (statT T)) =
      ∑ a ∈ range Q, ∑ u ∈ range N, ‖digitWave (2*Real.pi/Q) a D‖^(2*r) *
        ∏ i, (4 * Real.cos (angle (2*Real.pi/Q) (2*Real.pi/((2*N:ℕ):ℝ))
          a u (S i) (T i))^2) := by
  rw [← square_average _ _ _ hQ hN (wave_primitive hQ)
    (wave_primitive (by omega : 0 < 2*N)) (fun i _ j _ => bound i j)]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => row_product _ _ _ _ _ _ _ _

end Independent

section Packing

/-- Signed residual and radix of one equation, evaluated at an assignment. -/
abbrev RowValue := ℤ × ℤ

def pack : List RowValue → ℤ
  | [] => 0
  | (e,b) :: l => e + b * pack l

def width : List RowValue → ℤ
  | [] => 1
  | (_,b) :: l => b * width l

def bounded (l : List RowValue) : Prop := ∀ r ∈ l, -r.2 < r.1 ∧ r.1 < r.2

theorem separate {e b t : ℤ} (h : -b < e ∧ e < b) :
    e + b * t = 0 ↔ e = 0 ∧ t = 0 := by
  constructor
  · intro he
    have bp : 0 < b := by omega
    have d : b ∣ e := ⟨-t, by rw [mul_neg]; omega⟩
    have hz : e = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega)
    exact ⟨hz, (mul_eq_zero.mp (show b * t = 0 by omega)).resolve_left bp.ne'⟩
  · rintro ⟨rfl, rfl⟩
    simp

theorem pack_limit (l : List RowValue) (h : bounded l) :
    -width l < pack l ∧ pack l < width l := by
  induction l with
  | nil => simp [width, pack]
  | cons x l ih =>
    obtain ⟨e,b⟩ := x
    have he : -b < e ∧ e < b := h (e,b) (by simp)
    have h' := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    have hp : 0 < b := by omega
    have hu := mul_le_mul_of_nonneg_left
      (show pack l ≤ width l - 1 by omega) hp.le
    have hl := mul_le_mul_of_nonneg_left
      (show 1 - width l ≤ pack l by omega) hp.le
    simp only [pack, width]
    constructor <;> linarith

theorem pack_exact (l : List RowValue) (h : bounded l) :
    pack l = 0 ↔ ∀ r ∈ l, r.1 = 0 := by
  induction l with
  | nil => simp [pack]
  | cons x l ih =>
    obtain ⟨e,b⟩ := x
    have he : -b < e ∧ e < b := h (e,b) (by simp)
    rw [pack, separate he, ih (fun r hr => h r (List.mem_cons_of_mem _ hr))]
    simp

theorem shifted (l : List RowValue) (h : bounded l) (population slack total : ℤ) :
    pack l + width l * (population + slack - total) = 0 ↔
      (∀ r ∈ l, r.1 = 0) ∧ slack = total - population := by
  rw [separate (pack_limit l h), pack_exact l h]
  exact and_congr Iff.rfl (by omega)

end Packing

section Tables

/-- Uniqueness of the decoded square given a simultaneous range bound.
The moduli need only be pairwise coprime. -/
theorem square_table (qs : Finset ℤ)
    (coprime : (qs : Set ℤ).Pairwise IsCoprime) (input output bound : ℤ)
    (hrange : 0 ≤ input^2 ∧ input^2 < bound)
    (yrange : 0 ≤ output ∧ output < bound)
    (wide : bound ≤ ∏ q ∈ qs, q)
    (cells : ∀ q ∈ qs, ∃ u : ℤ, input ≡ u [ZMOD q] ∧ output ≡ u^2 [ZMOD q]) :
    output = input^2 := by
  have hd : (∏ q ∈ qs, q) ∣ input^2 - output := by
    refine prod_dvd_of_coprime (s := id) coprime ?_
    intro q hq
    obtain ⟨u, h₁, h₂⟩ := cells q hq
    exact Int.modEq_iff_dvd.mp (h₂.trans (h₁.pow 2).symm)
  have h : input^2 - output = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

theorem product_from_squares (a b : ℤ) :
    (a+b)^2 - a^2 - b^2 = 2*(a*b) := by ring

end Tables

section Division

/-- The argument allows repeated or out-of-order divisors, provided
the next divisor is never too small and the last one is 1. -/
def covers (limit : ℕ) : ℕ → List ℕ → Prop
  | top, [] => top ≤ 1
  | top, v :: vs => 0 < v ∧ top ≤ limit * v ∧ covers limit v vs

def quotients : ℕ → List ℕ → List ℕ
  | _, [] => []
  | x, v :: vs => x / v :: quotients (x % v) vs

theorem digit_count (x : ℕ) (vs : List ℕ) :
    (quotients x vs).length = vs.length := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih => simp [quotients, ih]

theorem digit_bound {limit top x : ℕ} {vs : List ℕ}
    (h : covers limit top vs) (hx : x < top) :
    ∀ t ∈ quotients x vs, t < limit := by
  induction vs generalizing x top with
  | nil => simp [quotients]
  | cons v vs ih =>
    rw [covers] at h
    rw [quotients, List.forall_mem_cons]
    exact ⟨(Nat.div_lt_iff_lt_mul h.1).mpr (hx.trans_le h.2.1),
      ih h.2.2 (Nat.mod_lt x h.1)⟩

theorem exact_division {limit top x : ℕ} {vs : List ℕ}
    (h : covers limit top vs) (hx : x < top) :
    (List.zipWith (· * ·) (quotients x vs) vs).sum = x := by
  induction vs generalizing x top with
  | nil =>
    rw [covers] at h
    change 0 = x
    omega
  | cons v vs ih =>
    rw [covers] at h
    rw [quotients, List.zipWith_cons_cons, List.sum_cons, ih h.2.2 (Nat.mod_lt x h.1)]
    rw [Nat.mul_comm, Nat.div_add_mod]

end Division

end HyperplaneDigits
