module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-! # A large second singular value splits the columns

The level sets of the singular vector: a gap between two levels that few columns reach gives a set of columns for which
the row masses are close to zero or one. -/

set_option autoImplicit false

noncomputable section
namespace DiagonalBoundary
open Finset
open scoped Classical

variable {n : ℕ}

/-- The variance of f under the weights c. -/
def vari (c f : Fin n → ℝ) : ℝ := ∑ j, c j * f j ^ 2 - (∑ j, c j * f j) ^ 2

lemma double {c f : Fin n → ℝ} (c1 : ∑ j, c j = 1) : ∑ j, ∑ k, c j * c k * (f j - f k) ^ 2 = 2 * vari c f := by
  have e : ∀ j k, c j * c k * (f j - f k) ^ 2 = (c j * f j ^ 2) * c k + c j * (c k * f k ^ 2) - 2 * ((c j * f j) * (c k * f k)) := by
    intro j k; ring
  simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, c1]
  unfold vari; ring

lemma vari_ge {c f : Fin n → ℝ} (c0 : ∀ j, 0 ≤ c j) (c1 : ∑ j, c j = 1) (P Q : Finset (Fin n)) {D : ℝ} (D0 : 0 < D)
    (sep : ∀ j ∈ P, ∀ k ∈ Q, D ≤ |f j - f k|) : D ^ 2 * ((∑ j ∈ P, c j) * ∑ k ∈ Q, c k) ≤ vari c f := by
  have pt : ∀ j k, D ^ 2 * ((if j ∈ P then c j else 0) * (if k ∈ Q then c k else 0)) +
      D ^ 2 * ((if j ∈ Q then c j else 0) * (if k ∈ P then c k else 0)) ≤ c j * c k * (f j - f k) ^ 2 := by
    intro j k
    have h := mul_nonneg (c0 j) (c0 k)
    have dis : ∀ i, i ∈ P → i ∈ Q → False := by
      intro i h1 h2; have := sep i h1 i h2; simp at this; linarith
    have big : ∀ i l, i ∈ P → l ∈ Q → D ^ 2 ≤ (f i - f l) ^ 2 := by
      intro i l h1 h2
      rw [← sq_abs (f i - f l)]; exact pow_le_pow_left₀ D0.le (sep i h1 l h2) 2
    by_cases a : j ∈ P ∧ k ∈ Q
    · have b : j ∉ Q := fun b => dis j a.1 b
      simp only [a.1, a.2, b, if_true, if_false, zero_mul, mul_zero, add_zero]
      nlinarith [mul_le_mul_of_nonneg_left (big j k a.1 a.2) h]
    · by_cases b : j ∈ Q ∧ k ∈ P
      · have a : j ∉ P := fun a => dis j a b.1
        simp only [b.1, b.2, a, if_true, if_false, zero_mul, mul_zero, zero_add]
        have := big k j b.2 b.1
        rw [← neg_sub, neg_sq] at this
        nlinarith [mul_le_mul_of_nonneg_left this h]
      · have a1 : (if j ∈ P then c j else 0) * (if k ∈ Q then c k else 0) = 0 := by
          by_cases x : j ∈ P <;> by_cases y : k ∈ Q <;> simp [x, y]
          exact absurd ⟨x, y⟩ a
        have a2 : (if j ∈ Q then c j else 0) * (if k ∈ P then c k else 0) = 0 := by
          by_cases x : j ∈ Q <;> by_cases y : k ∈ P <;> simp [x, y]
          exact absurd ⟨x, y⟩ b
        rw [a1, a2]; simp only [mul_zero, add_zero]
        exact mul_nonneg h (sq_nonneg _)
  have := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin n))) => sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin n))) => pt j k
  rw [double c1] at this
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_ite_mem, univ_inter] at this
  linarith

lemma vari_nonneg {c f : Fin n → ℝ} (c0 : ∀ j, 0 ≤ c j) (c1 : ∑ j, c j = 1) : 0 ≤ vari c f := by
  have := double (f := f) c1
  have : 0 ≤ ∑ j, ∑ k, c j * c k * (f j - f k) ^ 2 :=
    sum_nonneg fun j _ => sum_nonneg fun k _ => mul_nonneg (mul_nonneg (c0 j) (c0 k)) (sq_nonneg _)
  linarith

/-- Many large values. -/
lemma big {f : Fin n → ℝ} {M : ℝ} (M0 : 0 < M) (f0 : ∑ j, f j = 0) (f2 : ∑ j, f j ^ 2 = n) (fM : ∀ j, |f j| ≤ M) :
    (n : ℝ) / (4 * M ^ 2) ≤ #{j | 1 / (4 * M) ≤ f j} := by
  have pt : ∀ j, f j ^ 2 ≤ 1 / 2 + 2 * M ^ 2 * (if 1 / (4 * M) ≤ f j then 1 else 0) - M * f j := by
    intro j
    obtain ⟨h1, h2⟩ := abs_le.1 (fM j)
    split_ifs with c
    · have : 0 < f j := lt_of_lt_of_le (by positivity) c
      nlinarith
    · push Not at c
      have c' : f j * (4 * M) < 1 := (lt_div_iff₀ (by positivity)).1 c
      rcases le_total 0 (f j) with s | s
      · nlinarith
      · nlinarith
  have := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin n))) => pt j
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, f0, f2, ← sum_filter] at this
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_zero, sub_zero] at this
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The constant in front of the variance. -/
def gap (K : ℝ) : ℝ := 256 * K * ((⌊2 * K⌋₊ : ℝ) + 1) ^ 2

set_option maxHeartbeats 1600000 in
theorem split {C : Matrix (Fin n) (Fin n) ℝ} {K r : ℝ} (hn : 0 < n) (C0 : ∀ i j, 0 ≤ C i j) (CK : ∀ i j, C i j ≤ K / n)
    (row : ∀ i, ∑ j, C i j = 1) (col : ∀ j, ∑ i, C i j = 1) {f : Fin n → ℝ} (f0 : ∑ j, f j = 0) (f2 : ∑ j, f j ^ 2 = n)
    (r2 : 1 / 2 ≤ r) (eig : ∀ j, ∑ i, C i j * ∑ k, C i k * f k = r * f j) :
    ∃ S : Finset (Fin n), (n : ℝ) / (16 * K) ≤ #S ∧ (n : ℝ) / (16 * K) ≤ #Sᶜ ∧ 0 ≤ 1 - r ∧
      ∑ i, (∑ j ∈ S, C i j) * (1 - ∑ j ∈ S, C i j) ≤ gap K * (n * (1 - r)) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have K1 : 1 ≤ K := by
    have := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin n))) => CK ⟨0, hn⟩ j
    rw [row, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ n0.ne'] at this
    exact this
  have K0 : 0 < K := by linarith
  set q := Real.sqrt K with hq
  have q0 : 0 < q := Real.sqrt_pos.2 K0
  have qq : q ^ 2 = K := Real.sq_sqrt K0.le
  -- the entries of f are bounded
  have mean : ∀ i, |∑ k, C i k * f k| ≤ q := by
    intro i
    have h := vari_nonneg (f := f) (C0 i) (row i)
    unfold vari at h
    have h2 : ∑ k, C i k * f k ^ 2 ≤ K := by
      calc _ ≤ ∑ k, K / n * f k ^ 2 := sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (CK i k) (sq_nonneg _)
        _ = K := by rw [← mul_sum, f2]; field_simp
    exact Real.abs_le_sqrt (by linarith)
  have fM : ∀ j, |f j| ≤ 2 * q := by
    intro j
    have h : r * |f j| ≤ q := by
      rw [← abs_of_pos (show 0 < r by linarith), ← abs_mul, ← eig j]
      calc _ ≤ ∑ i, |C i j * ∑ k, C i k * f k| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, C i j * q := by
            apply sum_le_sum; intro i _
            rw [abs_mul, abs_of_nonneg (C0 i j)]; exact mul_le_mul_of_nonneg_left (mean i) (C0 i j)
        _ = q := by rw [← sum_mul, col, one_mul]
    nlinarith [abs_nonneg (f j)]
  have hi := big (M := 2 * q) (by positivity) f0 f2 fM
  have lo := big (M := 2 * q) (f := fun j => -f j) (by positivity) (by rw [sum_neg_distrib, f0, neg_zero]) (by simpa using f2)
    (fun j => by rw [abs_neg]; exact fM j)
  have e16 : 4 * (2 * q) ^ 2 = 16 * K := by rw [← qq]; ring
  rw [e16] at hi lo
  set θ := 1 / (4 * (2 * q)) with hθ
  have θ0 : 0 < θ := by positivity
  -- a level that few columns are near
  set L := ⌊2 * K⌋₊ + 1 with hL
  have L0 : (0 : ℝ) < L := by rw [hL]; positivity
  have LK : 2 * K < L := by rw [hL]; push_cast; exact Nat.lt_floor_add_one _
  set D := θ / L with hD
  have D0 : 0 < D := by positivity
  have DL : D * L = θ := div_mul_cancel₀ _ L0.ne'
  let cell : ℕ → Finset (Fin n) := fun a => {j | -θ + 2 * D * a ≤ f j ∧ f j < -θ + 2 * D * (a + 1)}
  obtain ⟨a, ha, few⟩ : ∃ a < L, (#(cell a) : ℝ) < n / (2 * K) := by
    by_contra c
    push Not at c
    have dis : ∀ a ∈ range L, ∀ b ∈ range L, a ≠ b → Disjoint (cell a) (cell b) := by
      have : ∀ a b : ℕ, a < b → Disjoint (cell a) (cell b) := by
        intro a b ab
        rw [disjoint_left]; intro j h1 h2
        have h1 := (mem_filter.1 h1).2.2
        have h2 := (mem_filter.1 h2).2.1
        have : (a : ℝ) + 1 ≤ b := by exact_mod_cast ab
        nlinarith
      intro a _ b _ ab
      rcases lt_or_gt_of_ne ab with h | h
      · exact this a b h
      · exact (this b a h).symm
    have tot : ∑ a ∈ range L, #(cell a) ≤ n := by
      rw [← card_biUnion dis]
      exact (card_le_univ _).trans (by simp)
    have : ∑ a ∈ range L, (n : ℝ) / (2 * K) ≤ n := by
      calc _ ≤ ∑ a ∈ range L, (#(cell a) : ℝ) := sum_le_sum fun a ha => c a (mem_range.1 ha)
        _ ≤ n := by exact_mod_cast tot
    rw [sum_const, card_range, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)] at this
    nlinarith
  set t := -θ + 2 * D * a + D with ht
  have a1 : (a : ℝ) + 1 ≤ L := by exact_mod_cast ha
  have tθ : t < θ := by nlinarith
  have tθ' : -θ < t := by have : (0 : ℝ) ≤ a := Nat.cast_nonneg a; nlinarith [mul_nonneg D0.le this]
  set S : Finset (Fin n) := {j | t < f j} with hS
  -- one row
  have each : ∀ i, (∑ j ∈ S, C i j) * (1 - ∑ j ∈ S, C i j) ≤ 4 / D ^ 2 * vari (C i) f := by
    intro i
    set p := ∑ j ∈ S, C i j with hp
    have pc : ∑ j ∈ Sᶜ, C i j = 1 - p := by have := sum_add_sum_compl S (C i); rw [row] at this; linarith
    have p0 : 0 ≤ p := sum_nonneg fun j _ => C0 i j
    have p1 : 0 ≤ 1 - p := by rw [← pc]; exact sum_nonneg fun j _ => C0 i j
    have m : ∑ j ∈ cell a, C i j < 1 / 2 := by
      calc _ ≤ ∑ j ∈ cell a, K / n := sum_le_sum fun j _ => CK i j
        _ = #(cell a) * (K / n) := by rw [sum_const, nsmul_eq_mul]
        _ < n / (2 * K) * (K / n) := mul_lt_mul_of_pos_right few (by positivity)
        _ = 1 / 2 := by field_simp
    set R : Finset (Fin n) := {j | t + D ≤ f j} with hR
    set Q : Finset (Fin n) := {j | f j < t - D} with hQ
    have cover : (1 : ℝ) ≤ ∑ j ∈ cell a, C i j + ∑ j ∈ R, C i j + ∑ j ∈ Q, C i j := by
      rw [← row i]
      simp only [cell, hR, hQ, sum_filter]
      rw [← sum_add_distrib, ← sum_add_distrib]
      apply sum_le_sum; intro j _
      have := C0 i j
      by_cases x : t + D ≤ f j
      · simp only [x, if_true]; split_ifs <;> linarith
      · by_cases y : f j < t - D
        · simp only [y, if_true]; split_ifs <;> linarith
        · push Not at x y
          rw [ite_eq_left ⟨by linarith, by linarith⟩]; split_ifs <;> linarith
    have v0 := vari_nonneg (f := f) (C0 i) (row i)
    have goal : D ^ 2 * (p * (1 - p)) ≤ 4 * vari (C i) f := by
      rcases le_or_gt (1 / 4) (∑ j ∈ R, C i j) with h | h
      · have := vari_ge (f := f) (C0 i) (row i) R Sᶜ D0 (by
          intro j hj k hk
          have hj := (mem_filter.1 hj).2
          have hk : f k ≤ t := by simpa [hS] using hk
          exact (by linarith : D ≤ f j - f k).trans (le_abs_self _))
        rw [pc] at this
        have h3 : p * (1 - p) ≤ 4 * ((∑ j ∈ R, C i j) * (1 - p)) := by nlinarith [mul_nonneg p1 (show 0 ≤ 4 * (∑ j ∈ R, C i j) - 1 by linarith), mul_nonneg p1 p1]
        have := mul_le_mul_of_nonneg_left h3 (sq_nonneg D)
        linarith
      · have h : 1 / 4 ≤ ∑ j ∈ Q, C i j := by linarith
        have := vari_ge (f := f) (C0 i) (row i) S Q D0 (by
          intro j hj k hk
          have hj := (mem_filter.1 hj).2
          have hk := (mem_filter.1 hk).2
          exact (by linarith : D ≤ f j - f k).trans (le_abs_self _))
        have h3 : p * (1 - p) ≤ 4 * (p * ∑ j ∈ Q, C i j) := by nlinarith [mul_nonneg p0 (show 0 ≤ 4 * (∑ j ∈ Q, C i j) - 1 by linarith), mul_nonneg p0 p0]
        have := mul_le_mul_of_nonneg_left h3 (sq_nonneg D)
        linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  -- all rows
  have total : ∑ i, vari (C i) f = n * (1 - r) := by
    unfold vari
    rw [sum_sub_distrib, sum_comm]
    have h1 : ∑ j, ∑ i, C i j * f j ^ 2 = n := by
      rw [sum_congr rfl fun j _ => by rw [← sum_mul, col, one_mul], f2]
    have h2 : ∑ i, (∑ j, C i j * f j) ^ 2 = r * n := by
      calc _ = ∑ i, ∑ j, f j * (C i j * ∑ k, C i k * f k) := by
            apply sum_congr rfl; intro i _
            rw [pow_two, sum_mul]
            exact sum_congr rfl fun j _ => by ring
        _ = ∑ j, f j * (r * f j) := by
            rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [← mul_sum, eig]
        _ = r * n := by rw [← f2, mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [h1, h2]; ring
  have r1 : 0 ≤ 1 - r := by
    have : 0 ≤ ∑ i, vari (C i) f := sum_nonneg fun i _ => vari_nonneg (C0 i) (row i)
    rw [total] at this
    exact nonneg_of_mul_nonneg_right this n0
  refine ⟨S, hi.trans ?_, lo.trans ?_, r1, ?_⟩
  · exact_mod_cast card_le_card fun j hj => mem_filter.2 ⟨mem_univ _, lt_of_lt_of_le tθ (mem_filter.1 hj).2⟩
  · refine Nat.cast_le.2 (card_le_card fun j hj => ?_)
    have := (mem_filter.1 hj).2
    rw [mem_compl, hS, mem_filter]
    rintro ⟨-, h⟩
    linarith
  · refine (sum_le_sum fun i _ => each i).trans (le_of_eq ?_)
    rw [← mul_sum, total]
    congr 1
    unfold gap
    rw [hD, hθ, hL, ← qq]
    push_cast
    field_simp
    ring

end DiagonalBoundary
