module

public import Review.Tikhomirov.Compressible.Bridge
public import Review.Tikhomirov.Statements
public import Review.Tikhomirov.Prob
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# The spectral norm of the centred Bernoulli matrix

The only instance of Lemma 3.4 that the paper uses (TeX 439-442, 1989-1991):
`P{‖B_n^1(p) - p 1 1ᵀ‖ ≤ C √n} ≥ 1 - 2^{-n}` (`Statements.spectralNormBernoulli`).
It is proved here with `C = 12`, for every `p ∈ [0, 1]`, without the cited
theorem on subgaussian matrices:

* `exp_le_add_exp_sq`: `e^u ≤ u + e^{u²}`;
* `mgf_cb_le`: for the centred Bernoulli variable `a = b - p`,
  `E e^{c a} ≤ e^{c²}` (because `E a = 0` and `|a| ≤ 1`);
* `mgf_bernMat_le`: by independence, `E exp(∑ c_ij a_ij) ≤ exp(∑ c_ij²)`;
* `prob_bilinear_ge_le`: Markov's inequality, `P{∑ c_ij a_ij ≥ u} ≤ e^{-u²/4}`
  when `∑ c_ij² ≤ 1`;
* `spectral_event`: the union bound over the two quarter-nets of
  `Nets.exists_quarter_nets`: with probability at least
  `1 - 9^n 9^m e^{-K²/4}`, `‖A x‖ ≤ 2 K ‖x‖` for all `x`;
* `spectral_event_plain`: the case `m = n - 1`, `K = 6 √n`, in terms of
  `l2norm`; this is the form used in the proof of Proposition 3.6;
* `spectralNormBernoulli_holds`.
-/

namespace Tikhomirov.Compressible

open Finset

noncomputable section

/-- `e^u ≤ u + e^{u²}` for every real `u`. -/
theorem exp_le_add_exp_sq (u : ℝ) : Real.exp u ≤ u + Real.exp (u ^ 2) := by
  have h2 : u ^ 2 + 1 ≤ Real.exp (u ^ 2) := Real.add_one_le_exp _
  by_cases h1 : |u| ≤ 1
  · have h := Real.abs_exp_sub_one_sub_id_le h1
    have h3 := (abs_le.mp h).2
    linarith
  · rw [not_le] at h1
    rcases le_or_gt 0 u with hu | hu
    · rw [abs_of_nonneg hu] at h1
      have h3 : u ≤ u ^ 2 := by nlinarith
      have h4 : Real.exp u ≤ Real.exp (u ^ 2) := Real.exp_le_exp.mpr h3
      linarith
    · rw [abs_of_neg hu] at h1
      have h3 : Real.exp u ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr hu.le
      have h4 : 0 ≤ u ^ 2 + u := by nlinarith
      linarith

/-- The centred Bernoulli value `b - p`. -/
def cb (p : ℝ) (b : Bool) : ℝ := bit b - p

theorem sum_bern_cb (p : ℝ) : ∑ b, bern p b * cb p b = 0 := by
  have h : ∑ b, bern p b * cb p b = p * (1 - p) + (1 - p) * (0 - p) := by
    rw [Fintype.sum_bool]
    rfl
  rw [h]
  ring

theorem cb_sq_le_one {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : cb p b ^ 2 ≤ 1 := by
  cases b
  · have h : cb p false = 0 - p := rfl
    rw [h]
    nlinarith
  · have h : cb p true = 1 - p := rfl
    rw [h]
    nlinarith

/-- The exponential moment of one centred Bernoulli variable:
`E e^{c (b - p)} ≤ e^{c²}`. -/
theorem mgf_cb_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (c : ℝ) :
    ∑ b, bern p b * Real.exp (c * cb p b) ≤ Real.exp (c ^ 2) := by
  have hpt : ∀ b, bern p b * Real.exp (c * cb p b)
      ≤ c * (bern p b * cb p b) + bern p b * Real.exp (c ^ 2) := by
    intro b
    have hb := bern_nonneg h0 h1 b
    have h2 : Real.exp (c * cb p b) ≤ c * cb p b + Real.exp ((c * cb p b) ^ 2) :=
      exp_le_add_exp_sq _
    have h3 : Real.exp ((c * cb p b) ^ 2) ≤ Real.exp (c ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg c) (cb_sq_le_one h0 h1 b)
    calc bern p b * Real.exp (c * cb p b)
        ≤ bern p b * (c * cb p b + Real.exp (c ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) hb
      _ = c * (bern p b * cb p b) + bern p b * Real.exp (c ^ 2) := by ring
  calc ∑ b, bern p b * Real.exp (c * cb p b)
      ≤ ∑ b, (c * (bern p b * cb p b) + bern p b * Real.exp (c ^ 2)) :=
        sum_le_sum fun b _ => hpt b
    _ = Real.exp (c ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, sum_bern_cb, mul_zero, zero_add, ← sum_mul, sum_bern,
          one_mul]

section Product

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Exponential moment of a linear form in one row. -/
theorem mgf_row_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (c : κ → ℝ) :
    ∑ v : κ → Bool, piW (fun _ : κ => bern p) v * Real.exp (∑ j, c j * cb p (v j))
      ≤ Real.exp (∑ j, c j ^ 2) := by
  have h : ∑ v : κ → Bool, piW (fun _ : κ => bern p) v * ∏ j, Real.exp (c j * cb p (v j))
      = ∏ j, ∑ b, bern p b * Real.exp (c j * cb p b) :=
    sum_piW_mul_prod (fun _ : κ => bern p) (fun j b => Real.exp (c j * cb p b))
  calc ∑ v : κ → Bool, piW (fun _ : κ => bern p) v * Real.exp (∑ j, c j * cb p (v j))
      = ∑ v : κ → Bool, piW (fun _ : κ => bern p) v * ∏ j, Real.exp (c j * cb p (v j)) :=
        sum_congr rfl fun v _ => by rw [Real.exp_sum]
    _ = ∏ j, ∑ b, bern p b * Real.exp (c j * cb p b) := h
    _ ≤ ∏ j, Real.exp (c j ^ 2) :=
        prod_le_prod₀
          (fun j _ => sum_nonneg fun b _ =>
            mul_nonneg (bern_nonneg h0 h1 b) (Real.exp_pos _).le)
          (fun j _ => mgf_cb_le h0 h1 (c j))
    _ = Real.exp (∑ j, c j ^ 2) := (Real.exp_sum _ _).symm

/-- Exponential moment of a linear form in the entries of the centred
Bernoulli matrix: `E exp(∑ c_ij (b_ij - p)) ≤ exp(∑ c_ij²)`. -/
theorem mgf_bernMat_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (c : ι → κ → ℝ) :
    ∑ M : ι → κ → Bool, bernMat p ι κ M * Real.exp (∑ i, ∑ j, c i j * cb p (M i j))
      ≤ Real.exp (∑ i, ∑ j, c i j ^ 2) := by
  have h : ∑ M : ι → κ → Bool, piW (fun _ : ι => piW fun _ : κ => bern p) M *
        ∏ i, Real.exp (∑ j, c i j * cb p (M i j))
      = ∏ i, ∑ v : κ → Bool, piW (fun _ : κ => bern p) v * Real.exp (∑ j, c i j * cb p (v j)) :=
    sum_piW_mul_prod (fun _ : ι => piW fun _ : κ => bern p)
      (fun i v => Real.exp (∑ j, c i j * cb p (v j)))
  calc ∑ M : ι → κ → Bool, bernMat p ι κ M * Real.exp (∑ i, ∑ j, c i j * cb p (M i j))
      = ∑ M : ι → κ → Bool, piW (fun _ : ι => piW fun _ : κ => bern p) M *
          ∏ i, Real.exp (∑ j, c i j * cb p (M i j)) :=
        sum_congr rfl fun M _ => by
          rw [Real.exp_sum]
          rfl
    _ = ∏ i, ∑ v : κ → Bool, piW (fun _ : κ => bern p) v *
          Real.exp (∑ j, c i j * cb p (v j)) := h
    _ ≤ ∏ i, Real.exp (∑ j, c i j ^ 2) :=
        prod_le_prod₀
          (fun i _ => sum_nonneg fun v _ =>
            mul_nonneg (piW_nonneg (fun _ => bern_nonneg h0 h1) v) (Real.exp_pos _).le)
          (fun i _ => mgf_row_le h0 h1 (c i))
    _ = Real.exp (∑ i, ∑ j, c i j ^ 2) := (Real.exp_sum _ _).symm

/-- Chernoff bound for a linear form in the entries of the centred Bernoulli
matrix: `P{∑ c_ij (b_ij - p) ≥ u} ≤ e^{-u²/4}` when `∑ c_ij² ≤ 1`, `u ≥ 0`. -/
theorem prob_bilinear_ge_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (c : ι → κ → ℝ)
    (hc : ∑ i, ∑ j, c i j ^ 2 ≤ 1) {u : ℝ} (hu : 0 ≤ u) :
    prob (bernMat p ι κ) (fun M => u ≤ ∑ i, ∑ j, c i j * cb p (M i j))
      ≤ Real.exp (-(u ^ 2 / 4)) := by
  have hlaw := isLaw_bernMat h0 h1 ι κ
  have hS : ∀ M : ι → κ → Bool, ∑ i, ∑ j, u / 2 * c i j * cb p (M i j)
      = u / 2 * ∑ i, ∑ j, c i j * cb p (M i j) := by
    intro M
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hpt : ∀ M : ι → κ → Bool, ind (u ≤ ∑ i, ∑ j, c i j * cb p (M i j))
      ≤ Real.exp (-(u ^ 2 / 2)) * Real.exp (∑ i, ∑ j, u / 2 * c i j * cb p (M i j)) := by
    intro M
    refine ind_le_of_imp (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) fun hM => ?_
    rw [← Real.exp_add, hS]
    refine Real.one_le_exp ?_
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hM)]
  have hsq : ∑ i, ∑ j, (u / 2 * c i j) ^ 2 = u ^ 2 / 4 * ∑ i, ∑ j, c i j ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  calc prob (bernMat p ι κ) (fun M => u ≤ ∑ i, ∑ j, c i j * cb p (M i j))
      ≤ expect (bernMat p ι κ) (fun M =>
          Real.exp (-(u ^ 2 / 2)) * Real.exp (∑ i, ∑ j, u / 2 * c i j * cb p (M i j))) :=
        prob_le_expect hlaw.nonneg hpt
    _ = Real.exp (-(u ^ 2 / 2)) * ∑ M : ι → κ → Bool, bernMat p ι κ M *
          Real.exp (∑ i, ∑ j, u / 2 * c i j * cb p (M i j)) := by
        unfold expect
        rw [mul_sum]
        exact sum_congr rfl fun M _ => by ring
    _ ≤ Real.exp (-(u ^ 2 / 2)) * Real.exp (∑ i, ∑ j, (u / 2 * c i j) ^ 2) :=
        mul_le_mul_of_nonneg_left (mgf_bernMat_le h0 h1 fun i j => u / 2 * c i j)
          (Real.exp_pos _).le
    _ ≤ Real.exp (-(u ^ 2 / 4)) := by
        rw [← Real.exp_add, hsq]
        refine Real.exp_le_exp.mpr ?_
        nlinarith [mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ u ^ 2 / 4)]

end Product

theorem sum_sq_eq_one_of_norm {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (hy : ‖y‖ = 1) :
    ∑ j, y j ^ 2 = 1 := by
  rw [← EuclideanSpace.real_norm_sq_eq, hy, one_pow]

/-- For unit vectors `y`, `z`: `P{⟨(B - p 1 1ᵀ) y, z⟩ ≥ K} ≤ e^{-K²/4}`. -/
theorem prob_inner_ge_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {m n : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (y : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m)) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) :
    prob (bernMat p (Fin m) (Fin n))
        (fun M => K ≤ inner ℝ (Matrix.toEuclideanLin (shiftMat (-p) M) y) z)
      ≤ Real.exp (-(K ^ 2 / 4)) := by
  have hc : ∑ i, ∑ j, (z i * y j) ^ 2 ≤ 1 := by
    have h : ∑ i, ∑ j, (z i * y j) ^ 2 = (∑ i, z i ^ 2) * ∑ j, y j ^ 2 := by
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have h' : ∑ i, ∑ j, (z i * y j) ^ 2 = 1 := by
      rw [h, sum_sq_eq_one_of_norm y hy, sum_sq_eq_one_of_norm z hz, mul_one]
    exact h'.le
  have h : prob (bernMat p (Fin m) (Fin n))
        (fun M => K ≤ ∑ i, ∑ j, z i * y j * cb p (M i j))
      ≤ Real.exp (-(K ^ 2 / 4)) :=
    prob_bilinear_ge_le h0 h1 (fun i j => z i * y j) hc hK
  refine le_of_eq_of_le (prob_congr _ fun M => ?_) h
  have hsum : ∑ i, ∑ j, z i * shiftMat (-p) M i j * y j
      = ∑ i, ∑ j, z i * y j * cb p (M i j) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      have e : shiftMat (-p) M i j = cb p (M i j) := (sub_eq_add_neg (bit (M i j)) p).symm
      rw [e]
      ring
  rw [Nets.inner_toEuclideanLin_eq_sum, hsum]

/-- **Norm of the centred Bernoulli matrix, general form.** For the `m × n`
matrix `B` with independent Bernoulli(`p`) entries and `K ≥ 0`, with
probability at least `1 - 9^n 9^m e^{-K²/4}`,
`‖(B - p 1 1ᵀ) x‖₂ ≤ 2 K ‖x‖₂` for all `x`. -/
theorem spectral_event {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (m n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    1 - (9 : ℝ) ^ n * 9 ^ m * Real.exp (-(K ^ 2 / 4)) ≤
      prob (bernMat p (Fin m) (Fin n)) (fun M => ∀ x : EuclideanSpace ℝ (Fin n),
        ‖Matrix.toEuclideanLin (shiftMat (-p) M) x‖ ≤ 2 * K * ‖x‖) := by
  classical
  obtain ⟨N, Mn, hN1, hM1, hNc, hMc, hnet⟩ := Nets.exists_quarter_nets m n
  have hlaw := isLaw_bernMat h0 h1 (Fin m) (Fin n)
  have hgood : ∀ M : Fin m → Fin n → Bool,
      ¬(∃ q ∈ N ×ˢ Mn, K ≤ inner ℝ (Matrix.toEuclideanLin (shiftMat (-p) M) q.1) q.2) →
      ∀ x : EuclideanSpace ℝ (Fin n),
        ‖Matrix.toEuclideanLin (shiftMat (-p) M) x‖ ≤ 2 * K * ‖x‖ := by
    intro M hM
    refine (hnet (shiftMat (-p) M) K hK fun y hy z hz => ?_).1
    by_contra hcon
    exact hM ⟨(y, z), mem_product.mpr ⟨hy, hz⟩, (not_le.mp hcon).le⟩
  have hbad : prob (bernMat p (Fin m) (Fin n))
        (fun M => ∃ q ∈ N ×ˢ Mn, K ≤ inner ℝ (Matrix.toEuclideanLin (shiftMat (-p) M) q.1) q.2)
      ≤ (9 : ℝ) ^ n * 9 ^ m * Real.exp (-(K ^ 2 / 4)) := by
    have hNc' : (N.card : ℝ) ≤ 9 ^ n := by exact_mod_cast hNc
    have hMc' : (Mn.card : ℝ) ≤ 9 ^ m := by exact_mod_cast hMc
    calc prob (bernMat p (Fin m) (Fin n))
          (fun M => ∃ q ∈ N ×ˢ Mn,
            K ≤ inner ℝ (Matrix.toEuclideanLin (shiftMat (-p) M) q.1) q.2)
        ≤ ∑ q ∈ N ×ˢ Mn, prob (bernMat p (Fin m) (Fin n))
            (fun M => K ≤ inner ℝ (Matrix.toEuclideanLin (shiftMat (-p) M) q.1) q.2) :=
          prob_exists_le hlaw.nonneg _ _
      _ ≤ ∑ _q ∈ N ×ˢ Mn, Real.exp (-(K ^ 2 / 4)) :=
          sum_le_sum fun q hq =>
            prob_inner_ge_le h0 h1 hK q.1 q.2 (hN1 _ (mem_product.mp hq).1)
              (hM1 _ (mem_product.mp hq).2)
      _ = (N.card : ℝ) * (Mn.card : ℝ) * Real.exp (-(K ^ 2 / 4)) := by
          rw [sum_const, card_product, nsmul_eq_mul, Nat.cast_mul]
      _ ≤ (9 : ℝ) ^ n * 9 ^ m * Real.exp (-(K ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hNc' hMc' (Nat.cast_nonneg _) (by positivity)) (Real.exp_pos _).le
  have hnot : prob (bernMat p (Fin m) (Fin n))
        (fun M => ¬∃ q ∈ N ×ˢ Mn,
          K ≤ inner ℝ (Matrix.toEuclideanLin (shiftMat (-p) M) q.1) q.2)
      = 1 - prob (bernMat p (Fin m) (Fin n))
        (fun M => ∃ q ∈ N ×ˢ Mn,
          K ≤ inner ℝ (Matrix.toEuclideanLin (shiftMat (-p) M) q.1) q.2) :=
    hlaw.prob_not _
  have hmono := prob_mono hlaw.nonneg hgood
  linarith

theorem exp_neg_nine_le : Real.exp (-9) ≤ 1 / 162 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp 1
    linarith
  have h9 : Real.exp 9 = Real.exp 1 ^ 9 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have h162 : (162 : ℝ) ≤ Real.exp 9 := by
    rw [h9]
    calc (162 : ℝ) ≤ 2 ^ 9 := by norm_num
      _ ≤ Real.exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) h2 9
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h162

/-- **Norm of the centred Bernoulli matrix, the form used for
Proposition 3.6.** For `n ≥ 1`, with probability at least `1 - 2^{-n}`,
`‖(B_n^1(p) - p 1 1ᵀ) x‖₂ ≤ 12 √n ‖x‖₂` for all `x ∈ ℝⁿ`. -/
theorem spectral_event_plain {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) :
    1 - (1 / 2 : ℝ) ^ n ≤
      prob (bernMat p (Fin (n - 1)) (Fin n)) (fun M => ∀ x : Fin n → ℝ,
        l2norm ((shiftMat (-p) M).mulVec x) ≤ 12 * Real.sqrt n * l2norm x) := by
  have h := spectral_event h0 h1 (n - 1) n (K := 6 * Real.sqrt n)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hlaw := isLaw_bernMat h0 h1 (Fin (n - 1)) (Fin n)
  have hnum : (9 : ℝ) ^ n * 9 ^ (n - 1) * Real.exp (-((6 * Real.sqrt n) ^ 2 / 4))
      ≤ (1 / 2) ^ n := by
    have e1 : (6 * Real.sqrt n) ^ 2 / 4 = n * 9 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      ring
    have e2 : Real.exp (-((n : ℝ) * 9)) = Real.exp (-9) ^ n := by
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    rw [e1, e2]
    have h9 : (9 : ℝ) ^ (n - 1) ≤ 9 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)
    calc (9 : ℝ) ^ n * 9 ^ (n - 1) * Real.exp (-9) ^ n
        ≤ 9 ^ n * 9 ^ n * (1 / 162) ^ n :=
          mul_le_mul (mul_le_mul_of_nonneg_left h9 (by positivity))
            (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_nine_le n) (by positivity)
            (by positivity)
      _ = (1 / 2) ^ n := by
          rw [← mul_pow, ← mul_pow]
          norm_num
  have hmono : prob (bernMat p (Fin (n - 1)) (Fin n)) (fun M =>
        ∀ x : EuclideanSpace ℝ (Fin n),
          ‖Matrix.toEuclideanLin (shiftMat (-p) M) x‖ ≤ 2 * (6 * Real.sqrt n) * ‖x‖)
      ≤ prob (bernMat p (Fin (n - 1)) (Fin n)) (fun M => ∀ x : Fin n → ℝ,
        l2norm ((shiftMat (-p) M).mulVec x) ≤ 12 * Real.sqrt n * l2norm x) := by
    refine prob_mono hlaw.nonneg fun M hM x => ?_
    have h3 := hM (WithLp.toLp 2 x)
    rw [l2norm_mulVec_eq, l2norm_eq_norm]
    calc ‖Matrix.toEuclideanLin (shiftMat (-p) M) (WithLp.toLp 2 x)‖
        ≤ 2 * (6 * Real.sqrt n) * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := h3
      _ = 12 * Real.sqrt n * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := by ring
  linarith

/-- The instance of Lemma 3.4 used by the paper (TeX 439-442, 1989-1991), with
`C = 12`. -/
theorem spectralNormBernoulli_holds : Statements.spectralNormBernoulli := by
  intro p hp0 hp1
  refine ⟨12, by norm_num, fun n hn => ?_⟩
  have hp1' : p ≤ 1 := by linarith
  have h := spectral_event_plain hp0.le hp1' n
  have hlaw := isLaw_bernMat hp0.le hp1' (Fin (n - 1)) (Fin n)
  refine h.trans (prob_mono hlaw.nonneg fun M hM => ?_)
  unfold opNorm
  refine csSup_le ((sphere_nonempty (by omega)).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have h3 := hM x
  rw [mem_sphere_iff.mp hx, mul_one] at h3
  exact h3

end

end Tikhomirov.Compressible
