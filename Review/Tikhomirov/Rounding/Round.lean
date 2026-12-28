module

public import Review.Tikhomirov.Rounding.Moments

@[expose] public section

/-!
# Randomized rounding: the law and its second moment

The random vector `ỹ = (ξ_1, …, ξ_n)` of the proof of Lemma 5.3 (TeX
1633-1639): `ξ_i` takes the values `⌊y_i⌋` and `⌊y_i⌋ + 1` with probabilities
`⌊y_i⌋ + 1 - y_i` and `y_i - ⌊y_i⌋`, independently. An outcome is a vector of
bits `ω : Fin n → Bool` (`ω i` says whether `y_i` is rounded up), with the
product weight `rndW y = piW fun i => bern (Int.fract (y i))`; the rounded
vector is `rnd y ω`. The Bernoulli vector `b` of the lemma lives on a second
copy of `Fin n → Bool`, so `ỹ` and `b` are independent by construction, and
integrating over both is an iterated finite sum.

Main facts: `abs_sub_rnd_le` (`‖y - ỹ‖_∞ ≤ 1` for every outcome),
`sum_rndW_sq_le` (the second moment of `∑ v_i (y_i - ξ_i)` is at most `n / 4`
for every `v ∈ {0,1}^n`, TeX 1644-1645) and its Chebyshev form
`prob_rnd_far_le` (TeX 1646-1649).
-/

namespace Tikhomirov.Rounding

open Finset

noncomputable section

theorem bern_true (p : ℝ) : bern p true = p := by simp [bern]

theorem bern_false (p : ℝ) : bern p false = 1 - p := by simp [bern]

theorem bit_true : bit true = 1 := by simp [bit]

theorem bit_false : bit false = 0 := by simp [bit]

theorem bsum_true {ι : Type*} [Fintype ι] (x : ι → ℝ) : bsum x (fun _ => true) = ∑ i, x i := by
  unfold bsum
  exact sum_congr rfl fun i _ => by rw [bit_true, one_mul]

variable {n : ℕ}

/-- The rounding of `y` at the outcome `ω`: coordinate `i` is `⌊y_i⌋ + 1` if
`ω i` and `⌊y_i⌋` otherwise. -/
def rnd (y : Fin n → ℝ) (ω : Fin n → Bool) (i : Fin n) : ℤ :=
  ⌊y i⌋ + if ω i then 1 else 0

/-- The law of the rounding bits: independent, the `i`-th bit is `true` with
probability `y_i - ⌊y_i⌋`. -/
def rndW (y : Fin n → ℝ) : (Fin n → Bool) → ℝ :=
  piW fun i => bern (Int.fract (y i))

/-- The rounding error `a - ξ` of one coordinate, as a function of its bit. -/
def dev (a : ℝ) (b : Bool) : ℝ := Int.fract a - bit b

theorem isLaw_rndW (y : Fin n → ℝ) : IsLaw (rndW y) :=
  IsLaw.pi fun _ => isLaw_bern (Int.fract_nonneg _) (Int.fract_lt_one _).le

theorem sub_rnd (y : Fin n → ℝ) (ω : Fin n → Bool) (i : Fin n) :
    y i - (rnd y ω i : ℝ) = dev (y i) (ω i) := by
  have hc : (((if ω i then 1 else 0 : ℤ)) : ℝ) = bit (ω i) := by
    cases ω i <;> simp [bit]
  unfold rnd dev
  rw [Int.cast_add, hc, ← Int.self_sub_floor]
  ring

theorem abs_dev_le_one (a : ℝ) (b : Bool) : |dev a b| ≤ 1 := by
  have h0 := Int.fract_nonneg a
  have h1 := Int.fract_lt_one a
  unfold dev
  cases b
  · rw [bit_false]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [bit_true]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `‖y - ỹ‖_∞ ≤ 1` for every outcome of the rounding (TeX 1638-1639). -/
theorem abs_sub_rnd_le (y : Fin n → ℝ) (ω : Fin n → Bool) (i : Fin n) :
    |y i - (rnd y ω i : ℝ)| ≤ 1 := by
  rw [sub_rnd]
  exact abs_dev_le_one _ _

/-- The rounding error of one coordinate has mean zero (`E ξ_i = y_i`,
TeX 1637). -/
theorem sum_bern_dev (a c : ℝ) : ∑ b, bern (Int.fract a) b * (c * dev a b) = 0 := by
  rw [Fintype.sum_bool, bern_true, bern_false]
  unfold dev
  rw [bit_true, bit_false]
  ring

/-- The second moment of the rounding error of one coordinate, multiplied by a
coefficient `c ∈ {0, 1}`, is at most `1/4` (TeX 1644-1645). -/
theorem sum_bern_dev_sq_le (a : ℝ) (v : Bool) :
    ∑ b, bern (Int.fract a) b * (bit v * dev a b) ^ 2 ≤ 1 / 4 := by
  have h0 := Int.fract_nonneg a
  have h1 := Int.fract_lt_one a
  rw [Fintype.sum_bool, bern_true, bern_false]
  unfold dev
  rw [bit_true, bit_false]
  cases v
  · rw [bit_false]
    norm_num
  · rw [bit_true]
    nlinarith [sq_nonneg (Int.fract a - 1 / 2)]

/-- `∑ v_i y_i - ∑ v_i ξ_i` as a sum of the coordinate errors. -/
theorem bsum_sub_bsum_rnd (y : Fin n → ℝ) (ω v : Fin n → Bool) :
    bsum y v - bsum (fun i => (rnd y ω i : ℝ)) v = ∑ i, bit (v i) * dev (y i) (ω i) := by
  unfold bsum
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [← sub_rnd]; ring

/-- The second moment of `∑ v_i (y_i - ξ_i)` is at most `n / 4`, for every
`v ∈ {0,1}^n` (TeX 1644-1645). -/
theorem sum_rndW_sq_le (y : Fin n → ℝ) (v : Fin n → Bool) :
    ∑ ω, rndW y ω * (bsum y v - bsum (fun i => (rnd y ω i : ℝ)) v) ^ 2 ≤ (n : ℝ) / 4 := by
  have h1 : ∑ ω, rndW y ω * (bsum y v - bsum (fun i => (rnd y ω i : ℝ)) v) ^ 2
      = ∑ ω : Fin n → Bool, piW (fun i => bern (Int.fract (y i))) ω *
          (∑ i, bit (v i) * dev (y i) (ω i)) ^ 2 :=
    sum_congr rfl fun ω _ => by rw [bsum_sub_bsum_rnd]; rfl
  rw [h1, sum_piW_sq_sum (μ := fun i : Fin n => bern (Int.fract (y i)))
    (fun _ => sum_bern _) (fun i b => bit (v i) * dev (y i) b)
    (fun i => sum_bern_dev (y i) (bit (v i)))]
  calc ∑ i : Fin n, ∑ b, bern (Int.fract (y i)) b * (bit (v i) * dev (y i) b) ^ 2
      ≤ ∑ _i : Fin n, (1 / 4 : ℝ) := sum_le_sum fun i _ => sum_bern_dev_sq_le (y i) (v i)
    _ = (n : ℝ) / 4 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Chebyshev for the rounding error (TeX 1646-1649): for `w > 0` and every
`v ∈ {0,1}^n`, `P{|∑ v_i (y_i - ξ_i)| ≥ w} ≤ n / (4 w²)`. -/
theorem prob_rnd_far_le (y : Fin n → ℝ) (v : Fin n → Bool) {w : ℝ} (hw : 0 < w) :
    prob (rndW y) (fun ω => w ≤ |bsum y v - bsum (fun i => (rnd y ω i : ℝ)) v|)
      ≤ (n : ℝ) / (4 * w ^ 2) := by
  refine (prob_abs_ge_le (isLaw_rndW y).nonneg _ hw).trans ?_
  rw [← div_div]
  exact div_le_div_of_nonneg_right (sum_rndW_sq_le y v) (pow_pos hw 2).le

end

end Tikhomirov.Rounding
