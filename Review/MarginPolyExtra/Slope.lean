module

public import Review.MarginPolyExtra.Central

@[expose] public section

/-! # Quantitative comparison with the expected column mass -/

noncomputable section
namespace MarginPoly.Sharp
open Finset MarginCost MarginGood MeasureTheory
open scoped Real Classical

def cost (η : ℝ) := 1000000 / η
def slope (p : ℝ) (n : ℕ) := p * (1 - p) - 2 / n
def ratio (n j : ℕ) : ℝ := if j = n then 1 else 4

variable {n d j : ℕ} {η p v w u : ℝ}

lemma ratio_pos (n j : ℕ) : 0 < ratio n j := by unfold ratio; split <;> norm_num

lemma weight_ratio (hn : 0 < n) (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (hj : 0.16 * n ≤ (j : ℝ)) :
    (width p j)⁻¹ ≤ ratio n j * (width p n)⁻¹ := by
  by_cases e : j = n
  · simp [e, ratio]
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have j0 : 0 < j := Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) hj)
  have wj := width_pos hη p1 p2 j0
  have wn := width_pos hη p1 p2 hn
  rw [ratio, ite_eq_right e, ← div_eq_mul_inv, le_div_iff₀ wn, inv_mul_le_iff₀ wj]
  have v := variance_lower hη p1 p2
  have v0 : 0 < p * (1 - p) := lt_of_lt_of_le (by positivity) v
  unfold width
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity), mul_assoc (2 * π * (p * (1 - p)))]
  have m : (n : ℝ) ≤ j * (4 : ℝ) ^ 2 := by linarith
  exact mul_le_mul_of_nonneg_left m (by positivity)

lemma compare_J (hw : 0 < w) (hu : w ≤ u) :
    J w ≤ Real.exp (16384 / w + (u - w) / w) * (√(2 * π * u))⁻¹ := by
  have u0 := hw.trans_le hu
  have z := Real.pi_pos
  have e : (√(2 * π * w))⁻¹ ≤ (u / w) * (√(2 * π * u))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
      Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    exact hu
  have a : u / w ≤ Real.exp ((u - w) / w) := by
    rw [show u / w = (u - w) / w + 1 by field_simp; ring]
    exact Real.add_one_le_exp _
  rw [Real.exp_add, mul_assoc]
  exact (J_sharp hw).trans (mul_le_mul_of_nonneg_left
    (e.trans (mul_le_mul_of_nonneg_right a (by positivity))) (by positivity))

lemma slope_pos (hn : 0 < n) (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (large : 8 ≤ η * n) : η / 4 ≤ slope p n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : 2 / (n : ℝ) ≤ η / 4 := (div_le_iff₀ n0).2 (by linarith)
  unfold slope
  linarith [variance_lower hη p1 p2]

lemma J_side (hn : 0 < n) (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (hd : (d : ℝ) = p * n) (large : 8 ≤ η * n) (hj : 0.16 * n ≤ (j : ℝ)) (jn : j ≤ n) :
    J (slope p n * j) ≤ Real.exp (cost η / n) * (ratio n j * mass p n d) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have j0 : (0 : ℝ) < j := lt_of_lt_of_le (by positivity) hj
  have jn' : (j : ℝ) ≤ n := by exact_mod_cast jn
  let w := slope p n * j
  let u := p * (1 - p) * j
  have lb : η * n / 25 ≤ w := by
    have := mul_le_mul (slope_pos hn hη p1 p2 large) hj (by positivity) ((show 0 < η / 4 by positivity).le.trans (slope_pos hn hη p1 p2 large))
    unfold w; linarith
  have w0 : 0 < w := lt_of_lt_of_le (by positivity) lb
  have eq : u - w = 2 * j / n := by unfold u w slope; ring
  have lo : w ≤ u := by linarith [show 0 < 2 * (j : ℝ) / n by positivity]
  have diff : u - w ≤ 2 := by rw [eq, div_le_iff₀ n0]; linarith
  have inc : 16384 / w + (u - w) / w + (2 / η) / n ≤ cost η / n := by
    have a : 16384 / w + (u - w) / w ≤ 16386 / (η * n / 25) := by
      rw [← add_div]
      exact (div_le_div_of_nonneg_right (show 16384 + (u - w) ≤ 16386 by linarith) w0.le).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) lb)
    refine (add_le_add a le_rfl).trans ?_
    unfold cost
    field_simp
    norm_num
  have rel : (√(2 * π * u))⁻¹ ≤ ratio n j * (width p n)⁻¹ := by
    rw [show 2 * π * u = 2 * π * (p * (1 - p)) * j by unfold u; ring]
    exact weight_ratio hn hη p1 p2 hj
  have ra := ratio_pos n j
  have m0 := mass_pos hη p1 p2 hd
  refine (compare_J w0 lo).trans ?_
  calc _ ≤ Real.exp (16384 / w + (u - w) / w) *
            (ratio n j * (Real.exp (2 / η / n) * mass p n d)) :=
          mul_le_mul_of_nonneg_left (rel.trans (mul_le_mul_of_nonneg_left
            (mass_width hn hη p1 p2 hd) ra.le)) (by positivity)
    _ = Real.exp (16384 / w + (u - w) / w + 2 / η / n) * (ratio n j * mass p n d) := by
          rw [Real.exp_add _ (2 / η / n)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 inc) (by positivity)

lemma J_radial {a : ℝ} (hn : 0 < n) (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (hd : (d : ℝ) = p * n) (a1 : (n : ℝ) / 2 ≤ a) (a2 : a ≤ n) :
    J (p * (1 - p) * a) ≤ Real.exp (cost η / n + 2 / n * (n - a)) * mass p n d := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) a1
  have v := variance_lower hη p1 p2
  have v0 : 0 < p * (1 - p) := lt_of_lt_of_le (by positivity) v
  let w := p * (1 - p) * a
  let u := p * (1 - p) * n
  have w0 : 0 < w := by unfold w; positivity
  have lo : w ≤ u := mul_le_mul_of_nonneg_left a2 v0.le
  have lb : η * n / 4 ≤ w := by
    have := mul_le_mul v a1 (by positivity) (by positivity)
    unfold w; linarith
  have inc : 16384 / w + (u - w) / w + (2 / η) / n ≤ cost η / n + 2 / n * (n - a) := by
    have l : 16384 / w + (2 / η) / n ≤ cost η / n := by
      refine (add_le_add (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 16384)
        (by positivity) lb) le_rfl).trans ?_
      unfold cost; field_simp; norm_num
    have b : (u - w) / w ≤ 2 / n * (n - a) := by
      rw [div_le_iff₀ w0]
      have eq : u - w = p * (1 - p) * (n - a) := by unfold u w; ring
      rw [eq]
      calc _ ≤ p * (1 - p) * (n - a) * (2 / n * a) := le_mul_of_one_le_right
                (mul_nonneg v0.le (sub_nonneg.2 a2)) (by rw [div_mul_eq_mul_div, le_div_iff₀ n0]; linarith)
        _ = _ := by unfold w; ring
    linarith
  have a' := compare_J w0 lo
  rw [show 2 * π * u = 2 * π * (p * (1 - p)) * n by unfold u; ring] at a'
  have m0 := mass_pos hη p1 p2 hd
  refine a'.trans ?_
  calc _ ≤ Real.exp (16384 / w + (u - w) / w) * (Real.exp (2 / η / n) * mass p n d) :=
          mul_le_mul_of_nonneg_left (mass_width hn hη p1 p2 hd) (by positivity)
    _ ≤ _ := by rw [← mul_assoc, ← Real.exp_add]; gcongr

end MarginPoly.Sharp
