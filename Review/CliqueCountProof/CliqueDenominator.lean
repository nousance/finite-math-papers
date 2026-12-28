module

public import Review.CliqueCountProof.CliqueRefined
public import Review.CliqueCountProof.CliqueLimit

@[expose] public section
/-!
# The effective denominator differs from log log n minus log log log n by a bounded amount
-/
noncomputable section
namespace CliqueCounts.Window
open Finset
open scoped Classical

/-- The definition makes the remainder explicit in the reciprocal scale. -/
def Accurate (L U V d : ℝ) : Prop :=
  0 < d ∧ |L^2/(2*d) - (U-V)| ≤ 512

private lemma lower {U L c K d : ℝ} (hu : 8192 ≤ U) (hl : U^2 ≤ L)
    (hc : 0 < c) (hle : c ≤ U) (hk : K*U ≤ 8*L)
    (hd : (L-12*K)^2/(2*(c+11)) - 3 ≤ d) :
    L^2*(U-204) ≤ 2*d*(c+11)*U := by
  have lp : 1 ≤ L := by nlinarith
  have up : 0 < U := by linarith
  have e := (div_le_iff₀ (by positivity : 0 < 2*(c+11))).mp (sub_le_iff_le_add.mp hd)
  have e' := mul_le_mul_of_nonneg_right e up.le
  have a : K*L*U ≤ 8*L^2 := by nlinarith [mul_le_mul_of_nonneg_right hk (show 0 ≤ L by linarith)]
  have b : (c+11)*U ≤ 2*L^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hle up.le]
  linarith [mul_nonneg (sq_nonneg K) up.le]

private lemma upper_cost {U L c N e d : ℝ} (hu : 8192 ≤ U) (hl : U^2 ≤ L)
    (hc : 0 < c) (hle : c ≤ U) (hn : 0 ≤ N) (hs : N ≤ L+1) (he : e*U ≤ 8*L)
    (hd : d ≤ N*(N+c+2*e)/(2*c)+32*N) :
    2*d*c*U ≤ L^2*(U+200) := by
  have lp : 1 ≤ L := by nlinarith
  have up : 0 < U := by linarith
  have h := (le_div_iff₀ (by positivity : 0 < 2*c)).mp (sub_le_iff_le_add.mpr hd)
  have h' := mul_le_mul_of_nonneg_right h up.le
  have a : N^2*U ≤ L^2*U + 3*L^2 := by
    have x : U ≤ L := by nlinarith
    have t := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hs 2) up.le
    nlinarith [mul_le_mul_of_nonneg_right x (show 0 ≤ L by linarith)]
  have b : (65*c+2*e)*U ≤ 81*L := by nlinarith [mul_le_mul_of_nonneg_right hle up.le]
  have z := mul_le_mul_of_nonneg_left b hn
  nlinarith [mul_le_mul_of_nonneg_right (show N ≤ 2*L by linarith) (show 0 ≤ L by linarith)]

theorem accurate_of_estimates {U V L c K N e d : ℝ}
    (hu : 8192 ≤ U) (hl : U^2 ≤ L) (hv : 0 ≤ V)
    (hc : 0 < c) (hlo : c ≤ U-V) (hhi : U-V ≤ c+1)
    (hk : K*U ≤ 8*L) (hn : 0 ≤ N) (hs : N ≤ L+1) (he : e*U ≤ 8*L)
    (hd : (L-12*K)^2/(2*(c+11)) - 3 ≤ d) (hd' : d ≤ N*(N+c+2*e)/(2*c)+32*N) :
    Accurate L U V d := by
  have lp : 0 < L := by nlinarith
  have up : 0 < U := by linarith
  have a := lower hu hl hc (by linarith) hk hd
  have b := upper_cost hu hl hc (by linarith) hn hs he hd'
  have dp : 0 < d := by
    by_contra! h
    have z : 2*d*(c+11)*U ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h) (by positivity)) up.le
    exact (not_lt_of_ge (a.trans z)) (mul_pos (sq_pos_of_pos lp) (by linarith))
  refine ⟨dp,abs_le.mpr ⟨?_,?_⟩⟩
  · rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)]
    have z : (U-V-512)*(U+200) ≤ c*U := by
      nlinarith [mul_le_mul_of_nonneg_right hhi up.le]
    apply le_of_mul_le_mul_right _ (show 0 < U+200 by linarith)
    linarith [mul_le_mul_of_nonneg_right z dp.le]
  · rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    have z : (c+11)*U ≤ (U-V+512)*(U-204) := by
      nlinarith [mul_le_mul_of_nonneg_right hlo up.le, mul_nonneg up.le hv]
    apply le_of_mul_le_mul_right _ (show 0 < U-204 by linarith)
    linarith [mul_le_mul_of_nonneg_right z dp.le]

theorem Accurate.error {U V L d : ℝ} (h : Accurate L U V d)
    (hu : 8192 ≤ U) (hv : 0 ≤ V) (hv' : V ≤ U/2) (hsmall : V^2 ≤ U) :
    |d - L^2/(2*U) - L^2*V/(2*U^2)| ≤ 1024*L^2/U^2 := by
  obtain ⟨dp,h⟩ := h
  obtain ⟨a,b⟩ := abs_le.mp h
  rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)] at a
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)] at b
  have low : (U+V-2048)*L^2 ≤ 2*d*U^2 := by
    have z : (512+(U-V))*(U+V-2048) ≤ U^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left b (show 0 ≤ U+V-2048 by linarith),
      mul_le_mul_of_nonneg_right z dp.le]
  have high : 2*d*U^2 ≤ (U+V+2048)*L^2 := by
    have z : U^2 ≤ (-512+(U-V))*(U+V+2048) := by nlinarith
    linarith [mul_le_mul_of_nonneg_left a (show 0 ≤ U+V+2048 by linarith),
      mul_le_mul_of_nonneg_right z dp.le]
  have hp : 0 < U := by linarith
  rw [abs_le]
  constructor <;> field_simp <;> linarith

end CliqueCounts.Window
