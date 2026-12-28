module

public import Review.Tikhomirov.Levy

@[expose] public section

/-!
# From the supremum norm of the averaged function to the concentration function

For a fixed integer vector `x` and a non-negative bounded `f : ℤ → ℝ` with
`f ≥ a` on `[-H-1, H+1]`:

`‖E_b f(· + ∑ b_j x_j)‖_∞ ≥ a · L(∑ b_j x_j, H)`

(`mul_bernLevy_le_linfNorm`). This is the step from the second to the fourth
display of the proof of Corollary 4.3 (TeX 644-664). Its ingredients:

* `cast_sum_ite`: the integer sum `∑ j, if v j then x j else 0` of `bernAvg`
  is `bsum` of the real vector `(x j : ℝ)`, the sum of `bernLevy`;
* `bddAbove_abs_bernAvg`, `le_linfNorm_bernAvg`: the averaged function is
  bounded, so `linfNorm` (a supremum over `ℤ`) dominates each of its values;
* `exists_int_prob_ge_levy`: the "elementary relation"
  `sup_{t ∈ ℤ} P{|t + Y| ≤ H + 1} ≥ L(Y, H)` of TeX 658.
-/

namespace Tikhomirov.Corollary43

open Finset

noncomputable section

section Avg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The integer sum in `bernAvg`, cast to `ℝ`, is the real sum `bsum` in `bernLevy`. -/
theorem cast_sum_ite (x : ι → ℤ) (v : ι → Bool) :
    ((∑ j, if v j then x j else 0 : ℤ) : ℝ) = bsum (fun i => (x i : ℝ)) v := by
  unfold bsum bit
  rw [Int.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  cases v j <;> simp

theorem bernAvg_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {f : ℤ → ℝ} (hf : ∀ t, 0 ≤ f t)
    (x : ι → ℤ) (t : ℤ) : 0 ≤ bernAvg p f x t :=
  sum_nonneg fun v _ => mul_nonneg ((isLaw_bernVec h0 h1 ι).nonneg v) (hf _)

theorem bernAvg_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {f : ℤ → ℝ} {B : ℝ} (hf : ∀ t, f t ≤ B)
    (x : ι → ℤ) (t : ℤ) : bernAvg p f x t ≤ B :=
  calc bernAvg p f x t ≤ ∑ v : ι → Bool, bernVec p ι v * B :=
        sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (hf _) ((isLaw_bernVec h0 h1 ι).nonneg v)
    _ = B := by rw [← sum_mul, (isLaw_bernVec h0 h1 ι).sum_one, one_mul]

/-- The averaged function of a non-negative bounded function is bounded. -/
theorem bddAbove_abs_bernAvg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {f : ℤ → ℝ} {B : ℝ}
    (hf0 : ∀ t, 0 ≤ f t) (hfB : ∀ t, f t ≤ B) (x : ι → ℤ) :
    BddAbove (Set.range fun t : ℤ => |bernAvg p f x t|) := by
  refine ⟨B, ?_⟩
  rintro _ ⟨t, rfl⟩
  dsimp only
  rw [abs_of_nonneg (bernAvg_nonneg h0 h1 hf0 x t)]
  exact bernAvg_le h0 h1 hfB x t

/-- Each value of the averaged function is at most its supremum norm. -/
theorem le_linfNorm_bernAvg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {f : ℤ → ℝ} {B : ℝ}
    (hf0 : ∀ t, 0 ≤ f t) (hfB : ∀ t, f t ≤ B) (x : ι → ℤ) (t : ℤ) :
    bernAvg p f x t ≤ linfNorm (bernAvg p f x) :=
  (le_abs_self _).trans
    (le_ciSup (f := fun t : ℤ => |bernAvg p f x t|) (bddAbove_abs_bernAvg h0 h1 hf0 hfB x) t)

end Avg

/-- TeX 658: `sup_{t ∈ ℤ} P{|t + Y| ≤ H + 1} ≥ L(Y, H)`. The supremum defining
`L(Y, H)` is attained at some real `λ`; the integer is `t = -⌊λ⌋`, because
`[λ - H, λ + H] ⊂ [⌊λ⌋ - H - 1, ⌊λ⌋ + H + 1]`. No condition on `H` is needed. -/
theorem exists_int_prob_ge_levy {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (Y : Ω → ℝ) (H : ℝ) :
    ∃ t : ℤ, levy μ Y H ≤ prob μ (fun ω => |(t : ℝ) + Y ω| ≤ H + 1) := by
  obtain ⟨lam, hlam⟩ := exists_levy_eq μ Y H
  refine ⟨-⌊lam⌋, ?_⟩
  rw [hlam]
  refine prob_mono hμ fun ω h => ?_
  have h1 := Int.floor_le lam
  have h2 := Int.lt_floor_add_one lam
  change |Y ω - lam| ≤ H at h
  change |((-⌊lam⌋ : ℤ) : ℝ) + Y ω| ≤ H + 1
  rw [abs_le] at h ⊢
  rw [Int.cast_neg]
  constructor <;> linarith [h.1, h.2]

/-- For fixed `x`: if `0 ≤ f ≤ B` on `ℤ` and `f ≥ a ≥ 0` on the integers of
`[-H-1, H+1]` then `a · L(∑ b_j x_j, H) ≤ ‖E_b f(· + ∑ b_j x_j)‖_∞`
(TeX 644-664, pointwise in `x`). -/
theorem mul_bernLevy_le_linfNorm {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (h0 : 0 ≤ p) (h1 : p ≤ 1) {f : ℤ → ℝ} {a B H : ℝ}
    (hf0 : ∀ t, 0 ≤ f t) (hfB : ∀ t, f t ≤ B)
    (hfa : ∀ t : ℤ, |(t : ℝ)| ≤ H + 1 → a ≤ f t) (ha : 0 ≤ a) (x : ι → ℤ) :
    a * bernLevy p (fun i => (x i : ℝ)) H ≤ linfNorm (bernAvg p f x) := by
  have hμ := (isLaw_bernVec h0 h1 ι).nonneg
  obtain ⟨t, ht⟩ := exists_int_prob_ge_levy hμ (bsum fun i => (x i : ℝ)) H
  refine le_trans ?_ (le_linfNorm_bernAvg h0 h1 hf0 hfB x t)
  calc a * bernLevy p (fun i => (x i : ℝ)) H
      ≤ a * prob (bernVec p ι) (fun v => |(t : ℝ) + bsum (fun i => (x i : ℝ)) v| ≤ H + 1) :=
        mul_le_mul_of_nonneg_left ht ha
    _ = ∑ v : ι → Bool, bernVec p ι v *
          (a * ind (|(t : ℝ) + bsum (fun i => (x i : ℝ)) v| ≤ H + 1)) := by
        unfold prob
        rw [mul_sum]
        exact sum_congr rfl fun v _ => by ring
    _ ≤ bernAvg p f x t := by
        refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hμ v)
        by_cases hP : |(t : ℝ) + bsum (fun i => (x i : ℝ)) v| ≤ H + 1
        · rw [ind_of hP, mul_one]
          refine hfa _ ?_
          rw [Int.cast_add, cast_sum_ite]
          exact hP
        · rw [ind_of_not hP, mul_zero]
          exact hf0 _

end

end Tikhomirov.Corollary43
