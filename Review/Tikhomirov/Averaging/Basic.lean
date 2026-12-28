module

public import Review.Tikhomirov.Prob
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-!
# Calculus of the Bernoulli averages `f_{𝒜,p,ℓ}`

The function `f_{𝒜,p,ℓ}` of TeX 556-561 (`fAvg`, `bernAvg` in `Defs.lean`) is a
finite convex combination of translates of `f`. This file proves the facts
about it that Section 4 of the paper uses without proof.

* `mix w s f t = ∑ ω, w ω * f (t + s ω)`: a mixture of translates; `bernAvg`
  and `fAvg` are instances (`bernAvg_eq_mix`, `fAvg_eq_mix`).
* For a law `w`: non-negativity, summability, the `ℓ₁` norm, `IsL1Density`,
  the `ℓ_∞` norm, `LogLipschitz` (TeX 1335-1336) and `∑ f²` (TeX 1368-1369) are
  preserved or do not increase.
* `sum_mix_eq_tsum`: the identity of TeX 705-717,
  `∑_{t ∈ I} (mix f)(t) = ∑_u f(u) P{u - s ∈ I}`, for every `f`.
* `bernAvg_succ`, `fAvg_succ`, `fAvg_zero`: the recursion of TeX 802-805,
  `f_{𝒜,p,ℓ+1}(t) = (1-p) f_{𝒜,p,ℓ}(t) + p f_{𝒜,p,ℓ}(t + X_{ℓ+1})`.
-/

namespace Tikhomirov.Averaging

open Finset

noncomputable section

/-! ## Bounded functions on `ℤ` and the supremum norm -/

theorem summable_shift {f : ℤ → ℝ} (hf : Summable f) (a : ℤ) : Summable fun t => f (t + a) :=
  (Equiv.addRight a).summable_iff.mpr hf

theorem tsum_shift (f : ℤ → ℝ) (a : ℤ) : ∑' t, f (t + a) = ∑' t, f t :=
  (Equiv.addRight a).tsum_eq f

/-- A non-negative summable function on `ℤ` is bounded by its sum. -/
theorem le_tsum_of_nonneg {f : ℤ → ℝ} (h0 : ∀ t, 0 ≤ f t) (hs : Summable f) (t : ℤ) :
    f t ≤ ∑' u, f u :=
  hs.le_tsum t fun j _ => h0 j

/-- A non-negative summable function on `ℤ` is bounded. -/
theorem bddAbove_abs_of_nonneg_summable {f : ℤ → ℝ} (h0 : ∀ t, 0 ≤ f t) (hs : Summable f) :
    BddAbove (Set.range fun t => |f t|) :=
  ⟨∑' u, f u, by
    rintro _ ⟨t, rfl⟩
    dsimp only
    rw [abs_of_nonneg (h0 t)]
    exact le_tsum_of_nonneg h0 hs t⟩

theorem _root_.Tikhomirov.IsL1Density.bddAbove {f : ℤ → ℝ} (hf : IsL1Density f) :
    BddAbove (Set.range fun t => |f t|) :=
  bddAbove_abs_of_nonneg_summable hf.1 hf.2.1

theorem abs_le_linfNorm {f : ℤ → ℝ} (hb : BddAbove (Set.range fun t => |f t|)) (t : ℤ) :
    |f t| ≤ linfNorm f :=
  le_ciSup hb t

theorem le_linfNorm {f : ℤ → ℝ} (hb : BddAbove (Set.range fun t => |f t|)) (t : ℤ) :
    f t ≤ linfNorm f :=
  (le_abs_self _).trans (abs_le_linfNorm hb t)

theorem linfNorm_nonneg (f : ℤ → ℝ) : 0 ≤ linfNorm f :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem linfNorm_le {f : ℤ → ℝ} {c : ℝ} (h : ∀ t, |f t| ≤ c) : linfNorm f ≤ c :=
  ciSup_le h

/-- `‖f‖_∞ ≤ ‖f‖₁ = 1` for a density. -/
theorem _root_.Tikhomirov.IsL1Density.linfNorm_le_one {f : ℤ → ℝ} (hf : IsL1Density f) : linfNorm f ≤ 1 :=
  linfNorm_le fun t => by
    rw [abs_of_nonneg (hf.1 t), ← hf.2.2]
    exact le_tsum_of_nonneg hf.1 hf.2.1 t

/-! ## Mixtures of translates -/

/-- The mixture `t ↦ ∑ ω, w ω * f (t + s ω)` of translates of `f`. -/
def mix {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (s : Ω → ℤ) (f : ℤ → ℝ) (t : ℤ) : ℝ :=
  ∑ ω, w ω * f (t + s ω)

section Mix

variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {s : Ω → ℤ} {f : ℤ → ℝ}

theorem mix_nonneg (hw : ∀ ω, 0 ≤ w ω) (hf : ∀ t, 0 ≤ f t) (t : ℤ) : 0 ≤ mix w s f t :=
  sum_nonneg fun ω _ => mul_nonneg (hw ω) (hf _)

theorem summable_mix_terms (w : Ω → ℝ) (s : Ω → ℤ) (hf : Summable f) :
    ∀ ω ∈ (univ : Finset Ω), Summable fun t : ℤ => w ω * f (t + s ω) :=
  fun ω _ => (summable_shift hf (s ω)).mul_left (w ω)

theorem summable_mix (w : Ω → ℝ) (s : Ω → ℤ) (hf : Summable f) : Summable (mix w s f) := by
  have h := summable_sum (summable_mix_terms w s hf)
  exact h

theorem tsum_mix (w : Ω → ℝ) (s : Ω → ℤ) (hf : Summable f) :
    ∑' t, mix w s f t = (∑ ω, w ω) * ∑' t, f t := by
  calc ∑' t, mix w s f t = ∑' t, ∑ ω, w ω * f (t + s ω) := rfl
    _ = ∑ ω, ∑' t, w ω * f (t + s ω) := Summable.tsum_finsetSum (summable_mix_terms w s hf)
    _ = ∑ ω, w ω * ∑' t, f t :=
        sum_congr rfl fun ω _ => by rw [tsum_mul_left, tsum_shift f (s ω)]
    _ = (∑ ω, w ω) * ∑' t, f t := by rw [sum_mul]

/-- A mixture of translates of a density is a density. -/
theorem _root_.Tikhomirov.IsL1Density.mix (hw : IsLaw w) (s : Ω → ℤ) (hf : IsL1Density f) :
    IsL1Density (mix w s f) :=
  ⟨mix_nonneg hw.nonneg hf.1, summable_mix w s hf.2.1, by
    rw [tsum_mix w s hf.2.1, hw.sum_one, hf.2.2, one_mul]⟩

theorem abs_mix_le (hw : IsLaw w) (s : Ω → ℤ) (hb : BddAbove (Set.range fun t => |f t|))
    (t : ℤ) : |mix w s f t| ≤ linfNorm f := by
  calc |mix w s f t| ≤ ∑ ω, |w ω * f (t + s ω)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω, w ω * linfNorm f := sum_le_sum fun ω _ => by
        rw [abs_mul, abs_of_nonneg (hw.nonneg ω)]
        exact mul_le_mul_of_nonneg_left (abs_le_linfNorm hb _) (hw.nonneg ω)
    _ = linfNorm f := by rw [← sum_mul, hw.sum_one, one_mul]

theorem bddAbove_mix (hw : IsLaw w) (s : Ω → ℤ) (hb : BddAbove (Set.range fun t => |f t|)) :
    BddAbove (Set.range fun t => |mix w s f t|) :=
  ⟨linfNorm f, by rintro _ ⟨t, rfl⟩; exact abs_mix_le hw s hb t⟩

/-- The supremum norm does not increase under a mixture of translates. -/
theorem linfNorm_mix_le (hw : IsLaw w) (s : Ω → ℤ) (hb : BddAbove (Set.range fun t => |f t|)) :
    linfNorm (mix w s f) ≤ linfNorm f :=
  linfNorm_le (abs_mix_le hw s hb)

/-- If a mixture of translates of `f` exceeds `c` at a point, so does `f` at one
of the translated points. -/
theorem exists_lt_of_lt_mix (hw : IsLaw w) {c : ℝ} {t : ℤ} (h : c < mix w s f t) :
    ∃ ω, c < f (t + s ω) := by
  by_contra hne
  have hle : ∀ ω, f (t + s ω) ≤ c := fun ω => not_lt.mp fun hlt => hne ⟨ω, hlt⟩
  have : mix w s f t ≤ c :=
    calc mix w s f t ≤ ∑ ω, w ω * c :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hle ω) (hw.nonneg ω)
      _ = c := by rw [← sum_mul, hw.sum_one, one_mul]
  exact absurd h (not_lt.mpr this)

/-- Jensen's inequality for the square and a finite law. -/
theorem sq_sum_le_sum_sq (hw : IsLaw w) (a : Ω → ℝ) :
    (∑ ω, w ω * a ω) ^ 2 ≤ ∑ ω, w ω * a ω ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ∑ ω, w ω * a ω := ⟨_, rfl⟩
  rw [← hm]
  have h0 : 0 ≤ ∑ ω, w ω * (a ω - m) ^ 2 :=
    sum_nonneg fun ω _ => mul_nonneg (hw.nonneg ω) (sq_nonneg _)
  have h1 : ∑ ω, w ω * (a ω - m) ^ 2 =
      ∑ ω, (w ω * a ω ^ 2 - (2 * m) * (w ω * a ω) + m ^ 2 * w ω) :=
    sum_congr rfl fun ω _ => by ring
  have h2 : ∑ ω, (w ω * a ω ^ 2 - (2 * m) * (w ω * a ω) + m ^ 2 * w ω) =
      ∑ ω, w ω * a ω ^ 2 - (2 * m) * ∑ ω, w ω * a ω + m ^ 2 * ∑ ω, w ω := by
    rw [sum_add_distrib, sum_sub_distrib, mul_sum, mul_sum]
  rw [h1, h2, ← hm, hw.sum_one] at h0
  nlinarith [h0]

/-- `∑ f²` does not increase under a mixture of translates (TeX 1368-1369). -/
theorem summable_sq_mix (hw : IsLaw w) (s : Ω → ℤ) (hf : Summable fun t => f t ^ 2) :
    Summable fun t => mix w s f t ^ 2 := by
  have hle : ∀ t, mix w s f t ^ 2 ≤ mix w s (fun u => f u ^ 2) t :=
    fun t => sq_sum_le_sum_sq hw fun ω => f (t + s ω)
  have hs : Summable (mix w s fun u => f u ^ 2) := summable_mix w s hf
  exact Summable.of_nonneg_of_le (fun t => sq_nonneg (mix w s f t)) hle hs

theorem tsum_sq_mix_le (hw : IsLaw w) (s : Ω → ℤ) (hf : Summable fun t => f t ^ 2) :
    ∑' t, mix w s f t ^ 2 ≤ ∑' t, f t ^ 2 := by
  have hle : ∀ t, mix w s f t ^ 2 ≤ mix w s (fun u => f u ^ 2) t :=
    fun t => sq_sum_le_sum_sq hw fun ω => f (t + s ω)
  have hs : Summable (mix w s fun u => f u ^ 2) := summable_mix w s hf
  calc ∑' t, mix w s f t ^ 2 ≤ ∑' t, mix w s (fun u => f u ^ 2) t :=
        Summable.tsum_le_tsum hle (summable_sq_mix hw s hf) hs
    _ = ∑' t, f t ^ 2 := by rw [tsum_mix w s hf, hw.sum_one, one_mul]

end Mix

/-! ## Log-Lipschitz functions -/

theorem logb_two_le_add_iff {a b η : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.logb 2 a ≤ Real.logb 2 b + η ↔ a ≤ 2 ^ η * b := by
  have h2 : (0 : ℝ) < 2 ^ η := Real.rpow_pos_of_pos two_pos η
  have h : Real.logb 2 b + η = Real.logb 2 (2 ^ η * b) := by
    rw [Real.logb_mul h2.ne' hb.ne', Real.logb_rpow (b := 2) two_pos (by norm_num)]
    ring
  rw [h, Real.logb_le_logb (b := 2) (by norm_num) ha (mul_pos h2 hb)]

/-- "`log₂ f` is `η`-Lipschitz" in multiplicative form:
`f(t) ≤ 2^η f(t+1)` and `f(t+1) ≤ 2^η f(t)`. -/
theorem logLipschitz_iff {η : ℝ} {f : ℤ → ℝ} :
    LogLipschitz η f ↔
      (∀ t, 0 < f t) ∧ ∀ t, f t ≤ 2 ^ η * f (t + 1) ∧ f (t + 1) ≤ 2 ^ η * f t := by
  unfold LogLipschitz
  refine and_congr_right fun hpos => forall_congr' fun t => ?_
  rw [abs_le, ← logb_two_le_add_iff (hpos t) (hpos (t + 1)),
    ← logb_two_le_add_iff (hpos (t + 1)) (hpos t)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- A mixture of translates of a function with `η`-Lipschitz logarithm has
`η`-Lipschitz logarithm (TeX 1335-1336). -/
theorem _root_.Tikhomirov.LogLipschitz.mix {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw : IsLaw w) (s : Ω → ℤ)
    {η : ℝ} {f : ℤ → ℝ} (hf : LogLipschitz η f) : LogLipschitz η (mix w s f) := by
  rw [logLipschitz_iff] at hf ⊢
  obtain ⟨hpos, hlip⟩ := hf
  have hex : ∃ ω, 0 < w ω := by
    by_contra hne
    have hle : ∀ ω, w ω ≤ 0 := fun ω => not_lt.mp fun hlt => hne ⟨ω, hlt⟩
    have h0 : ∑ ω, w ω ≤ 0 := sum_nonpos fun ω _ => hle ω
    rw [hw.sum_one] at h0
    linarith
  refine ⟨fun t => ?_, fun t => ⟨?_, ?_⟩⟩
  · obtain ⟨ω₀, hω₀⟩ := hex
    exact sum_pos' (fun ω _ => mul_nonneg (hw.nonneg ω) (hpos _).le)
      ⟨ω₀, mem_univ _, mul_pos hω₀ (hpos _)⟩
  · calc Averaging.mix w s f t ≤ ∑ ω, 2 ^ η * (w ω * f (t + 1 + s ω)) :=
          sum_le_sum fun ω _ => by
            have h := (hlip (t + s ω)).1
            rw [add_right_comm] at h
            calc w ω * f (t + s ω) ≤ w ω * (2 ^ η * f (t + 1 + s ω)) :=
                  mul_le_mul_of_nonneg_left h (hw.nonneg ω)
              _ = 2 ^ η * (w ω * f (t + 1 + s ω)) := by ring
      _ = 2 ^ η * Averaging.mix w s f (t + 1) := by rw [← mul_sum]; rfl
  · calc Averaging.mix w s f (t + 1) ≤ ∑ ω, 2 ^ η * (w ω * f (t + s ω)) :=
          sum_le_sum fun ω _ => by
            have h := (hlip (t + s ω)).2
            rw [add_right_comm] at h
            calc w ω * f (t + 1 + s ω) ≤ w ω * (2 ^ η * f (t + s ω)) :=
                  mul_le_mul_of_nonneg_left h (hw.nonneg ω)
              _ = 2 ^ η * (w ω * f (t + s ω)) := by ring
      _ = 2 ^ η * Averaging.mix w s f t := by rw [← mul_sum]; rfl

/-! ## The identity of TeX 705-717 -/

section Interval

variable {Ω : Type*} [Fintype Ω]

/-- TeX 705-717: for a finite set `I ⊂ ℤ`,
`∑_{t ∈ I} ∑_ω w_ω f(t + s_ω) = ∑_{u ∈ ℤ} f(u) P{u - s ∈ I}`. No hypothesis on
`f` or `w` is needed: both sides are finite sums in disguise. -/
theorem sum_mix_eq_tsum (w : Ω → ℝ) (s : Ω → ℤ) (f : ℤ → ℝ) (I : Finset ℤ) :
    ∑ t ∈ I, mix w s f t = ∑' u, f u * prob w (fun ω => u - s ω ∈ I) := by
  classical
  have hzero : ∀ ω, ∀ u ∉ I.image (fun t => t + s ω),
      w ω * (f u * ind (u - s ω ∈ I)) = 0 := by
    intro ω u hu
    have hnot : ¬(u - s ω ∈ I) := fun hmem =>
      hu (mem_image.mpr ⟨u - s ω, hmem, sub_add_cancel _ _⟩)
    rw [ind_of_not hnot, mul_zero, mul_zero]
  have hsummable : ∀ ω ∈ (univ : Finset Ω),
      Summable fun u : ℤ => w ω * (f u * ind (u - s ω ∈ I)) :=
    fun ω _ => summable_of_ne_finset_zero (hzero ω)
  have hval : ∀ ω, ∑' u : ℤ, w ω * (f u * ind (u - s ω ∈ I)) = ∑ t ∈ I, w ω * f (t + s ω) := by
    intro ω
    rw [tsum_eq_sum (hzero ω), sum_image fun x _ y _ h => add_right_cancel h]
    refine sum_congr rfl fun t ht => ?_
    show w ω * (f (t + s ω) * ind (t + s ω - s ω ∈ I)) = w ω * f (t + s ω)
    rw [add_sub_cancel_right, ind_of ht, mul_one]
  calc ∑ t ∈ I, mix w s f t = ∑ t ∈ I, ∑ ω, w ω * f (t + s ω) := rfl
    _ = ∑ ω, ∑ t ∈ I, w ω * f (t + s ω) := sum_comm
    _ = ∑ ω, ∑' u : ℤ, w ω * (f u * ind (u - s ω ∈ I)) :=
        sum_congr rfl fun ω _ => (hval ω).symm
    _ = ∑' u : ℤ, ∑ ω, w ω * (f u * ind (u - s ω ∈ I)) :=
        (Summable.tsum_finsetSum hsummable).symm
    _ = ∑' u, f u * prob w (fun ω => u - s ω ∈ I) :=
        tsum_congr fun u => by
          unfold prob
          rw [mul_sum]
          exact sum_congr rfl fun ω _ => by ring

/-- Consequence of the identity for a density `f`: a uniform bound for the
probabilities bounds the sum over `I`. -/
theorem sum_mix_le_of_prob_le {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (s : Ω → ℤ) {f : ℤ → ℝ}
    (hf : IsL1Density f) (I : Finset ℤ) {c : ℝ}
    (h : ∀ u, prob w (fun ω => u - s ω ∈ I) ≤ c) : ∑ t ∈ I, mix w s f t ≤ c := by
  rw [sum_mix_eq_tsum]
  have hle : ∀ u, f u * prob w (fun ω => u - s ω ∈ I) ≤ f u * c := fun u =>
    mul_le_mul_of_nonneg_left (h u) (hf.1 u)
  have hs2 : Summable fun u => f u * c := hf.2.1.mul_right c
  have hs1 : Summable fun u => f u * prob w (fun ω => u - s ω ∈ I) :=
    Summable.of_nonneg_of_le (fun u => mul_nonneg (hf.1 u) (prob_nonneg hw _)) hle hs2
  calc ∑' u, f u * prob w (fun ω => u - s ω ∈ I) ≤ ∑' u, f u * c :=
        Summable.tsum_le_tsum hle hs1 hs2
    _ = c := by rw [tsum_mul_right, hf.2.2, one_mul]

end Interval

/-! ## `bernAvg` and `fAvg` as mixtures -/

section Bern

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The value `∑_j v_j x_j` of the Bernoulli sum at the outcome `v`, as an
integer. -/
def isum (x : ι → ℤ) (v : ι → Bool) : ℤ := ∑ j, if v j then x j else 0

theorem bernAvg_eq_mix (p : ℝ) (f : ℤ → ℝ) (x : ι → ℤ) :
    bernAvg p f x = mix (bernVec p ι) (isum x) f := rfl

omit [DecidableEq ι] in
/-- The integer sum, cast to `ℝ`, is `bsum` of the cast coefficients. -/
theorem cast_isum (x : ι → ℤ) (v : ι → Bool) :
    ((isum x v : ℤ) : ℝ) = bsum (fun i => (x i : ℝ)) v := by
  unfold isum bsum
  rw [Int.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  cases v i <;> simp [bit]

variable {p : ℝ} {f : ℤ → ℝ}

theorem bernAvg_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) (hf : ∀ t, 0 ≤ f t) (x : ι → ℤ) (t : ℤ) :
    0 ≤ bernAvg p f x t :=
  mix_nonneg (s := isum x) (isLaw_bernVec h0 h1 ι).nonneg hf t

/-- `‖f‖₁ = 1` and non-negativity are preserved. -/
theorem _root_.Tikhomirov.IsL1Density.bernAvg (h0 : 0 ≤ p) (h1 : p ≤ 1) (hf : IsL1Density f) (x : ι → ℤ) :
    IsL1Density (bernAvg p f x) :=
  hf.mix (isLaw_bernVec h0 h1 ι) (isum x)

theorem summable_bernAvg (p : ℝ) (hf : Summable f) (x : ι → ℤ) : Summable (bernAvg p f x) :=
  summable_mix (bernVec p ι) (isum x) hf

theorem tsum_bernAvg (h0 : 0 ≤ p) (h1 : p ≤ 1) (hf : Summable f) (x : ι → ℤ) :
    ∑' t, bernAvg p f x t = ∑' t, f t := by
  rw [bernAvg_eq_mix, tsum_mix _ _ hf, (isLaw_bernVec h0 h1 ι).sum_one, one_mul]

/-- The supremum norm does not increase. -/
theorem linfNorm_bernAvg_le (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hb : BddAbove (Set.range fun t => |f t|)) (x : ι → ℤ) :
    linfNorm (bernAvg p f x) ≤ linfNorm f :=
  linfNorm_mix_le (isLaw_bernVec h0 h1 ι) (isum x) hb

/-- Log-Lipschitzness is preserved (TeX 1335-1336). -/
theorem _root_.Tikhomirov.LogLipschitz.bernAvg (h0 : 0 ≤ p) (h1 : p ≤ 1) {η : ℝ} (hf : LogLipschitz η f)
    (x : ι → ℤ) : LogLipschitz η (bernAvg p f x) :=
  hf.mix (isLaw_bernVec h0 h1 ι) (isum x)

/-- `∑ f²` does not increase (TeX 1368-1369). -/
theorem tsum_sq_bernAvg_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (hf : Summable fun t => f t ^ 2)
    (x : ι → ℤ) : ∑' t, bernAvg p f x t ^ 2 ≤ ∑' t, f t ^ 2 :=
  tsum_sq_mix_le (isLaw_bernVec h0 h1 ι) (isum x) hf

theorem summable_sq_bernAvg (h0 : 0 ≤ p) (h1 : p ≤ 1) (hf : Summable fun t => f t ^ 2)
    (x : ι → ℤ) : Summable fun t => bernAvg p f x t ^ 2 :=
  summable_sq_mix (isLaw_bernVec h0 h1 ι) (isum x) hf

/-- TeX 705-717 for `bernAvg`:
`∑_{t ∈ I} E_b f(t + ∑ b_j x_j) = ∑_u f(u) P{u - ∑ b_j x_j ∈ I}`. -/
theorem sum_bernAvg_eq_tsum (p : ℝ) (f : ℤ → ℝ) (x : ι → ℤ) (I : Finset ℤ) :
    ∑ t ∈ I, bernAvg p f x t =
      ∑' u, f u * prob (bernVec p ι) (fun v => u - (∑ j, if v j then x j else 0) ∈ I) :=
  sum_mix_eq_tsum (bernVec p ι) (isum x) f I

/-- Hence, for a density `f`, `∑_{t ∈ I} E_b f(t + ∑ b_j x_j) ≤ sup_u P{u - ∑ b_j x_j ∈ I}`. -/
theorem sum_bernAvg_le_of_prob_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (hf : IsL1Density f) (x : ι → ℤ)
    (I : Finset ℤ) {c : ℝ}
    (h : ∀ u, prob (bernVec p ι) (fun v => u - (∑ j, if v j then x j else 0) ∈ I) ≤ c) :
    ∑ t ∈ I, bernAvg p f x t ≤ c :=
  sum_mix_le_of_prob_le (isLaw_bernVec h0 h1 ι).nonneg (isum x) hf I h

end Bern

/-! ## The one-step recursion (TeX 802-805) -/

theorem bernVec_snoc (p : ℝ) {ℓ : ℕ} (u : Fin ℓ → Bool) (b : Bool) :
    bernVec p (Fin (ℓ + 1)) (Fin.snoc (α := fun _ => Bool) u b) =
      bernVec p (Fin ℓ) u * bern p b := by
  simp [bernVec, piW, Fin.prod_univ_castSucc]

/-- `E_b f(t + ∑_{j ≤ ℓ+1} b_j x_j) = (1-p) E_b f(t + ∑_{j ≤ ℓ} b_j x_j) +
p E_b f(t + x_{ℓ+1} + ∑_{j ≤ ℓ} b_j x_j)`. -/
theorem bernAvg_succ (p : ℝ) (f : ℤ → ℝ) {ℓ : ℕ} (x : Fin (ℓ + 1) → ℤ) (t : ℤ) :
    bernAvg p f x t = (1 - p) * bernAvg p f (fun j : Fin ℓ => x j.castSucc) t
      + p * bernAvg p f (fun j : Fin ℓ => x j.castSucc) (t + x (Fin.last ℓ)) := by
  let G : (Fin (ℓ + 1) → Bool) → ℝ := fun v =>
    bernVec p (Fin (ℓ + 1)) v * f (t + ∑ j, if v j then x j else 0)
  have key : ∀ S y : ℤ, t + (S + y) = t + y + S := fun S y => by ring
  have hbt : bern p true = p := by simp [bern]
  have hbf : bern p false = 1 - p := by simp [bern]
  have hGt : ∀ u : Fin ℓ → Bool, G (Fin.snoc (α := fun _ => Bool) u true) =
      p * (bernVec p (Fin ℓ) u *
        f (t + x (Fin.last ℓ) + ∑ j : Fin ℓ, if u j then x j.castSucc else 0)) := by
    intro u
    simp only [G]
    rw [bernVec_snoc, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, ↓reduceIte]
    rw [key, hbt]
    ring
  have hGf : ∀ u : Fin ℓ → Bool, G (Fin.snoc (α := fun _ => Bool) u false) =
      (1 - p) * (bernVec p (Fin ℓ) u *
        f (t + ∑ j : Fin ℓ, if u j then x j.castSucc else 0)) := by
    intro u
    simp only [G]
    rw [bernVec_snoc, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte]
    rw [add_zero, hbf]
    ring
  calc bernAvg p f x t = ∑ v, G v := rfl
    _ = ∑ z : Bool × (Fin ℓ → Bool), G (Fin.snoc (α := fun _ => Bool) z.2 z.1) :=
        ((Fin.snocEquiv fun _ : Fin (ℓ + 1) => Bool).sum_comp G).symm
    _ = ∑ b : Bool, ∑ u : Fin ℓ → Bool, G (Fin.snoc (α := fun _ => Bool) u b) :=
        Fintype.sum_prod_type _
    _ = (∑ u : Fin ℓ → Bool, G (Fin.snoc (α := fun _ => Bool) u true))
          + ∑ u : Fin ℓ → Bool, G (Fin.snoc (α := fun _ => Bool) u false) :=
        Fintype.sum_bool _
    _ = p * bernAvg p f (fun j : Fin ℓ => x j.castSucc) (t + x (Fin.last ℓ))
          + (1 - p) * bernAvg p f (fun j : Fin ℓ => x j.castSucc) t := by
        simp only [hGt, hGf, ← mul_sum]
        rfl
    _ = _ := add_comm _ _

section FAvg

variable {p : ℝ} {f : ℤ → ℝ} {n : ℕ}

theorem fAvg_eq_mix (p : ℝ) (f : ℤ → ℝ) (x : Fin n → ℤ) (ℓ : ℕ) (h : ℓ ≤ n) :
    fAvg p f x ℓ h = mix (bernVec p (Fin ℓ)) (isum fun j : Fin ℓ => x (Fin.castLE h j)) f :=
  rfl

/-- `f_{𝒜,p,0} = f`. -/
theorem fAvg_zero (p : ℝ) (f : ℤ → ℝ) (x : Fin n → ℤ) (h : 0 ≤ n) (t : ℤ) :
    fAvg p f x 0 h t = f t := by
  simp [fAvg, bernAvg, bernVec, piW]

/-- The recursion of TeX 802-805:
`f_{𝒜,p,ℓ+1}(t) = (1-p) f_{𝒜,p,ℓ}(t) + p f_{𝒜,p,ℓ}(t + X_{ℓ+1})`. The paper's
`X_{ℓ+1}` is the coordinate with index `ℓ` of `x : Fin n → ℤ`. -/
theorem fAvg_succ (p : ℝ) (f : ℤ → ℝ) (x : Fin n → ℤ) (ℓ : ℕ) (h : ℓ + 1 ≤ n) (t : ℤ) :
    fAvg p f x (ℓ + 1) h t = (1 - p) * fAvg p f x ℓ (Nat.le_of_succ_le h) t
      + p * fAvg p f x ℓ (Nat.le_of_succ_le h) (t + x ⟨ℓ, h⟩) :=
  bernAvg_succ p f (fun j : Fin (ℓ + 1) => x (Fin.castLE h j)) t

/-- `f_{𝒜,p,ℓ}` depends only on the first `ℓ` coordinates. -/
theorem fAvg_congr (p : ℝ) (f : ℤ → ℝ) {x x' : Fin n → ℤ} {ℓ : ℕ} (h : ℓ ≤ n)
    (hx : ∀ j : Fin n, (j : ℕ) < ℓ → x j = x' j) : fAvg p f x ℓ h = fAvg p f x' ℓ h := by
  have : (fun j : Fin ℓ => x (Fin.castLE h j)) = fun j : Fin ℓ => x' (Fin.castLE h j) :=
    funext fun j => hx _ j.2
  unfold fAvg
  rw [this]

theorem fAvg_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) (hf : ∀ t, 0 ≤ f t) (x : Fin n → ℤ) (ℓ : ℕ)
    (h : ℓ ≤ n) (t : ℤ) : 0 ≤ fAvg p f x ℓ h t :=
  bernAvg_nonneg h0 h1 hf _ t

/-- `f_{𝒜,p,ℓ}` is a density when `f` is: non-negativity, summability and
`‖·‖₁ = 1` are preserved. -/
theorem _root_.Tikhomirov.IsL1Density.fAvg (h0 : 0 ≤ p) (h1 : p ≤ 1) (hf : IsL1Density f) (x : Fin n → ℤ)
    (ℓ : ℕ) (h : ℓ ≤ n) : IsL1Density (fAvg p f x ℓ h) :=
  hf.bernAvg h0 h1 _

/-- `‖f_{𝒜,p,ℓ}‖_∞ ≤ ‖f‖_∞`. -/
theorem linfNorm_fAvg_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (hb : BddAbove (Set.range fun t => |f t|))
    (x : Fin n → ℤ) (ℓ : ℕ) (h : ℓ ≤ n) : linfNorm (fAvg p f x ℓ h) ≤ linfNorm f :=
  linfNorm_bernAvg_le h0 h1 hb _

/-- Log-Lipschitzness of `f` passes to `f_{𝒜,p,ℓ}` (TeX 1335-1336). -/
theorem _root_.Tikhomirov.LogLipschitz.fAvg (h0 : 0 ≤ p) (h1 : p ≤ 1) {η : ℝ} (hf : LogLipschitz η f)
    (x : Fin n → ℤ) (ℓ : ℕ) (h : ℓ ≤ n) : LogLipschitz η (fAvg p f x ℓ h) :=
  hf.bernAvg h0 h1 _

/-- `‖f_{𝒜,p,ℓ}‖₂² ≤ ‖f‖₂²` (TeX 1368-1369). -/
theorem tsum_sq_fAvg_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (hf : Summable fun t => f t ^ 2)
    (x : Fin n → ℤ) (ℓ : ℕ) (h : ℓ ≤ n) : ∑' t, fAvg p f x ℓ h t ^ 2 ≤ ∑' t, f t ^ 2 :=
  tsum_sq_bernAvg_le h0 h1 hf _

end FAvg

end

end Tikhomirov.Averaging
