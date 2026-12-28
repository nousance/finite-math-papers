module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Operator norm from nets (N4, abstract form)

Deterministic "norm from a net" lemmas for Tikhomirov, "Singularity of random
Bernoulli matrices". Nothing here is probabilistic. The matrix forms are in
`Review/Tikhomirov/Nets/Matrix.lean`.

"`N` is an `ε`-net of the unit sphere of `E`" is the hypothesis
`∀ x : E, ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ ε` on a set `N : Set E`; the points of
`N` are not required to be unit vectors (the lemmas do not need it).

* `norm_apply_le_of_net` (N4 a): if `ε < 1`, `N` is an `ε`-net of the unit
  sphere of `E` and `‖f y‖ ≤ K` on `N`, then `‖f x‖ ≤ K / (1 - ε) * ‖x‖` for
  every `x`. No sign condition on `K` or `ε` and no nontriviality of `E` is
  needed: if `E` has a nonzero vector, the net is nonempty and both `0 ≤ ε`
  and `0 ≤ K` follow.
* `opNorm_le_of_net`: the same as `‖f‖ ≤ K / (1 - ε)`, with the extra
  hypothesis `0 ≤ K` (needed when `E = 0`, where the net may be empty).
* `norm_le_of_inner_net`: if `M` is an `ε`-net of the unit sphere of an inner
  product space, `v ≠ 0` and `⟪v, w⟫ ≤ K` on `M`, then `‖v‖ ≤ K / (1 - ε)`.
* `norm_apply_le_of_two_nets` (N4 b): with nets `N` of the unit sphere of `E`
  and `M` of the unit sphere of the inner product space `G`, `0 ≤ K` and
  `⟪f y, w⟫ ≤ K` for `y ∈ N`, `w ∈ M`: `‖f x‖ ≤ K / (1 - ε) ^ 2 * ‖x‖`.
  The hypothesis `0 ≤ K` cannot be dropped: for `G = 0`, `M = ∅` and `K < 0`
  the conclusion fails at any `x ≠ 0`. It can be replaced by `Nontrivial G`
  (`norm_apply_le_of_two_nets_of_nontrivial`).
* `abs_inner_apply_le_of_two_nets`: the two-sided bilinear form
  `|⟪f x, w⟫| ≤ K / (1 - ε) ^ 2 * ‖x‖ * ‖w‖`.
* `opNorm_le_of_two_nets`: `‖f‖ ≤ K / (1 - ε) ^ 2`.
* `norm_apply_le_two_mul_of_quarter_nets`, `opNorm_le_two_mul_of_quarter_nets`:
  the case `ε = 1/4`, where `K / (1 - ε) ^ 2 = 16 K / 9 ≤ 2 K`.
-/

namespace Tikhomirov.Nets

section Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A nonzero vector divided by its norm is a unit vector. -/
theorem norm_inv_norm_smul {x : E} (hx : x ≠ 0) : ‖(‖x‖⁻¹ : ℝ) • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

/-- A bound on unit vectors gives the homogeneous bound on all vectors. -/
theorem norm_apply_le_of_unit_bound (f : E →L[ℝ] F) {C : ℝ}
    (hC : ∀ u : E, ‖u‖ = 1 → ‖f u‖ ≤ C) (x : E) : ‖f x‖ ≤ C * ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, map_zero, norm_zero, norm_zero, mul_zero]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h := hC _ (norm_inv_norm_smul hx)
  rw [map_smul, norm_smul, norm_inv, norm_norm] at h
  have h' := mul_le_mul_of_nonneg_left h hxpos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hxpos.ne', one_mul, mul_comm] at h'

/-- Auxiliary form of `opNorm_le_of_net` with both sign hypotheses. -/
theorem opNorm_le_of_net_aux (f : E →L[ℝ] F) {N : Set E} {ε K : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1)
    (hN : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ ε) (hK : ∀ y ∈ N, ‖f y‖ ≤ K) (hK0 : 0 ≤ K) :
    ‖f‖ ≤ K / (1 - ε) := by
  have unit_bound : ∀ u : E, ‖u‖ = 1 → ‖f u‖ ≤ K + ε * ‖f‖ := by
    intro u hu
    obtain ⟨y, hy, hyu⟩ := hN u hu
    have h1 : f u = f y + f (u - y) := by rw [map_sub]; abel
    have h2 : ‖f (u - y)‖ ≤ ‖f‖ * ‖u - y‖ := f.le_opNorm _
    have h3 : ‖f‖ * ‖u - y‖ ≤ ‖f‖ * ε := mul_le_mul_of_nonneg_left hyu (norm_nonneg f)
    have h4 : ‖f y + f (u - y)‖ ≤ ‖f y‖ + ‖f (u - y)‖ := norm_add_le _ _
    have h5 := hK y hy
    rw [h1]
    linarith
  have hbound : ‖f‖ ≤ K + ε * ‖f‖ :=
    f.opNorm_le_bound (add_nonneg hK0 (mul_nonneg hε0 (norm_nonneg f)))
      (norm_apply_le_of_unit_bound f unit_bound)
  rw [le_div_iff₀ (sub_pos.2 hε)]
  linarith

/-- **Operator norm from a net (N4 a).** If `N` is an `ε`-net of the unit
sphere of `E` with `ε < 1` and `‖f y‖ ≤ K` for every `y ∈ N`, then
`‖f x‖ ≤ K / (1 - ε) * ‖x‖` for every `x`. -/
theorem norm_apply_le_of_net (f : E →L[ℝ] F) {N : Set E} {ε K : ℝ} (hε : ε < 1)
    (hN : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ ε) (hK : ∀ y ∈ N, ‖f y‖ ≤ K) (x : E) :
    ‖f x‖ ≤ K / (1 - ε) * ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, map_zero, norm_zero, norm_zero, mul_zero]
  obtain ⟨y, hy, hyu⟩ := hN _ (norm_inv_norm_smul hx)
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hyu
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK y hy)
  exact (f.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (opNorm_le_of_net_aux f hε0 hε hN hK hK0) (norm_nonneg x))

/-- **Operator norm from a net, norm form.** With `0 ≤ K` (automatic unless
`E = 0`), `‖f‖ ≤ K / (1 - ε)`. -/
theorem opNorm_le_of_net (f : E →L[ℝ] F) {N : Set E} {ε K : ℝ} (hε : ε < 1)
    (hN : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ ε) (hK : ∀ y ∈ N, ‖f y‖ ≤ K) (hK0 : 0 ≤ K) :
    ‖f‖ ≤ K / (1 - ε) :=
  f.opNorm_le_bound (div_nonneg hK0 (sub_pos.2 hε).le) (norm_apply_le_of_net f hε hN hK)

end Normed

section Inner

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- **Norm from a net of directions.** If `M` is an `ε`-net of the unit sphere
of the real inner product space `G`, `ε < 1`, `v ≠ 0` and `⟪v, w⟫ ≤ K` for all
`w ∈ M`, then `‖v‖ ≤ K / (1 - ε)`. -/
theorem norm_le_of_inner_net {M : Set G} {ε K : ℝ} (hε : ε < 1)
    (hM : ∀ z : G, ‖z‖ = 1 → ∃ w ∈ M, ‖z - w‖ ≤ ε) {v : G} (hv : v ≠ 0)
    (hK : ∀ w ∈ M, inner ℝ v w ≤ K) : ‖v‖ ≤ K / (1 - ε) := by
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨w, hw, hwu⟩ := hM _ (norm_inv_norm_smul hv)
  have h1 : inner ℝ v ((‖v‖⁻¹ : ℝ) • v) = ‖v‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hvpos.ne', one_mul]
  have h2 : inner ℝ v ((‖v‖⁻¹ : ℝ) • v) =
      inner ℝ v w + inner ℝ v ((‖v‖⁻¹ : ℝ) • v - w) := by
    rw [inner_sub_right]; ring
  have h3 : inner ℝ v ((‖v‖⁻¹ : ℝ) • v - w) ≤ ‖v‖ * ε :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hwu hvpos.le)
  have h4 := hK w hw
  rw [le_div_iff₀ (sub_pos.2 hε)]
  linarith

/-- **Operator norm from two nets (N4 b).** If `N` is an `ε`-net of the unit
sphere of `E`, `M` an `ε`-net of the unit sphere of the inner product space
`G`, `ε < 1`, `0 ≤ K` and `⟪f y, w⟫ ≤ K` for all `y ∈ N`, `w ∈ M`, then
`‖f x‖ ≤ K / (1 - ε) ^ 2 * ‖x‖` for every `x`. -/
theorem norm_apply_le_of_two_nets (f : E →L[ℝ] G) {N : Set E} {M : Set G} {ε K : ℝ}
    (hε : ε < 1) (hN : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ ε)
    (hM : ∀ z : G, ‖z‖ = 1 → ∃ w ∈ M, ‖z - w‖ ≤ ε) (hK0 : 0 ≤ K)
    (hK : ∀ y ∈ N, ∀ w ∈ M, inner ℝ (f y) w ≤ K) (x : E) :
    ‖f x‖ ≤ K / (1 - ε) ^ 2 * ‖x‖ := by
  have h1 : ∀ y ∈ N, ‖f y‖ ≤ K / (1 - ε) := by
    intro y hy
    by_cases hfy : f y = 0
    · rw [hfy, norm_zero]
      exact div_nonneg hK0 (sub_pos.2 hε).le
    · exact norm_le_of_inner_net hε hM hfy (hK y hy)
  have h2 := norm_apply_le_of_net f hε hN h1 x
  rwa [div_div, ← pow_two] at h2

/-- N4 b with `Nontrivial G` in place of `0 ≤ K`: when the target has a
nonzero vector, `0 ≤ K` follows from the hypotheses (for `x ≠ 0`). -/
theorem norm_apply_le_of_two_nets_of_nontrivial [Nontrivial G] (f : E →L[ℝ] G) {N : Set E}
    {M : Set G} {ε K : ℝ} (hε : ε < 1) (hN : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ ε)
    (hM : ∀ z : G, ‖z‖ = 1 → ∃ w ∈ M, ‖z - w‖ ≤ ε)
    (hK : ∀ y ∈ N, ∀ w ∈ M, inner ℝ (f y) w ≤ K) (x : E) :
    ‖f x‖ ≤ K / (1 - ε) ^ 2 * ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, map_zero, norm_zero, norm_zero, mul_zero]
  obtain ⟨y, hy, -⟩ := hN _ (norm_inv_norm_smul hx)
  have hK0 : 0 ≤ K := by
    by_cases hfy : f y = 0
    · obtain ⟨z, hz⟩ := exists_ne (0 : G)
      obtain ⟨w, hw, -⟩ := hM _ (norm_inv_norm_smul hz)
      have := hK y hy w hw
      rwa [hfy, inner_zero_left] at this
    · have h := norm_le_of_inner_net hε hM hfy (hK y hy)
      have h' : 0 ≤ K / (1 - ε) := (norm_nonneg _).trans h
      have h'' := mul_nonneg h' (sub_pos.2 hε).le
      rwa [div_mul_cancel₀ K (sub_pos.2 hε).ne'] at h''
  exact norm_apply_le_of_two_nets f hε hN hM hK0 hK x

/-- **Two-sided bilinear form of N4 b.**
`|⟪f x, w⟫| ≤ K / (1 - ε) ^ 2 * ‖x‖ * ‖w‖` for all `x`, `w`. -/
theorem abs_inner_apply_le_of_two_nets (f : E →L[ℝ] G) {N : Set E} {M : Set G} {ε K : ℝ}
    (hε : ε < 1) (hN : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ ε)
    (hM : ∀ z : G, ‖z‖ = 1 → ∃ w ∈ M, ‖z - w‖ ≤ ε) (hK0 : 0 ≤ K)
    (hK : ∀ y ∈ N, ∀ w ∈ M, inner ℝ (f y) w ≤ K) (x : E) (w : G) :
    |inner ℝ (f x) w| ≤ K / (1 - ε) ^ 2 * ‖x‖ * ‖w‖ :=
  (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_apply_le_of_two_nets f hε hN hM hK0 hK x) (norm_nonneg w))

/-- **Operator norm from two nets, norm form.** `‖f‖ ≤ K / (1 - ε) ^ 2`. -/
theorem opNorm_le_of_two_nets (f : E →L[ℝ] G) {N : Set E} {M : Set G} {ε K : ℝ}
    (hε : ε < 1) (hN : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ ε)
    (hM : ∀ z : G, ‖z‖ = 1 → ∃ w ∈ M, ‖z - w‖ ≤ ε) (hK0 : 0 ≤ K)
    (hK : ∀ y ∈ N, ∀ w ∈ M, inner ℝ (f y) w ≤ K) : ‖f‖ ≤ K / (1 - ε) ^ 2 :=
  f.opNorm_le_bound (div_nonneg hK0 (sq_nonneg _)) (norm_apply_le_of_two_nets f hε hN hM hK0 hK)

/-- For `0 ≤ K`, `K / (1 - 1/4) ^ 2 ≤ 2 K` (the value is `16 K / 9`). -/
theorem div_quarter_sq_le {K : ℝ} (hK0 : 0 ≤ K) : K / (1 - 1 / 4) ^ 2 ≤ 2 * K := by
  have h : K / (1 - 1 / 4 : ℝ) ^ 2 = 16 / 9 * K := by
    norm_num
    ring
  rw [h]
  linarith

/-- **The case `ε = 1/4`.** With `1/4`-nets `N`, `M` of the two unit spheres,
`0 ≤ K` and `⟪f y, w⟫ ≤ K` on `N × M`: `‖f x‖ ≤ 2 K ‖x‖`. -/
theorem norm_apply_le_two_mul_of_quarter_nets (f : E →L[ℝ] G) {N : Set E} {M : Set G} {K : ℝ}
    (hN : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ 1 / 4)
    (hM : ∀ z : G, ‖z‖ = 1 → ∃ w ∈ M, ‖z - w‖ ≤ 1 / 4) (hK0 : 0 ≤ K)
    (hK : ∀ y ∈ N, ∀ w ∈ M, inner ℝ (f y) w ≤ K) (x : E) : ‖f x‖ ≤ 2 * K * ‖x‖ :=
  (norm_apply_le_of_two_nets f (by norm_num) hN hM hK0 hK x).trans
    (mul_le_mul_of_nonneg_right (div_quarter_sq_le hK0) (norm_nonneg x))

/-- The case `ε = 1/4`, norm form: `‖f‖ ≤ 2 K`. -/
theorem opNorm_le_two_mul_of_quarter_nets (f : E →L[ℝ] G) {N : Set E} {M : Set G} {K : ℝ}
    (hN : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ 1 / 4)
    (hM : ∀ z : G, ‖z‖ = 1 → ∃ w ∈ M, ‖z - w‖ ≤ 1 / 4) (hK0 : 0 ≤ K)
    (hK : ∀ y ∈ N, ∀ w ∈ M, inner ℝ (f y) w ≤ K) : ‖f‖ ≤ 2 * K :=
  f.opNorm_le_bound (mul_nonneg zero_le_two hK0)
    (norm_apply_le_two_mul_of_quarter_nets f hN hM hK0 hK)

end Inner

end Tikhomirov.Nets
