module

public import Review.Tikhomirov.Compressible.LevyBound
public import Review.Tikhomirov.Compressible.SpectralNorm
public import Review.Tikhomirov.Compressible.SparseNet
public import Review.Tikhomirov.Compressible.Estimate

@[expose] public section

/-!
# Proposition 3.6: compressible vectors

`compressible_of_lkrBernoulli : Statements.lkrBernoulli → Statements.compressible`
is Proposition 3.6 of the paper (TeX 425-434), with the proof of TeX 435-512.
The only hypothesis is the Lévy–Kolmogorov–Rogozin inequality for weighted
Bernoulli sums, which enters through Lemma 3.5
(`auxSingleVector_holds_of_lkrBernoulli`).

Notation of the proof: `s̃ = s + p`, `D = B_n^1(p) - p 1 1ᵀ`, so that
`(B_n^1(p) + s 1 1ᵀ) x = D x + s̃ (∑ x_i) 1` (`shiftMat_mulVec_eq`). The event
`ℰ` of TeX 441 is `NormEvent p n M`: `‖D x‖₂ ≤ 12 √n ‖x‖₂` for all `x`
(`L = 12`; probability at least `1 - 2^{-n}` by `spectral_event_plain`).
For `γ > 0` the parameters of TeX 446-448 are `δ = ε̃`, `ν = γ/(32 L) = γ/384`.

* `slice`: the sets `S_ℓ` of TeX 449-453, written as
  `{x ∈ Comp_n(δ, ν) : ⌊4 s̃ (∑ x_i) / γ⌋ = ℓ}`. For `s̃ ≠ 0` this is the paper's
  partition (up to the orientation of the half-open interval when `s̃ < 0`);
  the form used here does not divide by `s̃`, so the case `s̃ = 0`, which the
  paper dismisses with "without loss of generality", needs no separate
  treatment (then only `ℓ = 0` occurs).
* `abs_shift_le`: on `ℰ`, a unit vector `x` with `‖(B + s 1 1ᵀ) x‖₂ ≤ (γ/2) √n`
  has `|s̃ ∑ x_i| ≤ γ + 24` (TeX 484-490: the slices with large `|ℓ|` do not
  contribute).
* `net_step`: on `ℰ`, if `‖x - x'‖₂ ≤ γ/48` and `|s̃ ∑ (x_i - x'_i)| ≤ γ/4`
  then `‖(B + s 1 1ᵀ) x'‖₂ ≤ γ √n` (TeX 461-468).
* `comp_prob_le`: the union bound of TeX 470-501,
  `P{∃ x ∈ Comp : ‖(B + s 1 1ᵀ) x‖₂ ≤ (γ/2) √n}
    ≤ 2^{-n} + (2 B + 1) C(n, ⌊δ n⌋) (576/γ)^{⌊δ n⌋} T`,
  where `T` bounds the probability for one unit vector and `B ≥ 5 + 96/γ`.
* `compressible_of_lkrBernoulli`: the choice of the constants and the
  numerical conclusion (`main_term_le`, `total_le`).
-/

namespace Tikhomirov.Compressible

open Finset

noncomputable section

/-- The event `ℰ` of TeX 441 with `L = 12`, in the form
`‖(B - p 1 1ᵀ) x‖₂ ≤ 12 √n ‖x‖₂` for all `x ∈ ℝⁿ`. -/
def NormEvent (p : ℝ) (n : ℕ) (M : Fin (n - 1) → Fin n → Bool) : Prop :=
  ∀ x : Fin n → ℝ, l2norm ((shiftMat (-p) M).mulVec x) ≤ 12 * Real.sqrt n * l2norm x

/-- The slice `S_ℓ` of TeX 449-453: the vectors of `Comp_n(δ, ν)` with
`⌊4 c (∑ x_i) / γ⌋ = ℓ`, where `c = s + p`. -/
def slice (n : ℕ) (δ ν c γ : ℝ) (ℓ : ℤ) : Set (Fin n → ℝ) :=
  {x | x ∈ Comp n δ ν ∧ ⌊4 * (c * ∑ i, x i) / γ⌋ = ℓ}

theorem mem_slice {n : ℕ} {δ ν c γ : ℝ} {ℓ : ℤ} {x : Fin n → ℝ} :
    x ∈ slice n δ ν c γ ℓ ↔ x ∈ Comp n δ ν ∧ ⌊4 * (c * ∑ i, x i) / γ⌋ = ℓ :=
  Iff.rfl

/-- `0 < √(n-1) ≤ √n ≤ 2 √(n-1)` for `n ≥ 2`. -/
theorem sqrt_pred_facts {n : ℕ} (hn : 2 ≤ n) :
    0 < Real.sqrt ((n - 1 : ℕ) : ℝ) ∧ Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt n ∧
      Real.sqrt n ≤ 2 * Real.sqrt ((n - 1 : ℕ) : ℝ) := by
  have h1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2 : (((n - 1 : ℕ) : ℝ)) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
  have h3 : (n : ℝ) ≤ 4 * ((n - 1 : ℕ) : ℝ) := by
    have h : n ≤ 4 * (n - 1) := by omega
    exact_mod_cast h
  refine ⟨Real.sqrt_pos.mpr h1, Real.sqrt_le_sqrt h2, ?_⟩
  calc Real.sqrt n ≤ Real.sqrt (4 * ((n - 1 : ℕ) : ℝ)) := Real.sqrt_le_sqrt h3
    _ = 2 * Real.sqrt ((n - 1 : ℕ) : ℝ) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by norm_num)]

/-- If two reals have the same value of `⌊4 · / γ⌋` they differ by at most
`γ / 4`. -/
theorem abs_sub_le_of_floor_eq {a b γ : ℝ} (hγ : 0 < γ) (h : ⌊4 * a / γ⌋ = ⌊4 * b / γ⌋) :
    |a - b| ≤ γ / 4 := by
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
  have e : 4 * a / γ - 4 * b / γ = (a - b) * (4 / γ) := by ring
  have h4 : (0 : ℝ) < 4 / γ := div_pos (by norm_num) hγ
  rw [e, abs_mul, abs_of_pos h4] at h1
  have h2 : |a - b| * (4 / γ) * γ < 1 * γ := mul_lt_mul_of_pos_right h1 hγ
  have e2 : |a - b| * (4 / γ) * γ = 4 * |a - b| := by
    rw [mul_assoc, div_mul_cancel₀ _ hγ.ne', mul_comm]
  rw [e2] at h2
  linarith

/-- On the event `ℰ`, a unit vector `x` with
`‖(B + s 1 1ᵀ) x‖₂ ≤ (γ/2) √n` has `|(s + p) ∑ x_i| ≤ γ + 24` (TeX 484-490). -/
theorem abs_shift_le {n : ℕ} (hn : 2 ≤ n) {p s γ : ℝ} (hγ : 0 ≤ γ)
    (M : Fin (n - 1) → Fin n → Bool) (hg : NormEvent p n M) {x : Fin n → ℝ}
    (hx1 : l2norm x = 1)
    (hx : l2norm ((shiftMat s M).mulVec x) ≤ γ / 2 * Real.sqrt n) :
    |(s + p) * ∑ i, x i| ≤ γ + 24 := by
  obtain ⟨hpos, -, h2⟩ := sqrt_pred_facts hn
  have hc : (fun _ : Fin (n - 1) => (s + p) * ∑ j, x j)
      = (shiftMat s M).mulVec x - (shiftMat (-p) M).mulVec x := by
    rw [shiftMat_mulVec_eq s p M x, add_sub_cancel_left]
  have h1 : l2norm (fun _ : Fin (n - 1) => (s + p) * ∑ j, x j)
      ≤ l2norm ((shiftMat s M).mulVec x) + l2norm ((shiftMat (-p) M).mulVec x) := by
    rw [hc]
    exact l2norm_sub_le _ _
  rw [l2norm_const] at h1
  have h3 := hg x
  rw [hx1, mul_one] at h3
  have h5 : (γ / 2 + 12) * Real.sqrt n ≤ (γ / 2 + 12) * (2 * Real.sqrt ((n - 1 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : |(s + p) * ∑ j, x j| * Real.sqrt ((n - 1 : ℕ) : ℝ)
      ≤ (γ + 24) * Real.sqrt ((n - 1 : ℕ) : ℝ) := by
    linarith
  exact le_of_mul_le_mul_right h4 hpos

/-- On the event `ℰ`, passing from `x` to a nearby `x'` (TeX 461-468): if
`‖x - x'‖₂ ≤ γ/48`, `|(s + p) ∑ x_i - (s + p) ∑ x'_i| ≤ γ/4` and
`‖(B + s 1 1ᵀ) x‖₂ ≤ (γ/2) √n`, then `‖(B + s 1 1ᵀ) x'‖₂ ≤ γ √n`. -/
theorem net_step {n : ℕ} (hn : 2 ≤ n) {p s γ : ℝ} (hγ : 0 ≤ γ)
    (M : Fin (n - 1) → Fin n → Bool) (hg : NormEvent p n M) {x x' : Fin n → ℝ}
    (hd : l2norm (x - x') ≤ γ / 48)
    (hσ : |(s + p) * ∑ i, x i - (s + p) * ∑ i, x' i| ≤ γ / 4)
    (hx : l2norm ((shiftMat s M).mulVec x) ≤ γ / 2 * Real.sqrt n) :
    l2norm ((shiftMat s M).mulVec x') ≤ γ * Real.sqrt n := by
  obtain ⟨-, h1, -⟩ := sqrt_pred_facts hn
  have hsn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have e1 : (shiftMat s M).mulVec x'
      = (shiftMat s M).mulVec x - (shiftMat s M).mulVec (x - x') := by
    rw [Matrix.mulVec_sub, sub_sub_cancel]
  have e3 : (s + p) * ∑ j, (x - x') j = (s + p) * ∑ i, x i - (s + p) * ∑ i, x' i := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    ring
  have h2 : l2norm ((shiftMat s M).mulVec (x - x'))
      ≤ 12 * Real.sqrt n * (γ / 48) + γ / 4 * Real.sqrt n := by
    rw [shiftMat_mulVec_eq s p M (x - x')]
    refine (l2norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (hg (x - x')).trans
        (mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num) hsn))
    · rw [l2norm_const, e3]
      exact mul_le_mul hσ h1 (Real.sqrt_nonneg _) (by linarith)
  rw [e1]
  refine (l2norm_sub_le _ _).trans ?_
  linarith

/-- **The union bound in the proof of Proposition 3.6** (TeX 470-501). Let
`n ≥ 2`, `δ ≤ 1`, `0 < γ ≤ 192`, and let `T` bound the probability that
`‖(B_n^1(p) + s 1 1ᵀ) x‖₂ ≤ γ √n` for each unit vector `x`. Then, for every
natural number `B ≥ 5 + 96/γ`,
`P{‖(B_n^1(p) + s 1 1ᵀ) x‖₂ ≤ (γ/2) √n for some x ∈ Comp_n(δ, γ/384)}
  ≤ 2^{-n} + (2 B + 1) C(n, ⌊δ n⌋) (576/γ)^{⌊δ n⌋} T`. -/
theorem comp_prob_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) {n : ℕ} (hn : 2 ≤ n) (s : ℝ)
    {δ γ T : ℝ} (hδ1 : δ ≤ 1) (hγ : 0 < γ) (hγ2 : γ ≤ 192) (hT : 0 ≤ T)
    (hpt : ∀ x ∈ sphere n, prob (bernMat p (Fin (n - 1)) (Fin n))
        (fun M => l2norm ((shiftMat s M).mulVec x) ≤ γ * Real.sqrt n) ≤ T)
    (B : ℕ) (hB : 5 + 96 / γ ≤ B) :
    prob (bernMat p (Fin (n - 1)) (Fin n))
        (fun M => ∃ x ∈ Comp n δ (γ / 384),
          l2norm ((shiftMat s M).mulVec x) ≤ γ / 2 * Real.sqrt n)
      ≤ (1 / 2) ^ n + (2 * (B : ℝ) + 1) *
          ((n.choose ⌊δ * n⌋₊ : ℝ) * (576 / γ) ^ ⌊δ * n⌋₊ * T) := by
  classical
  have hp1' : p ≤ 1 := by linarith
  have hlaw := isLaw_bernMat hp0.le hp1' (Fin (n - 1)) (Fin n)
  -- nets of the slices
  have hnets : ∀ ℓ : ℤ, ∃ N : Finset (Fin n → ℝ),
      (↑N : Set (Fin n → ℝ)) ⊆ slice n δ (γ / 384) (s + p) γ ℓ ∧
      (N.card : ℝ) ≤ (n.choose ⌊δ * n⌋₊ : ℝ) * (576 / γ) ^ ⌊δ * n⌋₊ ∧
      ∀ x ∈ slice n δ (γ / 384) (s + p) γ ℓ, ∃ x' ∈ N, l2norm (x - x') ≤ γ / 48 := by
    intro ℓ
    obtain ⟨N, h1, h2, h3⟩ := exists_comp_net (n := n) (δ := δ) (ν := γ / 384)
      (η := γ / 192) hδ1 (by linarith) (by positivity) (by linarith)
      (slice n δ (γ / 384) (s + p) γ ℓ) (fun x hx => (mem_slice.mp hx).1)
    have e : (3 : ℝ) / (γ / 192) = 576 / γ := by
      rw [div_div_eq_mul_div]
      norm_num
    rw [e] at h2
    refine ⟨N, h1, h2, fun x hx => ?_⟩
    obtain ⟨x', hx', hd⟩ := h3 x hx
    exact ⟨x', hx', hd.trans (by linarith)⟩
  choose Nf hNf1 hNf2 hNf3 using hnets
  -- the event `ℰ`
  have hE : prob (bernMat p (Fin (n - 1)) (Fin n)) (fun M => ¬NormEvent p n M)
      ≤ (1 / 2) ^ n := by
    have hnot : prob (bernMat p (Fin (n - 1)) (Fin n)) (fun M => ¬NormEvent p n M)
        = 1 - prob (bernMat p (Fin (n - 1)) (Fin n)) (fun M => NormEvent p n M) :=
      hlaw.prob_not _
    have hsp : 1 - (1 / 2 : ℝ) ^ n
        ≤ prob (bernMat p (Fin (n - 1)) (Fin n)) (fun M => NormEvent p n M) :=
      spectral_event_plain hp0.le hp1' n
    linarith
  -- reduction to the net points
  have hincl : ∀ M : Fin (n - 1) → Fin n → Bool,
      (∃ x ∈ Comp n δ (γ / 384), l2norm ((shiftMat s M).mulVec x) ≤ γ / 2 * Real.sqrt n) →
      ¬NormEvent p n M ∨ ∃ ℓ ∈ Finset.Icc (-(B : ℤ)) B, ∃ x' ∈ Nf ℓ,
        l2norm ((shiftMat s M).mulVec x') ≤ γ * Real.sqrt n := by
    rintro M ⟨x, hxC, hx⟩
    by_cases hg : NormEvent p n M
    · right
      have hx1 : l2norm x = 1 := mem_sphere_iff.mp hxC.1
      have hσ := abs_shift_le hn hγ.le M hg hx1 hx
      obtain ⟨x', hx'N, hd⟩ := hNf3 ⌊4 * ((s + p) * ∑ i, x i) / γ⌋ x (mem_slice.mpr ⟨hxC, rfl⟩)
      have hx's := mem_slice.mp (hNf1 _ (Finset.mem_coe.mpr hx'N))
      refine ⟨⌊4 * ((s + p) * ∑ i, x i) / γ⌋, ?_, x', hx'N, ?_⟩
      · have hy : |4 * ((s + p) * ∑ i, x i) / γ| ≤ 4 + 96 / γ := by
          rw [abs_div, abs_mul, abs_of_pos hγ, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            div_le_iff₀ hγ]
          have e : (4 + 96 / γ) * γ = 4 * γ + 96 := by
            rw [add_mul, div_mul_cancel₀ _ hγ.ne']
          rw [e]
          linarith
        obtain ⟨hy1, hy2⟩ := abs_le.mp hy
        rw [Finset.mem_Icc]
        constructor
        · rw [Int.le_floor]
          push_cast
          linarith
        · have h1 := Int.floor_le (4 * ((s + p) * ∑ i, x i) / γ)
          have h2 : ((⌊4 * ((s + p) * ∑ i, x i) / γ⌋ : ℤ) : ℝ) ≤ ((B : ℤ) : ℝ) := by
            push_cast
            linarith
          exact Int.cast_le.mp h2
      · exact net_step hn hγ.le M hg hd (abs_sub_le_of_floor_eq hγ hx's.2.symm) hx
    · left
      exact hg
  -- the union bound over the net points
  have hU : prob (bernMat p (Fin (n - 1)) (Fin n))
        (fun M => ∃ ℓ ∈ Finset.Icc (-(B : ℤ)) B, ∃ x' ∈ Nf ℓ,
          l2norm ((shiftMat s M).mulVec x') ≤ γ * Real.sqrt n)
      ≤ (2 * (B : ℝ) + 1) * ((n.choose ⌊δ * n⌋₊ : ℝ) * (576 / γ) ^ ⌊δ * n⌋₊ * T) := by
    have hslice : ∀ ℓ : ℤ, prob (bernMat p (Fin (n - 1)) (Fin n))
          (fun M => ∃ x' ∈ Nf ℓ, l2norm ((shiftMat s M).mulVec x') ≤ γ * Real.sqrt n)
        ≤ (n.choose ⌊δ * n⌋₊ : ℝ) * (576 / γ) ^ ⌊δ * n⌋₊ * T := by
      intro ℓ
      calc prob (bernMat p (Fin (n - 1)) (Fin n))
            (fun M => ∃ x' ∈ Nf ℓ, l2norm ((shiftMat s M).mulVec x') ≤ γ * Real.sqrt n)
          ≤ ∑ x' ∈ Nf ℓ, prob (bernMat p (Fin (n - 1)) (Fin n))
              (fun M => l2norm ((shiftMat s M).mulVec x') ≤ γ * Real.sqrt n) :=
            prob_exists_le hlaw.nonneg _ _
        _ ≤ ∑ _x' ∈ Nf ℓ, T :=
            Finset.sum_le_sum fun x' hx' =>
              hpt x' (mem_slice.mp (hNf1 ℓ (Finset.mem_coe.mpr hx'))).1.1
        _ = ((Nf ℓ).card : ℝ) * T := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n.choose ⌊δ * n⌋₊ : ℝ) * (576 / γ) ^ ⌊δ * n⌋₊ * T :=
            mul_le_mul_of_nonneg_right (hNf2 ℓ) hT
    have hcard : (((Finset.Icc (-(B : ℤ)) B).card : ℕ) : ℝ) = 2 * (B : ℝ) + 1 := by
      have h : (Finset.Icc (-(B : ℤ)) B).card = 2 * B + 1 := by
        rw [Int.card_Icc]
        omega
      rw [h]
      norm_num
    calc prob (bernMat p (Fin (n - 1)) (Fin n))
          (fun M => ∃ ℓ ∈ Finset.Icc (-(B : ℤ)) B, ∃ x' ∈ Nf ℓ,
            l2norm ((shiftMat s M).mulVec x') ≤ γ * Real.sqrt n)
        ≤ ∑ ℓ ∈ Finset.Icc (-(B : ℤ)) B, prob (bernMat p (Fin (n - 1)) (Fin n))
            (fun M => ∃ x' ∈ Nf ℓ, l2norm ((shiftMat s M).mulVec x') ≤ γ * Real.sqrt n) :=
          prob_exists_le hlaw.nonneg _ _
      _ ≤ ∑ _ℓ ∈ Finset.Icc (-(B : ℤ)) B,
            (n.choose ⌊δ * n⌋₊ : ℝ) * (576 / γ) ^ ⌊δ * n⌋₊ * T :=
          Finset.sum_le_sum fun ℓ _ => hslice ℓ
      _ = (2 * (B : ℝ) + 1) * ((n.choose ⌊δ * n⌋₊ : ℝ) * (576 / γ) ^ ⌊δ * n⌋₊ * T) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
  calc prob (bernMat p (Fin (n - 1)) (Fin n))
        (fun M => ∃ x ∈ Comp n δ (γ / 384),
          l2norm ((shiftMat s M).mulVec x) ≤ γ / 2 * Real.sqrt n)
      ≤ prob (bernMat p (Fin (n - 1)) (Fin n))
          (fun M => ¬NormEvent p n M ∨ ∃ ℓ ∈ Finset.Icc (-(B : ℤ)) B, ∃ x' ∈ Nf ℓ,
            l2norm ((shiftMat s M).mulVec x') ≤ γ * Real.sqrt n) :=
        prob_mono hlaw.nonneg hincl
    _ ≤ prob (bernMat p (Fin (n - 1)) (Fin n)) (fun M => ¬NormEvent p n M)
          + prob (bernMat p (Fin (n - 1)) (Fin n))
            (fun M => ∃ ℓ ∈ Finset.Icc (-(B : ℤ)) B, ∃ x' ∈ Nf ℓ,
              l2norm ((shiftMat s M).mulVec x') ≤ γ * Real.sqrt n) :=
        prob_or_le hlaw.nonneg _ _
    _ ≤ (1 / 2) ^ n + (2 * (B : ℝ) + 1) *
          ((n.choose ⌊δ * n⌋₊ : ℝ) * (576 / γ) ^ ⌊δ * n⌋₊ * T) :=
        add_le_add hE hU

/-- **Proposition 3.6** (compressible vectors; TeX 425-434) from the
Lévy–Kolmogorov–Rogozin inequality for weighted Bernoulli sums. -/
theorem compressible_of_lkrBernoulli (h : Statements.lkrBernoulli) :
    Statements.compressible := by
  intro ε p hε hε1 hp0 hp1
  obtain ⟨γ₁, hγ₁, haux⟩ := auxSingleVector_holds_of_lkrBernoulli h p hp0 hp1
  -- the constants
  obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀ : ℝ, γ₀ = min γ₁ 1 := ⟨_, rfl⟩
  have hγ₀pos : 0 < γ₀ := by
    rw [hγ₀]
    exact lt_min hγ₁ one_pos
  have hγ₀le1 : γ₀ ≤ 1 := by
    rw [hγ₀]
    exact min_le_right _ _
  have hγ₀le : γ₀ ≤ γ₁ := by
    rw [hγ₀]
    exact min_le_left _ _
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 576 / γ₀ := ⟨_, rfl⟩
  have hG1 : 1 ≤ G := by
    rw [hG, le_div_iff₀ hγ₀pos]
    linarith
  have hG8 : 0 < G + 8 := by linarith
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ε / (4 * (G + 8)) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by
    rw [hτ]
    exact div_pos hε (mul_pos (by norm_num) hG8)
  have hτε : τ * (G + 8) = ε / 4 := by
    rw [hτ, div_mul_eq_mul_div, mul_div_mul_right _ _ hG8.ne']
  have hτ1 : τ < 1 := by
    nlinarith [mul_nonneg hτ0.le (sub_nonneg.mpr hG1)]
  have hδ1 : τ ^ 2 < 1 := by nlinarith
  have hδ0 : 0 < τ ^ 2 := by positivity
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = γ₀ * τ := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by
    rw [hγdef]
    exact mul_pos hγ₀pos hτ0
  have hγ1 : γ ≤ 1 := by
    rw [hγdef]
    calc γ₀ * τ ≤ 1 * 1 := mul_le_mul hγ₀le1 hτ1.le hτ0.le zero_le_one
      _ = 1 := one_mul 1
  have e576 : 576 / γ = G / τ := by
    rw [hγdef, hG, div_div]
  obtain ⟨B, hB⟩ : ∃ B : ℕ, 5 + 96 / γ ≤ B := ⟨⌈5 + 96 / γ⌉₊, Nat.le_ceil _⟩
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, 6 * (2 * (B : ℝ) + 1) / ε ≤ n₀ :=
    ⟨⌈6 * (2 * (B : ℝ) + 1) / ε⌉₊, Nat.le_ceil _⟩
  refine ⟨max n₀ 2, γ / 2, τ ^ 2, γ / 384, by positivity, hδ0, hδ1, by positivity,
    by linarith, ?_⟩
  intro n hn s
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hnn₀ : (n₀ : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left _ _) hn
  have hq : 1 / 2 ≤ 1 - p := by linarith
  have hlaw := isLaw_bernMat hp0.le (by linarith : p ≤ 1) (Fin (n - 1)) (Fin n)
  -- Lemma 3.5 at one unit vector, with `ε = τ²`
  have hpt : ∀ x ∈ sphere n, prob (bernMat p (Fin (n - 1)) (Fin n))
        (fun M => l2norm ((shiftMat s M).mulVec x) ≤ γ * Real.sqrt n)
      ≤ (Real.exp 1 / τ ^ 2) ^ (τ ^ 2 * ((n : ℝ) - 1)) *
          (1 - p) ^ (((n : ℝ) - 1) * (1 - τ ^ 2)) := by
    intro x hx
    refine le_trans (prob_mono hlaw.nonneg fun M hM => ?_)
      (haux (τ ^ 2) hδ0 hδ1.le n hn2 s x hx)
    have hs : Real.sqrt (τ ^ 2 * n) = τ * Real.sqrt n := by
      rw [Real.sqrt_mul (sq_nonneg τ), Real.sqrt_sq hτ0.le]
    rw [hs]
    refine le_trans hM ?_
    rw [hγdef, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγ₀le hτ0.le)
      (Real.sqrt_nonneg _)
  have hT : 0 ≤ (Real.exp 1 / τ ^ 2) ^ (τ ^ 2 * ((n : ℝ) - 1)) *
      (1 - p) ^ (((n : ℝ) - 1) * (1 - τ ^ 2)) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by linarith) _)
  have hmain := comp_prob_le hp0 hp1 hn2 s (δ := τ ^ 2) (γ := γ) hδ1.le hγ0 (by linarith) hT
    hpt B hB
  -- the numerical conclusion
  have hterm := main_term_le hq hτ0 hτ1.le hG1 n (by omega)
  rw [hτε, ← e576] at hterm
  have hW : (0 : ℝ) ≤ 2 * (B : ℝ) + 1 := by positivity
  have htot := total_le hq (by linarith) hε hε1 hW (n := n) (hn₀.trans hnn₀)
  exact hmain.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hterm hW)).trans htot)

end

end Tikhomirov.Compressible
