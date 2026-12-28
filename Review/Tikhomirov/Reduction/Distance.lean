module

public import Review.Tikhomirov.Statements
public import Review.Tikhomirov.Reduction.Spread

@[expose] public section

/-!
# Formula (3.1): invertibility via distance

Proof of `Statements.compIncompReduction` (TeX 342-354; Rudelson–Vershynin
2008, formula (3.2) and Lemma 3.5, cited in the paper without proof).

The distance from a column to the span of the others is not used. Its role is
played by the following property of a square matrix `M` and a column `k`
(`NearCol ε M k`): *every* unit vector `Z` orthogonal to all columns of `M`
other than the `k`-th has `|⟨col_k(M), Z⟩| ≤ ε`. It is a property of the matrix
alone, so column exchangeability applies to it.

* `nearCol_of_l2norm_le` (Cauchy–Schwarz): if `‖M x‖₂ ≤ τ` and `|x k| ≥ a > 0`
  then `NearCol (τ / a) M k`, because `⟨M x, Z⟩ = x_k ⟨col_k(M), Z⟩` for such `Z`.
* `nearCount_gt_of_incomp`, `smin_le_cases` (deterministic core): if
  `‖M x‖₂ ≤ t / √N` for an incompressible `x` (`N = n + 1` the size) then more
  than `δ N` columns `k` have `NearCol (t / ν) M k` (by the spread lemma); so
  if `smin M ≤ t / √N` then this holds or `‖M x‖₂ ≤ t / √N` for a compressible
  `x`.
* `prob_nearCol_eq`: under column exchangeability the probability of
  `NearCol ε (A ω) k` does not depend on `k`.
* `prob_smin_le_nearCol`: Markov's inequality for the number of such columns
  gives `P{smin ≤ t/√N} ≤ P{compressible} + δ⁻¹ P{NearCol (t/ν) A last}`.
* `prob_smin_le_comp_add_incomp`, `prob_incomp_le`: the first and the second
  inequality of the display (3.1) separately.
* `prob_smin_le`: `NearCol (t/ν) (A ω) last` implies `|⟨col_last, Y ω⟩| ≤ t/ν`
  for the given unit normal `Y ω`. This is formula (3.1); it needs `δ > 0` and
  `ν > 0` only.
* `compIncompReduction_holds : Statements.compIncompReduction`.
-/

namespace Tikhomirov.Reduction

open Finset

noncomputable section

/-! ## Linear algebra -/

/-- Cauchy–Schwarz against a unit vector: `|⟨v, Z⟩| ≤ ‖v‖₂`. -/
theorem abs_sum_mul_le_l2norm {N : ℕ} (v : Fin N → ℝ) {Z : Fin N → ℝ} (hZ : Z ∈ sphere N) :
    |∑ i, v i * Z i| ≤ l2norm v := by
  have hZ' : ∑ i, Z i ^ 2 = 1 := hZ
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ v Z
  rw [hZ', mul_one] at h
  exact Real.abs_le_sqrt h

/-- `⟨M x, Z⟩ = ∑_j x_j ⟨col_j(M), Z⟩`. -/
theorem sum_mulVec_mul {m N : ℕ} (M : Matrix (Fin m) (Fin N) ℝ) (x : Fin N → ℝ)
    (Z : Fin m → ℝ) :
    ∑ i, M.mulVec x i * Z i = ∑ j, x j * ∑ i, M i j * Z i := by
  simp only [Matrix.mulVec, dotProduct, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring

/-- If `Z` is orthogonal to all columns of `M` except the `k`-th, then
`⟨M x, Z⟩ = x_k ⟨col_k(M), Z⟩`. -/
theorem sum_mulVec_mul_of_orth {m N : ℕ} (M : Matrix (Fin m) (Fin N) ℝ) (x : Fin N → ℝ)
    (Z : Fin m → ℝ) (k : Fin N) (horth : ∀ j, j ≠ k → ∑ i, M i j * Z i = 0) :
    ∑ i, M.mulVec x i * Z i = x k * ∑ i, M i k * Z i := by
  rw [sum_mulVec_mul]
  refine Fintype.sum_eq_single k fun j hj => ?_
  rw [horth j hj, mul_zero]

/-- Column `k` of the square matrix `M` is `ε`-close to the span of the other
columns, in the form used here: every unit vector `Z` orthogonal to all
columns other than the `k`-th has `|⟨col_k(M), Z⟩| ≤ ε`. (Such `Z` exist, see
`exists_unit_normal_of_ne` in `BernMat.lean`; when the other columns are
independent, `Z` is unique up to sign and `|⟨col_k(M), Z⟩|` is the distance from
`col_k(M)` to their span. Neither fact is needed.) -/
def NearCol {N : ℕ} (ε : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (k : Fin N) : Prop :=
  ∀ Z ∈ sphere N, (∀ j, j ≠ k → ∑ i, M i j * Z i = 0) → |∑ i, M i k * Z i| ≤ ε

/-- If `‖M x‖₂ ≤ τ` and `|x k| ≥ a > 0`, then column `k` is `τ / a`-close to the
span of the others. -/
theorem nearCol_of_l2norm_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) {x : Fin N → ℝ} {τ a : ℝ}
    (hx : l2norm (M.mulVec x) ≤ τ) (ha : 0 < a) {k : Fin N} (hk : a ≤ |x k|) :
    NearCol (τ / a) M k := by
  intro Z hZ horth
  have h1 : |∑ i, M.mulVec x i * Z i| ≤ τ := (abs_sum_mul_le_l2norm _ hZ).trans hx
  rw [sum_mulVec_mul_of_orth M x Z k horth, abs_mul] at h1
  rw [le_div_iff₀ ha]
  calc |∑ i, M i k * Z i| * a ≤ |∑ i, M i k * Z i| * |x k| :=
        mul_le_mul_of_nonneg_left hk (abs_nonneg _)
    _ = |x k| * |∑ i, M i k * Z i| := mul_comm _ _
    _ ≤ τ := h1

/-- Permuting the columns permutes the property `NearCol`. -/
theorem nearCol_submatrix {N : ℕ} (ε : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) (k : Fin N) :
    NearCol ε (M.submatrix id σ) k ↔ NearCol ε M (σ k) := by
  simp only [NearCol, Matrix.submatrix_apply, id_eq]
  constructor
  · intro h Z hZ horth
    exact h Z hZ fun j hj => horth (σ j) fun h' => hj (σ.injective h')
  · intro h Z hZ horth
    refine h Z hZ fun j hj => ?_
    have h2 := horth (σ.symm j) (by
      intro h'
      apply hj
      rw [← h', σ.apply_symm_apply])
    rw [σ.apply_symm_apply] at h2
    exact h2

/-- The number of columns that are `ε`-close to the span of the others. -/
def nearCount {N : ℕ} (ε : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ k, ind (NearCol ε M k)

theorem nearCount_nonneg {N : ℕ} (ε : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) : 0 ≤ nearCount ε M :=
  sum_nonneg fun _ _ => ind_nonneg _

/-- **Deterministic core of the second inequality of formula (3.1)**
(Rudelson–Vershynin, Lemma 3.5). If `‖M x‖₂ ≤ t / √(n+1)` for some
incompressible `x`, then more than `δ (n+1)` columns of the `(n+1) × (n+1)`
matrix `M` are `t/ν`-close to the span of the others. -/
theorem nearCount_gt_of_incomp {n : ℕ} {δ ν t : ℝ} (hν : 0 < ν)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ Incomp (n + 1) δ ν)
    (hxle : l2norm (M.mulVec x) ≤ t / Real.sqrt ((n : ℝ) + 1)) :
    δ * ((n : ℝ) + 1) < nearCount (t / ν) M := by
  have hsqrt : 0 < Real.sqrt ((n : ℝ) + 1) :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) one_pos)
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
  have hsp : δ * ((n : ℝ) + 1) < ((spreadSet ν x).card : ℝ) := by
    have h0 := card_spreadSet_gt hν.le hx
    rwa [hcast] at h0
  refine hsp.trans_le ?_
  have hS : ∀ k ∈ spreadSet ν x, ind (NearCol (t / ν) M k) = 1 := by
    intro k hk
    apply ind_of
    have hk' : ν / Real.sqrt ((n : ℝ) + 1) ≤ |x k| := by
      have h0 := mem_spreadSet.mp hk
      rwa [hcast] at h0
    have h1 := nearCol_of_l2norm_le M hxle (div_pos hν hsqrt) hk'
    rwa [div_div_div_cancel_right₀ hsqrt.ne'] at h1
  calc ((spreadSet ν x).card : ℝ) = ∑ _k ∈ spreadSet ν x, (1 : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ k ∈ spreadSet ν x, ind (NearCol (t / ν) M k) :=
        sum_congr rfl fun k hk => (hS k hk).symm
    _ ≤ nearCount (t / ν) M :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => ind_nonneg _

/-- **Deterministic core of formula (3.1).** If `s_min(M) ≤ t / √(n+1)` for an
`(n+1) × (n+1)` matrix `M`, then either `‖M x‖₂ ≤ t / √(n+1)` for some
compressible `x`, or more than `δ (n+1)` columns of `M` are `t/ν`-close to the
span of the others. -/
theorem smin_le_cases {n : ℕ} {δ ν t : ℝ} (hν : 0 < ν)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (h : smin M ≤ t / Real.sqrt ((n : ℝ) + 1)) :
    (∃ x ∈ Comp (n + 1) δ ν, l2norm (M.mulVec x) ≤ t / Real.sqrt ((n : ℝ) + 1))
      ∨ δ * ((n : ℝ) + 1) < nearCount (t / ν) M := by
  obtain ⟨x, hx, hxle⟩ := exists_of_smin_le (Nat.succ_pos n) M h
  by_cases hc : x ∈ Comp (n + 1) δ ν
  · exact Or.inl ⟨x, hc, hxle⟩
  · exact Or.inr (nearCount_gt_of_incomp hν M ⟨hx, hc⟩ hxle)

/-! ## Probability -/

section Prob

variable {Ω : Type*} [Fintype Ω]

/-- Under column exchangeability, the probability that column `k` is `ε`-close
to the span of the others does not depend on `k`. -/
theorem prob_nearCol_eq {n : ℕ} (μ : Ω → ℝ) (A : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hex : ∀ (σ : Equiv.Perm (Fin (n + 1))) (E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → Prop),
      prob μ (fun ω => E ((A ω).submatrix id σ)) = prob μ (fun ω => E (A ω)))
    (ε : ℝ) (k : Fin (n + 1)) :
    prob μ (fun ω => NearCol ε (A ω) k) = prob μ (fun ω => NearCol ε (A ω) (Fin.last n)) := by
  have h : prob μ (fun ω => NearCol ε ((A ω).submatrix id (Equiv.swap k (Fin.last n)))
      (Fin.last n)) = prob μ (fun ω => NearCol ε (A ω) (Fin.last n)) :=
    hex (Equiv.swap k (Fin.last n)) fun M => NearCol ε M (Fin.last n)
  rw [← h]
  refine prob_congr μ fun ω => ?_
  rw [nearCol_submatrix, Equiv.swap_apply_right]

/-- Markov's inequality for the number of columns close to the span of the
others, for a column-exchangeable random matrix. -/
theorem prob_nearCount_le {n : ℕ} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (A : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hex : ∀ (σ : Equiv.Perm (Fin (n + 1))) (E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → Prop),
      prob μ (fun ω => E ((A ω).submatrix id σ)) = prob μ (fun ω => E (A ω)))
    {δ : ℝ} (hδ : 0 < δ) (ε : ℝ) :
    prob μ (fun ω => δ * ((n : ℝ) + 1) < nearCount ε (A ω))
      ≤ δ⁻¹ * prob μ (fun ω => NearCol ε (A ω) (Fin.last n)) := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) one_pos
  have hδN : 0 < δ * ((n : ℝ) + 1) := mul_pos hδ hN
  have hmarkov : prob μ (fun ω => δ * ((n : ℝ) + 1) < nearCount ε (A ω))
      ≤ expect μ (fun ω => (δ * ((n : ℝ) + 1))⁻¹ * nearCount ε (A ω)) := by
    refine prob_le_expect hμ fun ω => ind_le_of_imp
      (mul_nonneg (inv_nonneg.mpr hδN.le) (nearCount_nonneg _ _)) fun h => ?_
    show (1 : ℝ) ≤ (δ * ((n : ℝ) + 1))⁻¹ * nearCount ε (A ω)
    rw [← div_eq_inv_mul, le_div_iff₀ hδN, one_mul]
    exact h.le
  have hexp : expect μ (fun ω => (δ * ((n : ℝ) + 1))⁻¹ * nearCount ε (A ω))
      = δ⁻¹ * prob μ (fun ω => NearCol ε (A ω) (Fin.last n)) := by
    calc expect μ (fun ω => (δ * ((n : ℝ) + 1))⁻¹ * nearCount ε (A ω))
        = ∑ ω, (δ * ((n : ℝ) + 1))⁻¹ * ∑ k, μ ω * ind (NearCol ε (A ω) k) := by
          refine sum_congr rfl fun ω _ => ?_
          rw [← mul_sum]
          exact mul_left_comm _ _ _
      _ = (δ * ((n : ℝ) + 1))⁻¹ * ∑ k, prob μ (fun ω => NearCol ε (A ω) k) := by
          rw [← mul_sum, sum_comm]
          rfl
      _ = (δ * ((n : ℝ) + 1))⁻¹
            * ∑ _k : Fin (n + 1), prob μ (fun ω => NearCol ε (A ω) (Fin.last n)) := by
          congr 1
          exact sum_congr rfl fun k _ => prob_nearCol_eq μ A hex ε k
      _ = (δ * ((n : ℝ) + 1))⁻¹
            * (((n : ℝ) + 1) * prob μ (fun ω => NearCol ε (A ω) (Fin.last n))) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      _ = δ⁻¹ * prob μ (fun ω => NearCol ε (A ω) (Fin.last n)) := by
          rw [mul_inv, mul_assoc, inv_mul_cancel_left₀ hN.ne']
  exact hmarkov.trans_eq hexp

/-- **The second inequality of formula (3.1)** (TeX 348-350;
Rudelson–Vershynin, Lemma 3.5), for `δ > 0`, `ν > 0` and any real `t`:
`P{‖A x‖₂ ≤ t/√(n+1) for some x ∈ Incomp_{n+1}(δ,ν)} ≤ δ⁻¹ P{|⟨col_{n+1}(A), Y⟩| ≤ t/ν}`
for a column-exchangeable `(n+1) × (n+1)` random matrix `A` and any function
`Y` of the outcome whose values are unit vectors orthogonal to the first `n`
columns. -/
theorem prob_incomp_le {n : ℕ} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (A : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hex : ∀ (σ : Equiv.Perm (Fin (n + 1))) (E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → Prop),
      prob μ (fun ω => E ((A ω).submatrix id σ)) = prob μ (fun ω => E (A ω)))
    (Y : Ω → Fin (n + 1) → ℝ) (hY : ∀ ω, Y ω ∈ sphere (n + 1))
    (horth : ∀ ω, ∀ j : Fin (n + 1), j ≠ Fin.last n → ∑ i, A ω i j * Y ω i = 0)
    {δ ν : ℝ} (hδ : 0 < δ) (hν : 0 < ν) (t : ℝ) :
    prob μ (fun ω => ∃ x ∈ Incomp (n + 1) δ ν,
          l2norm ((A ω).mulVec x) ≤ t / Real.sqrt ((n : ℝ) + 1))
      ≤ δ⁻¹ * prob μ (fun ω => |∑ i, A ω i (Fin.last n) * Y ω i| ≤ t / ν) := by
  have h1 : prob μ (fun ω => ∃ x ∈ Incomp (n + 1) δ ν,
          l2norm ((A ω).mulVec x) ≤ t / Real.sqrt ((n : ℝ) + 1))
      ≤ prob μ (fun ω => δ * ((n : ℝ) + 1) < nearCount (t / ν) (A ω)) :=
    prob_mono hμ fun ω h => by
      obtain ⟨x, hx, hxle⟩ := h
      exact nearCount_gt_of_incomp hν (A ω) hx hxle
  have h2 : prob μ (fun ω => δ * ((n : ℝ) + 1) < nearCount (t / ν) (A ω))
      ≤ δ⁻¹ * prob μ (fun ω => NearCol (t / ν) (A ω) (Fin.last n)) :=
    prob_nearCount_le hμ A hex hδ (t / ν)
  have h3 : prob μ (fun ω => NearCol (t / ν) (A ω) (Fin.last n))
      ≤ prob μ (fun ω => |∑ i, A ω i (Fin.last n) * Y ω i| ≤ t / ν) :=
    prob_mono hμ fun ω h => h (Y ω) (hY ω) (horth ω)
  have h4 : δ⁻¹ * prob μ (fun ω => NearCol (t / ν) (A ω) (Fin.last n))
      ≤ δ⁻¹ * prob μ (fun ω => |∑ i, A ω i (Fin.last n) * Y ω i| ≤ t / ν) :=
    mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hδ.le)
  exact h1.trans (h2.trans h4)

/-- **The first inequality of formula (3.1)** (TeX 346-348): the union bound
over compressible and incompressible vectors, for a random `m × n` matrix with
`n ≥ 1` columns on a finite space with nonnegative weights. -/
theorem prob_smin_le_comp_add_incomp {m n : ℕ} (hn : 0 < n) {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (A : Ω → Matrix (Fin m) (Fin n) ℝ) (δ ν τ : ℝ) :
    prob μ (fun ω => smin (A ω) ≤ τ)
      ≤ prob μ (fun ω => ∃ x ∈ Comp n δ ν, l2norm ((A ω).mulVec x) ≤ τ)
        + prob μ (fun ω => ∃ x ∈ Incomp n δ ν, l2norm ((A ω).mulVec x) ≤ τ) := by
  have h1 : prob μ (fun ω => smin (A ω) ≤ τ)
      ≤ prob μ (fun ω => (∃ x ∈ Comp n δ ν, l2norm ((A ω).mulVec x) ≤ τ)
          ∨ ∃ x ∈ Incomp n δ ν, l2norm ((A ω).mulVec x) ≤ τ) :=
    prob_mono hμ fun ω h => (smin_le_iff_comp_or_incomp hn (A ω) δ ν τ).mp h
  exact h1.trans (prob_or_le hμ _ _)

/-- Formula (3.1) with the matrix event `NearCol` in place of the event of the
given normal vector: for a column-exchangeable `(n+1) × (n+1)` random matrix,
`P{s_min ≤ t/√(n+1)} ≤ P{‖A x‖₂ ≤ t/√(n+1) for some x ∈ Comp} + δ⁻¹ P{column
n+1 is t/ν-close to the span of the others}`. No normal vector is involved. -/
theorem prob_smin_le_nearCol {n : ℕ} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (A : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hex : ∀ (σ : Equiv.Perm (Fin (n + 1))) (E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → Prop),
      prob μ (fun ω => E ((A ω).submatrix id σ)) = prob μ (fun ω => E (A ω)))
    {δ ν : ℝ} (hδ : 0 < δ) (hν : 0 < ν) (t : ℝ) :
    prob μ (fun ω => smin (A ω) ≤ t / Real.sqrt ((n : ℝ) + 1))
      ≤ prob μ (fun ω => ∃ x ∈ Comp (n + 1) δ ν,
            l2norm ((A ω).mulVec x) ≤ t / Real.sqrt ((n : ℝ) + 1))
        + δ⁻¹ * prob μ (fun ω => NearCol (t / ν) (A ω) (Fin.last n)) := by
  have h1 : prob μ (fun ω => smin (A ω) ≤ t / Real.sqrt ((n : ℝ) + 1))
      ≤ prob μ (fun ω => (∃ x ∈ Comp (n + 1) δ ν,
            l2norm ((A ω).mulVec x) ≤ t / Real.sqrt ((n : ℝ) + 1))
          ∨ δ * ((n : ℝ) + 1) < nearCount (t / ν) (A ω)) :=
    prob_mono hμ fun ω h => smin_le_cases hν (A ω) h
  have h2 : prob μ (fun ω => (∃ x ∈ Comp (n + 1) δ ν,
            l2norm ((A ω).mulVec x) ≤ t / Real.sqrt ((n : ℝ) + 1))
          ∨ δ * ((n : ℝ) + 1) < nearCount (t / ν) (A ω))
      ≤ prob μ (fun ω => ∃ x ∈ Comp (n + 1) δ ν,
            l2norm ((A ω).mulVec x) ≤ t / Real.sqrt ((n : ℝ) + 1))
        + prob μ (fun ω => δ * ((n : ℝ) + 1) < nearCount (t / ν) (A ω)) :=
    prob_or_le hμ _ _
  have h3 : prob μ (fun ω => δ * ((n : ℝ) + 1) < nearCount (t / ν) (A ω))
      ≤ δ⁻¹ * prob μ (fun ω => NearCol (t / ν) (A ω) (Fin.last n)) :=
    prob_nearCount_le hμ A hex hδ (t / ν)
  linarith

/-- **Formula (3.1)** (TeX 342-354), for `δ > 0`, `ν > 0` and any real `t`: for
a column-exchangeable `(n+1) × (n+1)` random matrix `A` on a finite space with
nonnegative weights and any function `Y` of the outcome whose values are unit
vectors orthogonal to the first `n` columns,
`P{s_min(A) ≤ t/√(n+1)} ≤ P{‖A x‖₂ ≤ t/√(n+1) for some x ∈ Comp_{n+1}(δ,ν)}
  + δ⁻¹ P{|⟨col_{n+1}(A), Y⟩| ≤ t/ν}`. -/
theorem prob_smin_le {n : ℕ} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (A : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hex : ∀ (σ : Equiv.Perm (Fin (n + 1))) (E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → Prop),
      prob μ (fun ω => E ((A ω).submatrix id σ)) = prob μ (fun ω => E (A ω)))
    (Y : Ω → Fin (n + 1) → ℝ) (hY : ∀ ω, Y ω ∈ sphere (n + 1))
    (horth : ∀ ω, ∀ j : Fin (n + 1), j ≠ Fin.last n → ∑ i, A ω i j * Y ω i = 0)
    {δ ν : ℝ} (hδ : 0 < δ) (hν : 0 < ν) (t : ℝ) :
    prob μ (fun ω => smin (A ω) ≤ t / Real.sqrt ((n : ℝ) + 1))
      ≤ prob μ (fun ω => ∃ x ∈ Comp (n + 1) δ ν,
            l2norm ((A ω).mulVec x) ≤ t / Real.sqrt ((n : ℝ) + 1))
        + δ⁻¹ * prob μ (fun ω => |∑ i, A ω i (Fin.last n) * Y ω i| ≤ t / ν) := by
  have h1 : prob μ (fun ω => smin (A ω) ≤ t / Real.sqrt ((n : ℝ) + 1))
      ≤ prob μ (fun ω => ∃ x ∈ Comp (n + 1) δ ν,
            l2norm ((A ω).mulVec x) ≤ t / Real.sqrt ((n : ℝ) + 1))
        + δ⁻¹ * prob μ (fun ω => NearCol (t / ν) (A ω) (Fin.last n)) :=
    prob_smin_le_nearCol hμ A hex hδ hν t
  have h2 : prob μ (fun ω => NearCol (t / ν) (A ω) (Fin.last n))
      ≤ prob μ (fun ω => |∑ i, A ω i (Fin.last n) * Y ω i| ≤ t / ν) :=
    prob_mono hμ fun ω h => h (Y ω) (hY ω) (horth ω)
  have h3 : δ⁻¹ * prob μ (fun ω => NearCol (t / ν) (A ω) (Fin.last n))
      ≤ δ⁻¹ * prob μ (fun ω => |∑ i, A ω i (Fin.last n) * Y ω i| ≤ t / ν) :=
    mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hδ.le)
  linarith

end Prob

/-- **Formula (3.1) of the paper** (TeX 342-354), as stated in
`Statements.lean`. The hypotheses `δ < 1`, `ν < 1`, `0 < t` and the total mass
`1` of `μ` are not used. -/
theorem compIncompReduction_holds : Statements.compIncompReduction := by
  unfold Statements.compIncompReduction
  intro n Ω inst μ hμ A hex Y hY horth δ ν t hδ _ hν _ _
  exact prob_smin_le hμ.nonneg A hex Y hY horth hδ hν t

end

end Tikhomirov.Reduction
