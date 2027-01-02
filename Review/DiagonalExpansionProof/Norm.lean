module

public import Review.DiagonalExpansionProof.Functional
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-! # The truncated coefficient norm

nrm f = Σ_{k ≤ K} |f_k| λ^k is submultiplicative. The derivation D and first order equations D f = g f. -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalExpansion
open Finset PowerSeries

variable (K : ℕ) (l : ℝ)

/-- Σ_{k ≤ K} |f_k| λ^k. -/
def nrm (f : PowerSeries ℝ) : ℝ := ∑ k ∈ range (K + 1), |coeff k f| * l ^ k

variable {K l}

theorem nrm_nonneg (hl : 0 ≤ l) (f : PowerSeries ℝ) : 0 ≤ nrm K l f :=
  sum_nonneg fun _ _ => by positivity

theorem nrm_mono_trunc {K' : ℕ} (h : K ≤ K') (hl : 0 ≤ l) (f : PowerSeries ℝ) : nrm K l f ≤ nrm K' l f :=
  sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity

theorem nrm_le_of (hl : 0 ≤ l) {f g : PowerSeries ℝ} (h : ∀ k ≤ K, |coeff k f| ≤ |coeff k g|) : nrm K l f ≤ nrm K l g :=
  sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (h k (by simpa [Nat.lt_succ_iff] using hk)) (by positivity)

@[simp] theorem nrm_zero : nrm K l 0 = 0 := by simp [nrm]

theorem nrm_eq_zero {f : PowerSeries ℝ} (h : ∀ k ≤ K, coeff k f = 0) : nrm K l f = 0 :=
  sum_eq_zero fun k hk => by rw [h k (by simpa [Nat.lt_succ_iff] using hk)]; simp

theorem nrm_add (hl : 0 ≤ l) (f g : PowerSeries ℝ) : nrm K l (f + g) ≤ nrm K l f + nrm K l g := by
  rw [nrm, nrm, nrm, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)

theorem nrm_smul (c : ℝ) (f : PowerSeries ℝ) : nrm K l (c • f) = |c| * nrm K l f := by
  rw [nrm, nrm, mul_sum]
  exact sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, abs_mul, mul_assoc]

theorem nrm_neg (f : PowerSeries ℝ) : nrm K l (-f) = nrm K l f := by
  rw [← neg_one_smul ℝ f, nrm_smul]; simp

theorem nrm_sub (hl : 0 ≤ l) (f g : PowerSeries ℝ) : nrm K l (f - g) ≤ nrm K l f + nrm K l g := by
  rw [sub_eq_add_neg, ← nrm_neg g]; exact nrm_add hl _ _

theorem nrm_sum (hl : 0 ≤ l) {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℝ) :
    nrm K l (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nrm K l (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha]; exact (nrm_add hl _ _).trans (by linarith)

theorem nrm_mul (hl : 0 ≤ l) (f g : PowerSeries ℝ) : nrm K l (f * g) ≤ nrm K l f * nrm K l g := by
  set u : ℕ → ℝ := fun k => |coeff k f| * l ^ k with hu
  set v : ℕ → ℝ := fun k => |coeff k g| * l ^ k with hv
  have hu0 : ∀ k, 0 ≤ u k := fun k => by positivity
  have hv0 : ∀ k, 0 ≤ v k := fun k => by positivity
  have h1 : nrm K l (f * g) ≤ ∑ k ∈ range (K + 1), ∑ p ∈ antidiagonal k, u p.1 * v p.2 := by
    refine sum_le_sum fun k _ => ?_
    rw [coeff_mul]
    calc _ ≤ (∑ p ∈ antidiagonal k, |coeff p.1 f * coeff p.2 g|) * l ^ k :=
          mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
      _ = _ := by
        rw [sum_mul]
        refine sum_congr rfl fun p hp => ?_
        rw [← mem_antidiagonal.mp hp, abs_mul, pow_add]; simp only [hu, hv]; ring
  refine h1.trans ?_
  rw [nrm, nrm, sum_mul_sum, ← sum_product']
  have h2 : ∑ k ∈ range (K + 1), ∑ p ∈ antidiagonal k, u p.1 * v p.2 =
      ∑ p ∈ (range (K + 1) ×ˢ range (K + 1)) with p.1 + p.2 ∈ range (K + 1), u p.1 * v p.2 := by
    rw [← sum_fiberwise_of_maps_to (s := {p ∈ range (K + 1) ×ˢ range (K + 1) | p.1 + p.2 ∈ range (K + 1)})
      (t := range (K + 1)) (g := fun p => p.1 + p.2) (fun p hp => (mem_filter.mp hp).2)]
    refine sum_congr rfl fun k hk => sum_congr ?_ fun _ _ => rfl
    ext ⟨a, b⟩
    simp only [mem_antidiagonal, mem_filter, mem_product, mem_range] at hk ⊢
    omega
  rw [h2]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => mul_nonneg (hu0 _) (hv0 _)

theorem nrm_D_ge (hl : 0 ≤ l) (f : PowerSeries ℝ) (h0 : coeff 0 f = 0) : nrm K l f ≤ nrm K l (D f) := by
  refine nrm_le_of hl fun k _ => ?_
  rw [coeff_D, abs_mul]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [h0]; simp
  · have : (1 : ℝ) ≤ |(k : ℝ)| := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hk
    nlinarith [abs_nonneg (coeff k f)]

theorem D_mul (f g : PowerSeries ℝ) : D (f * g) = D f * g + f * D g := by
  ext k
  simp only [coeff_D, coeff_mul, map_add, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.mp hp]; push_cast; ring

theorem D_add (f g : PowerSeries ℝ) : D (f + g) = D f + D g := by
  ext k; simp [mul_add]

theorem D_smul (c : ℝ) (f : PowerSeries ℝ) : D (c • f) = c • D f := by
  ext k; simp; ring

theorem D_neg (f : PowerSeries ℝ) : D (-f) = -D f := by
  ext k; simp

theorem D_sub (f g : PowerSeries ℝ) : D (f - g) = D f - D g := by
  ext k; simp [mul_sub]

theorem D_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℝ) : D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  ext k; simp [mul_sum]

@[simp] theorem D_one : D 1 = 0 := by
  ext k; rcases k with _ | k <;> simp [coeff_one]

/-- The bound in `gron`. -/
def grow (c : ℝ) : ℝ := 2 * (1 + c) ^ (Nat.ceil (2 * c) + 1)

theorem nrm_succ (f : PowerSeries ℝ) : nrm (K + 1) l f = nrm K l f + |coeff (K + 1) f| * l ^ (K + 1) := by
  rw [nrm, sum_range_succ, ← nrm]

theorem gron_step (hl : 0 ≤ l) {f g : PowerSeries ℝ} {c : ℝ} (g0 : coeff 0 g = 0) (hf : D f = g * f)
    (hg : nrm (K + 1) l g ≤ c) : ((K : ℝ) + 1) * (|coeff (K + 1) f| * l ^ (K + 1)) ≤ c * nrm K l f := by
  -- replace f by its truncation
  have h1 : ((K : ℝ) + 1) * coeff (K + 1) f = ∑ p ∈ antidiagonal (K + 1), coeff p.1 g * coeff p.2 f := by
    have := congrArg (coeff (K + 1)) hf
    rw [coeff_D, coeff_mul] at this
    push_cast at this; exact this
  set f' : PowerSeries ℝ := PowerSeries.mk fun k => if k ≤ K then coeff k f else 0 with hf'
  have h2 : ∑ p ∈ antidiagonal (K + 1), coeff p.1 g * coeff p.2 f = coeff (K + 1) (g * f') := by
    rw [coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    have := mem_antidiagonal.mp hp
    rcases Nat.eq_zero_or_pos p.1 with h | h
    · rw [h, g0]; simp
    · rw [hf', coeff_mk, if_pos (by omega)]
  have h3 : nrm (K + 1) l f' = nrm K l f := by
    rw [nrm_succ, hf', coeff_mk, if_neg (by omega)]
    simp only [abs_zero, zero_mul, add_zero]
    refine sum_congr rfl fun k hk => ?_
    rw [coeff_mk, if_pos (by simpa [Nat.lt_succ_iff] using hk)]
  have h4 : |coeff (K + 1) (g * f')| * l ^ (K + 1) ≤ nrm (K + 1) l (g * f') :=
    single_le_sum (f := fun k => |coeff k (g * f')| * l ^ k) (fun k _ => by positivity) (self_mem_range_succ _)
  have h5 := (h4.trans (nrm_mul hl g f')).trans (mul_le_mul_of_nonneg_right hg (nrm_nonneg hl f'))
  rw [h3] at h5
  rw [← mul_assoc, ← abs_of_nonneg (show (0 : ℝ) ≤ (K : ℝ) + 1 by positivity), ← abs_mul, h1, h2]
  exact h5

/-- A series with constant coefficient 1 and D f = g f is bounded in terms of the norm of g. -/
theorem gron (hl : 0 ≤ l) {f g : PowerSeries ℝ} {c : ℝ} (hc : 0 ≤ c) (f0 : coeff 0 f = 1) (g0 : coeff 0 g = 0)
    (hf : D f = g * f) (hg : nrm K l g ≤ c) : nrm K l f ≤ grow c := by
  have base : ∀ k ≤ K, nrm k l f ≤ (1 + c) ^ k := by
    intro k
    induction k with
    | zero => intro _; simp [nrm, f0]
    | succ k ih =>
      intro hk
      have h1 := gron_step (K := k) hl g0 hf ((nrm_mono_trunc hk hl g).trans hg)
      have h2 := ih (by omega)
      have h3 : 0 ≤ |coeff (k + 1) f| * l ^ (k + 1) := by positivity
      have h4 : (0 : ℝ) ≤ k * (|coeff (k + 1) f| * l ^ (k + 1)) := by positivity
      have h5 : nrm (k + 1) l f = nrm k l f + |coeff (k + 1) f| * l ^ (k + 1) := nrm_succ f
      have h6 : (1 + c) * nrm k l f ≤ (1 + c) * (1 + c) ^ k := mul_le_mul_of_nonneg_left h2 (by linarith)
      rw [h5, pow_succ' (1 + c)]
      linarith
  set k0 := Nat.ceil (2 * c) + 1 with hk0
  have hk0' : 2 * c + 1 ≤ k0 := by rw [hk0]; push_cast; linarith [Nat.le_ceil (2 * c)]
  have h1c : 1 ≤ 1 + c := by linarith
  have hgr : grow c = 2 * (1 + c) ^ k0 := rfl
  have hpos : 0 < (1 + c) ^ k0 := by positivity
  rcases le_or_gt K k0 with h | h
  · refine (base K le_rfl).trans ?_
    have := pow_le_pow_right₀ h1c h
    rw [hgr]; linarith
  have h1 : (k0 : ℝ) * nrm K l f ≤ nrm K l (D f) + k0 * nrm k0 l f := by
    have hs : range (k0 + 1) ⊆ range (K + 1) := range_mono (by omega)
    have e1 : nrm K l f = ∑ k ∈ range (K + 1) \ range (k0 + 1), |coeff k f| * l ^ k + nrm k0 l f := (sum_sdiff hs).symm
    have e2 : nrm K l (D f) = ∑ k ∈ range (K + 1) \ range (k0 + 1), |coeff k (D f)| * l ^ k +
      ∑ k ∈ range (k0 + 1), |coeff k (D f)| * l ^ k := (sum_sdiff hs).symm
    rw [e1, e2, mul_add, mul_sum]
    have h2 : ∀ k ∈ range (K + 1) \ range (k0 + 1), (k0 : ℝ) * (|coeff k f| * l ^ k) ≤ |coeff k (D f)| * l ^ k := by
      intro k hk
      simp only [mem_sdiff, mem_range, not_lt] at hk
      rw [coeff_D, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ k by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k0 ≤ k)) (by positivity)
    have h3 : 0 ≤ ∑ k ∈ range (k0 + 1), |coeff k (D f)| * l ^ k := sum_nonneg fun _ _ => by positivity
    linarith [sum_le_sum h2]
  have h2 : nrm K l (D f) ≤ c * nrm K l f := by
    rw [hf]; exact (nrm_mul hl g f).trans (mul_le_mul_of_nonneg_right hg (nrm_nonneg hl f))
  have h3 := base k0 h.le
  have h4 := nrm_nonneg (K := K) hl f
  have hk : (0 : ℝ) < k0 := by linarith
  have h5 : (k0 : ℝ) * nrm K l f ≤ k0 * (2 * (1 + c) ^ k0) := by
    have : (k0 : ℝ) * nrm k0 l f ≤ k0 * (1 + c) ^ k0 := mul_le_mul_of_nonneg_left h3 hk.le
    nlinarith
  rw [hgr]
  exact le_of_mul_le_mul_left h5 hk

/-- The coefficients of the solution of D f = g f. -/
def sol (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (∑ j : Fin (k + 1), g (k + 1 - j) * sol g j) / (k + 1)

/-- The solution of D f = g f with constant coefficient 1. -/
theorem exists_solution (g : PowerSeries ℝ) (g0 : coeff 0 g = 0) : ∃ f : PowerSeries ℝ, coeff 0 f = 1 ∧ D f = g * f := by
  refine ⟨PowerSeries.mk (sol fun k => coeff k g), by rw [coeff_mk, sol], ?_⟩
  ext k
  rw [coeff_D, mul_comm g, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  cases k with
  | zero => simp [g0]
  | succ k =>
    rw [sum_range_succ, Nat.sub_self, g0, mul_zero, add_zero, coeff_mk, sol, ← Fin.sum_univ_eq_sum_range
      (fun j => coeff j (PowerSeries.mk (sol fun k => coeff k g)) * coeff (k + 1 - j) g)]
    push_cast
    rw [mul_div_cancel₀ _ (by positivity)]
    exact sum_congr rfl fun j _ => by rw [coeff_mk]; ring

end DiagonalExpansion
