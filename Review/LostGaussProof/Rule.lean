module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Averages over the zeros of the Chebyshev polynomials
-/

noncomputable section
open Finset
open scoped Classical
namespace FiniteMath.LostGauss

def angle (N k : ℕ) : ℝ := (2*k+1) * (Real.pi / (2*N))

def node (N k : ℕ) : ℝ := Real.cos (angle N k)

theorem cos_sum {N m : ℕ} (m0 : 0 < m) (hm : m < 2*N) :
    ∑ k ∈ range N, Real.cos (m * angle N k) = 0 := by
  have N0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set θ := Real.pi / (2*N) with hθ
  have e : θ * (2*N) = Real.pi := by rw [hθ]; field_simp
  have s0 : 0 < Real.sin (m * θ) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [← e, mul_comm]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hm) (by positivity)
  have tel : 2 * Real.sin (m*θ) * ∑ k ∈ range N, Real.cos (m * angle N k) =
      ∑ k ∈ range N, (Real.sin (m * (2*((k+1:ℕ):ℝ)) * θ) - Real.sin (m * (2*(k:ℝ)) * θ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : (m:ℝ) * (2*((k+1:ℕ):ℝ)) * θ = m * angle N k + m * θ := by
      simp only [angle, ← hθ]; push_cast; ring
    have h2 : (m:ℝ) * (2*(k:ℝ)) * θ = m * angle N k - m * θ := by
      simp only [angle, ← hθ]; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
  rw [Finset.sum_range_sub (fun k : ℕ => Real.sin (m * (2*(k:ℝ)) * θ))] at tel
  have h3 : (m:ℝ) * (2*(N:ℝ)) * θ = m * Real.pi := by rw [← e]; ring
  rw [h3, Real.sin_nat_mul_pi] at tel
  simp only [Nat.cast_zero, mul_zero, zero_mul, Real.sin_zero, sub_zero] at tel
  exact (mul_eq_zero.mp tel).resolve_left (by positivity)

/-- The span of the functions cos(mθ) with m ≤ d. -/
def waves (d : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ ((fun m : ℕ => fun θ : ℝ => Real.cos (m * θ)) '' Set.Iic d)

theorem wave_mem {m d : ℕ} (h : m ≤ d) : (fun θ : ℝ => Real.cos (m * θ)) ∈ waves d :=
  Submodule.subset_span ⟨m, h, rfl⟩

theorem waves_cos {d : ℕ} {g : ℝ → ℝ} (hg : g ∈ waves d) :
    (fun θ => Real.cos θ * g θ) ∈ waves (d+1) := by
  induction hg using Submodule.span_induction with
  | mem g h =>
    obtain ⟨m, hm, rfl⟩ := h
    have hm : m ≤ d := hm
    rcases m with _ | m
    · have := wave_mem (show 1 ≤ d+1 by omega)
      simpa using this
    · have h1 := wave_mem (show m+2 ≤ d+1 by omega)
      have h2 := wave_mem (show m ≤ d+1 by omega)
      have := (waves (d+1)).smul_mem (1/2:ℝ) ((waves (d+1)).add_mem h1 h2)
      convert this using 1
      funext θ
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have e1 : ((m+2:ℕ):ℝ) * θ = ((m+1:ℕ):ℝ) * θ + θ := by push_cast; ring
      have e2 : (m:ℝ) * θ = ((m+1:ℕ):ℝ) * θ - θ := by push_cast; ring
      rw [e1, e2, Real.cos_add, Real.cos_sub]; ring
  | zero =>
    simp only [Pi.zero_apply, mul_zero]
    exact (waves (d+1)).zero_mem
  | add f g _ _ hf hg =>
    have := (waves (d+1)).add_mem hf hg
    convert this using 1
    funext θ; simp [mul_add]
  | smul c f _ hf =>
    have := (waves (d+1)).smul_mem c hf
    convert this using 1
    funext θ; simp; ring

theorem pow_waves (d : ℕ) : (fun θ : ℝ => Real.cos θ ^ d) ∈ waves d := by
  induction d with
  | zero => simpa using wave_mem (le_refl 0)
  | succ d ih =>
    have := waves_cos ih
    simpa [pow_succ, mul_comm] using this

theorem waves_mean {d : ℕ} {g : ℝ → ℝ} (hg : g ∈ waves d) : ∃ a : ℝ, ∀ N : ℕ, d < 2*N →
    (∑ k ∈ range N, g (angle N k)) / N = a := by
  induction hg using Submodule.span_induction with
  | mem g h =>
    obtain ⟨m, hm, rfl⟩ := h
    have hm : m ≤ d := hm
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · refine ⟨1, fun N hN => ?_⟩
      have : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      simp [this]
    · exact ⟨0, fun N hN => by rw [cos_sum m0 (by omega), zero_div]⟩
  | zero => exact ⟨0, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    exact ⟨a+b, fun N hN => by rw [← ha N hN, ← hb N hN, ← add_div, ← Finset.sum_add_distrib]; rfl⟩
  | smul c f _ hf =>
    obtain ⟨a, ha⟩ := hf
    exact ⟨c*a, fun N hN => by rw [← ha N hN, ← mul_div_assoc, Finset.mul_sum]; rfl⟩

/-- The mean of the d-th power over the N nodes does not depend on N. -/
theorem mean_pow (d : ℕ) : ∃ a : ℝ, ∀ N : ℕ, d < 2*N → (∑ k ∈ range N, node N k ^ d) / N = a :=
  waves_mean (pow_waves d)

variable {r : ℕ}

/-- The sum of Q over all lists of r nodes. -/
def total (N : ℕ) (Q : MvPolynomial (Fin r) ℝ) : ℝ :=
  ∑ t ∈ Fintype.piFinset fun _ : Fin r => range N, MvPolynomial.eval (fun i => node N (t i)) Q

theorem product_rule (Q : MvPolynomial (Fin r) ℝ) : ∃ a : ℝ, ∀ N : ℕ,
    (∀ i, Q.degreeOf i < 2*N) → total N Q / N^r = a := by
  choose a ha using mean_pow
  refine ⟨∑ m ∈ Q.support, Q.coeff m * ∏ i, a (m i), fun N hN => ?_⟩
  simp only [total, MvPolynomial.eval_eq']
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← Finset.mul_sum, mul_div_assoc]
  congr 1
  rw [← Finset.prod_univ_sum (fun _ : Fin r => range N) fun i k => node N k ^ m i]
  have : (N:ℝ)^r = ∏ _i : Fin r, (N:ℝ) := by simp
  rw [this, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => ha _ N ((MvPolynomial.degreeOf_le_iff.mp le_rfl m hm).trans_lt (hN i))

theorem node_strict {N j k : ℕ} (h : j < k) (hk : k < N) : node N k < node N j := by
  have N0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have p : 0 < Real.pi / (2*N) := by positivity
  have jk : (j:ℝ) < k := by exact_mod_cast h
  have kN : (k:ℝ) + 1 ≤ N := by exact_mod_cast hk
  refine Real.strictAntiOn_cos ⟨by unfold angle; positivity, ?_⟩ ⟨by unfold angle; positivity, ?_⟩ ?_
  · have : angle N j ≤ (2*N) * (Real.pi / (2*N)) :=
      mul_le_mul_of_nonneg_right (by linarith) p.le
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  · have : angle N k ≤ (2*N) * (Real.pi / (2*N)) :=
      mul_le_mul_of_nonneg_right (by linarith) p.le
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  · exact mul_lt_mul_of_pos_right (by linarith) p

theorem node_inj {N j k : ℕ} (hj : j < N) (hk : k < N) (h : node N j = node N k) : j = k := by
  rcases lt_trichotomy j k with c | c | c
  · exact absurd h (node_strict c hk).ne'
  · exact c
  · exact absurd h (node_strict c hj).ne

theorem node_bound (N k : ℕ) : |node N k| ≤ 1 := Real.abs_cos_le_one _

/-- Three times as many nodes include the old ones. -/
theorem node_triple (N k : ℕ) (hN : 0 < N) : node (N*3) (3*k+1) = node N k := by
  have : (0:ℝ) < N := by exact_mod_cast hN
  rw [node, node]; congr 1
  unfold angle; push_cast; field_simp; ring

/-- The nodes of all rules with q·3^j nodes. -/
def nodes (q : ℕ) : Set ℝ := {c | ∃ j, ∃ k < q*3^j, c = node (q*3^j) k}

theorem raise {q j k : ℕ} (hq : 0 < q) (hk : k < q*3^j) (l : ℕ) :
    ∃ k' < q*3^(j+l), node (q*3^(j+l)) k' = node (q*3^j) k := by
  induction l with
  | zero => exact ⟨k, hk, rfl⟩
  | succ l ih =>
    obtain ⟨k', h, e⟩ := ih
    refine ⟨3*k'+1, ?_, ?_⟩
    · rw [← add_assoc, pow_succ, ← mul_assoc]; omega
    · rw [← add_assoc, pow_succ, ← mul_assoc, node_triple _ _ (by positivity), e]

theorem nodes_infinite {q : ℕ} (hq : 0 < q) : (nodes q).Infinite := by
  intro fin
  let n := fin.toFinset.card
  have : ((range (q*3^n)).image (node (q*3^n))).card ≤ fin.toFinset.card := by
    refine Finset.card_le_card fun c hc => ?_
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc
    exact fin.mem_toFinset.mpr ⟨n, k, Finset.mem_range.mp hk, rfl⟩
  rw [Finset.card_image_of_injOn fun j hj k hk h => node_inj (Finset.mem_range.mp hj)
    (Finset.mem_range.mp hk) h, Finset.card_range] at this
  have h1 : n < 3^n := Nat.lt_pow_self (by norm_num)
  have h2 : 3^n ≤ q*3^n := Nat.le_mul_of_pos_left _ hq
  omega

end FiniteMath.LostGauss
