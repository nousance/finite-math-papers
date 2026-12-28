module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Cosine sums under a shift by 2π/b

A combination of cos(kθ+φ) with k ≤ n, averaged over the shifts by multiples of 2π/b
and over θ ↦ −θ, is a polynomial of degree at most n/b in cos(bθ).
-/

noncomputable section
open Finset Polynomial
namespace LostLabels

def waves (n : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {f | ∃ k ≤ n, ∃ φ : ℝ, f = fun θ => Real.cos (k*θ+φ)}

theorem wave_mem {n k : ℕ} (hk : k ≤ n) (φ : ℝ) : (fun θ => Real.cos (k*θ+φ)) ∈ waves n :=
  Submodule.subset_span ⟨k, hk, φ, rfl⟩

theorem waves_mono {m n : ℕ} (h : m ≤ n) : waves m ≤ waves n :=
  Submodule.span_mono fun _ ⟨k, hk, φ, e⟩ => ⟨k, hk.trans h, φ, e⟩

theorem waves_one : (fun _ => 1 : ℝ → ℝ) ∈ waves 0 := by
  simpa using wave_mem (n := 0) (k := 0) le_rfl 0

theorem waves_mul {n : ℕ} {f : ℝ → ℝ} (hf : f ∈ waves n) (a r ψ : ℝ) :
    (fun θ => f θ * (a + r * Real.cos (θ+ψ))) ∈ waves (n+1) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, hk, φ, rfl⟩ := hf
    have h1 := wave_mem (n := n+1) (k := k+1) (by omega) (φ+ψ)
    have h2 : (fun θ => Real.cos (((k:ℝ)-1)*θ+(φ-ψ))) ∈ waves (n+1) := by
      rcases k with _ | k
      · convert wave_mem (n := n+1) (k := 1) (by omega) (ψ-φ) using 2 with θ
        rw [← Real.cos_neg]
        congr 1
        push_cast
        ring
      · convert wave_mem (n := n+1) (k := k) (by omega) (φ-ψ) using 3 with θ
        push_cast
        ring
    have h0 := wave_mem (n := n+1) (k := k) (by omega) φ
    convert (waves (n+1)).add_mem ((waves (n+1)).smul_mem a h0)
      ((waves (n+1)).smul_mem (r/2) ((waves (n+1)).add_mem h1 h2)) using 1
    funext θ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have e1 : ((k+1 : ℕ):ℝ)*θ+(φ+ψ) = (k*θ+φ)+(θ+ψ) := by push_cast; ring
    have e2 : ((k:ℝ)-1)*θ+(φ-ψ) = (k*θ+φ)-(θ+ψ) := by ring
    rw [e1, e2, Real.cos_add (k*θ+φ), Real.cos_sub (k*θ+φ)]
    ring
  | zero =>
    convert (waves (n+1)).zero_mem using 1
    funext θ
    simp
  | add f g _ _ hf hg =>
    convert (waves (n+1)).add_mem hf hg using 1
    funext θ
    simp only [Pi.add_apply]
    ring
  | smul t f _ hf =>
    convert (waves (n+1)).smul_mem t hf using 1
    funext θ
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- The cosine of a multiple is a polynomial in the cosine. -/
theorem cos_poly : ∀ j : ℕ, ∃ g : ℝ[X], g.natDegree ≤ j ∧ ∀ x : ℝ, Real.cos (j*x) = g.eval (Real.cos x)
  | 0 => ⟨1, by simp, by simp⟩
  | 1 => ⟨X, by simp, by simp⟩
  | j+2 => by
    obtain ⟨g, hg, eg⟩ := cos_poly j
    obtain ⟨k, hk, ek⟩ := cos_poly (j+1)
    refine ⟨C 2 * X * k - g, ?_, fun x => ?_⟩
    · refine (natDegree_sub_le _ _).trans (max_le ?_ (by omega))
      refine natDegree_mul_le.trans ?_
      have : (C (2:ℝ) * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
      omega
    · simp only [eval_sub, eval_mul, eval_C, eval_X, ← eg, ← ek]
      have e1 : ((j+2 : ℕ):ℝ)*x = ((j+1 : ℕ):ℝ)*x + x := by push_cast; ring
      have e2 : (j:ℝ)*x = ((j+1 : ℕ):ℝ)*x - x := by push_cast; ring
      rw [e1, e2, Real.cos_add, Real.cos_sub]
      ring

/-- Equally spaced cosines around the circle cancel. -/
theorem cos_sum_zero {b k : ℕ} (hb : 0 < b) (hk : ¬ b ∣ k) (α : ℝ) :
    ∑ s ∈ range b, Real.cos (α + s*(2*Real.pi*k/b)) = 0 := by
  set δ : ℝ := 2*Real.pi*k/b with hδ
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have shift (α : ℝ) : ∑ s ∈ range b, Real.cos (α + δ + s*δ) = ∑ s ∈ range b, Real.cos (α + s*δ) := by
    have h1 := Finset.sum_range_succ (fun s : ℕ => Real.cos (α + s*δ)) b
    have h2 := Finset.sum_range_succ' (fun s : ℕ => Real.cos (α + s*δ)) b
    have h3 : Real.cos (α + b*δ) = Real.cos (α + (0:ℕ)*δ) := by
      have : α + b*δ = α + k*(2*Real.pi) := by
        rw [hδ]
        field_simp
      rw [this, Real.cos_add_nat_mul_two_pi]
      simp
    have h4 : ∑ s ∈ range b, Real.cos (α + δ + s*δ) =
        ∑ s ∈ range b, Real.cos (α + ((s+1 : ℕ):ℝ)*δ) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      push_cast
      ring
    rw [h4]
    linarith
  have two : ∑ s ∈ range b, Real.cos (α + δ + s*δ) + ∑ s ∈ range b, Real.cos (α - δ + s*δ) =
      2*Real.cos δ * ∑ s ∈ range b, Real.cos (α + s*δ) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have e1 : α + δ + s*δ = (α+s*δ)+δ := by ring
    have e2 : α - δ + s*δ = (α+s*δ)-δ := by ring
    rw [e1, e2, Real.cos_add, Real.cos_sub]
    ring
  have back := shift (α - δ)
  rw [sub_add_cancel] at back
  rw [shift, ← back] at two
  have ne : Real.cos δ ≠ 1 := by
    intro h
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff δ).mp h
    apply hk
    have : (m:ℝ)*b = k := by
      have hpi := Real.pi_ne_zero
      rw [hδ] at hm
      field_simp at hm
      linarith
    have : m*(b:ℤ) = k := by exact_mod_cast this
    exact Int.natCast_dvd_natCast.mp ⟨m, by rw [← this, mul_comm]⟩
  have : (1 - Real.cos δ) * ∑ s ∈ range b, Real.cos (α + s*δ) = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ne.symm)

/-- The average over the 2b symmetries of a regular polygon. -/
def polygon (b : ℕ) (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∑ s ∈ range b, (f (θ + s*(2*Real.pi/b)) + f (-θ + s*(2*Real.pi/b)))

theorem polygon_poly {b n : ℕ} (hb : 0 < b) {f : ℝ → ℝ} (hf : f ∈ waves n) :
    ∃ g : ℝ[X], g.natDegree ≤ n/b ∧ ∀ θ, polygon b f θ = g.eval (Real.cos (b*θ)) := by
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, hk, φ, rfl⟩ := hf
    have e (θ : ℝ) : polygon b (fun θ => Real.cos (k*θ+φ)) θ =
        ∑ s ∈ range b, Real.cos (k*θ+φ + s*(2*Real.pi*k/b)) +
        ∑ s ∈ range b, Real.cos (-(k*θ)+φ + s*(2*Real.pi*k/b)) := by
      unfold polygon
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      have e1 : k*(θ + s*(2*Real.pi/b)) + φ = k*θ+φ + s*(2*Real.pi*k/b) := by ring
      have e2 : k*(-θ + s*(2*Real.pi/b)) + φ = -(k*θ)+φ + s*(2*Real.pi*k/b) := by ring
      dsimp only
      rw [e1, e2]
    by_cases h : b ∣ k
    · obtain ⟨j, rfl⟩ := h
      obtain ⟨g, hg, eg⟩ := cos_poly j
      refine ⟨C (2*b*Real.cos φ) * g, ?_, fun θ => ?_⟩
      · refine (natDegree_C_mul_le _ _).trans (hg.trans ?_)
        exact (Nat.le_div_iff_mul_le hb).mpr (by rw [mul_comm]; exact hk)
      · have t (α : ℝ) (s : ℕ) :
            Real.cos (α + s*(2*Real.pi*((b*j : ℕ):ℝ)/b)) = Real.cos α := by
          have : α + s*(2*Real.pi*((b*j : ℕ):ℝ)/b) = α + ((s*j : ℕ):ℝ)*(2*Real.pi) := by
            push_cast
            field_simp
          rw [this, Real.cos_add_nat_mul_two_pi]
        rw [e]
        simp only [t, Finset.sum_const, Finset.card_range, nsmul_eq_mul, eval_mul, eval_C]
        rw [← eg]
        have e1 : ((b*j : ℕ):ℝ)*θ = j*(b*θ) := by push_cast; ring
        rw [e1, Real.cos_add, Real.cos_add, Real.cos_neg, Real.sin_neg]
        ring
    · exact ⟨0, by simp, fun θ => by rw [e, cos_sum_zero hb h, cos_sum_zero hb h]; simp⟩
  | zero => exact ⟨0, by simp, fun θ => by simp [polygon]⟩
  | add f g _ _ hf hg =>
    obtain ⟨u, hu, eu⟩ := hf
    obtain ⟨v, hv, ev⟩ := hg
    refine ⟨u+v, (natDegree_add_le _ _).trans (max_le hu hv), fun θ => ?_⟩
    rw [eval_add, ← eu, ← ev]
    unfold polygon
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Pi.add_apply]
    ring
  | smul t f _ hf =>
    obtain ⟨u, hu, eu⟩ := hf
    refine ⟨C t * u, (natDegree_C_mul_le _ _).trans hu, fun θ => ?_⟩
    rw [eval_mul, eval_C, ← eu]
    unfold polygon
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- A combination of waves with the symmetries of a regular b-gon is a
polynomial of degree at most n/b in cos(bθ). -/
theorem symmetric_poly {b n : ℕ} (hb : 0 < b) {f : ℝ → ℝ} (hf : f ∈ waves n)
    (turn : ∀ θ, f (θ + 2*Real.pi/b) = f θ) (flip : ∀ θ, f (-θ) = f θ) :
    ∃ g : ℝ[X], g.natDegree ≤ n/b ∧ ∀ θ, f θ = g.eval (Real.cos (b*θ)) := by
  obtain ⟨g, hg, eg⟩ := polygon_poly hb hf
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have turns (s : ℕ) (θ : ℝ) : f (θ + s*(2*Real.pi/b)) = f θ := by
    induction s with
    | zero => simp
    | succ s ih =>
      have : θ + ((s+1 : ℕ):ℝ)*(2*Real.pi/b) = (θ + s*(2*Real.pi/b)) + 2*Real.pi/b := by
        push_cast
        ring
      rw [this, turn, ih]
  refine ⟨C (1/(2*(b:ℝ))) * g, (natDegree_C_mul_le _ _).trans hg, fun θ => ?_⟩
  rw [eval_mul, eval_C, ← eg]
  unfold polygon
  simp only [turns, flip, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  ring

/-- Weights with alternating signs that cancel every polynomial of degree below N−1. -/
theorem alternating {x : ℕ → ℝ} (hx : StrictAnti x) (N : ℕ) :
    ∃ m : ℕ → ℝ, (∀ i < N, 0 < m i) ∧ ∀ g : ℝ[X], g.natDegree < N-1 →
      ∑ i ∈ range N, (-1)^i * m i * g.eval (x i) = 0 := by
  refine ⟨fun i => (-1)^i / ∏ j ∈ (range N).erase i, (x i - x j), fun i hi => ?_, fun g hg => ?_⟩
  · have e : ((-1:ℝ))^i = ∏ j ∈ (range N).erase i, (if j < i then -1 else 1) := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      congr 1
      have : ((range N).erase i).filter (fun j => j < i) = range i := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
        omega
      rw [this, Finset.card_range]
    dsimp only
    rw [e, ← Finset.prod_div_distrib]
    refine Finset.prod_pos fun j hj => ?_
    have hne := (Finset.mem_erase.mp hj).1
    split_ifs with h
    · exact div_pos_of_neg_of_neg (by norm_num) (sub_neg.mpr (hx h))
    · exact div_pos one_pos (sub_pos.mpr (hx (by omega)))
  · have hN : g.degree < (range N).card := by
      rw [Finset.card_range]
      exact (degree_le_natDegree).trans_lt (by exact_mod_cast (by omega : g.natDegree < N))
    have h := Lagrange.coeff_eq_sum (s := range N) (v := x) hx.injective.injOn hN
    rw [Finset.card_range, coeff_eq_zero_of_natDegree_lt hg] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have s : ((-1:ℝ))^i * (-1)^i = 1 := by rw [← mul_pow]; norm_num
    rw [← mul_div_assoc, s]
    ring

end LostLabels
