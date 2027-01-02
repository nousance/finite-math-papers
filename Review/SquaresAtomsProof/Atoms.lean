module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

/-! # One bound for a new column -/

noncomputable section
namespace SquaresAt
open Finset
open scoped Classical

variable {n q : ℕ}

/-- The distance of x / q to the nearest integer. -/
def dist (x : ZMod q) : ℝ := |(x.valMinAbs : ℝ)| / q

/-- The energy of a frequency. -/
def energy (z : ZMod q) (v : Fin n → ZMod q) : ℝ := ∑ i, dist (z * v i) ^ 2

/-- One term of the maximum. -/
def term [NeZero q] (κ : ℝ) (v : Fin n → ZMod q) (b : Fin n) : ℝ :=
  1 / q * ∑ z : ZMod q, Real.exp (-κ * energy z fun i => v i - v b)

/-- The largest term. -/
def T [NeZero q] (κ : ℝ) (v : Fin n → ZMod q) : ℝ := ⨆ b, term κ v b

lemma dist_nonneg (x : ZMod q) : 0 ≤ dist x := by unfold dist; positivity

lemma dist_add [NeZero q] (x y : ZMod q) : dist (x + y) ≤ dist x + dist y := by
  unfold dist
  rw [← add_div]
  gcongr
  have h := (ZMod.natAbs_valMinAbs_add_le x y).trans (Int.natAbs_add_le _ _)
  have : (((x + y).valMinAbs.natAbs : ℕ) : ℝ) ≤ ((x.valMinAbs.natAbs + y.valMinAbs.natAbs : ℕ) : ℝ) := by exact_mod_cast h
  push_cast [Nat.cast_natAbs] at this
  exact this

lemma dist_neg (x : ZMod q) : dist (-x) = dist x := by
  unfold dist
  have h := ZMod.natAbs_valMinAbs_neg x
  have : (((-x).valMinAbs.natAbs : ℕ) : ℝ) = ((x.valMinAbs.natAbs : ℕ) : ℝ) := by rw [h]
  push_cast [Nat.cast_natAbs] at this
  rw [this]

lemma dist_half [NeZero q] (x : ZMod q) : dist x ≤ 1 / 2 := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  unfold dist
  rw [div_le_div_iff₀ q0 (by norm_num)]
  have h := ZMod.natAbs_valMinAbs_le x
  have : x.valMinAbs.natAbs * 2 ≤ q := by omega
  have : ((x.valMinAbs.natAbs * 2 : ℕ) : ℝ) ≤ q := by exact_mod_cast this
  push_cast [Nat.cast_natAbs] at this
  linarith

/-- Translating all entries changes nothing. -/
theorem term_translate [NeZero q] (κ : ℝ) (v : Fin n → ZMod q) (c : ZMod q) (b : Fin n) : term κ (fun i => v i + c) b = term κ v b := by
  unfold term; simp only [add_sub_add_right_eq_sub]

theorem T_translate [NeZero q] (κ : ℝ) (v : Fin n → ZMod q) (c : ZMod q) : T κ (fun i => v i + c) = T κ v := by
  unfold T; simp only [term_translate]

lemma term_le [NeZero q] (κ : ℝ) (v : Fin n → ZMod q) (b : Fin n) : term κ v b ≤ T κ v := le_ciSup (Set.finite_range _).bddAbove b

/-- One factor of the characteristic function. -/
lemma factor [NeZero q] {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (x : ZMod q) :
    ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * ZMod.stdAddChar x‖ ≤ Real.exp (-(8 * (p * (1 - p))) * dist x ^ 2) := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.pi * dist x := ⟨_, rfl⟩
  have cs : ∃ s : ℝ, s ^ 2 = Real.sin (2 * θ) ^ 2 ∧ (ZMod.stdAddChar x : ℂ) = Real.cos (2 * θ) + s * Complex.I := by
    have e : (ZMod.stdAddChar x : ℂ) = Complex.exp (((2 * Real.pi * (x.valMinAbs / q) : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [← ZMod.coe_valMinAbs x]
      rw [ZMod.stdAddChar_coe]; congr 1; push_cast; ring
    rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have a : 2 * θ = |2 * Real.pi * (x.valMinAbs / q)| := by
      rw [hθ]; unfold dist
      rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos q0]; ring
    refine ⟨Real.sin (2 * Real.pi * (x.valMinAbs / q)), ?_, ?_⟩
    · rw [a]
      rcases abs_choice (2 * Real.pi * ((x.valMinAbs : ℝ) / q)) with h | h <;> rw [h]
      rw [Real.sin_neg, neg_sq]
    · rw [a, Real.cos_abs]
  obtain ⟨s, hs, hχ⟩ := cs
  have sq : ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * ZMod.stdAddChar x‖ ^ 2 = 1 - 4 * (p * (1 - p)) * Real.sin θ ^ 2 := by
    rw [hχ, show ((1 - p : ℝ) : ℂ) + (p : ℂ) * ((Real.cos (2 * θ) : ℝ) + (s : ℂ) * Complex.I) = ((1 - p + p * Real.cos (2 * θ) : ℝ) : ℂ) + ((p * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, mul_pow, hs]
    have h1 := Real.sin_sq_add_cos_sq (2 * θ)
    have h2 := Real.cos_two_mul θ
    have h3 := Real.sin_sq_add_cos_sq θ
    have h4 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by linarith
    have h5 : Real.sin (2 * θ) ^ 2 = 1 - (1 - 2 * Real.sin θ ^ 2) ^ 2 := by rw [← h4]; linarith
    rw [h5, h4]; ring
  have low : 2 * dist x ≤ Real.sin θ := by
    have h := Real.mul_le_sin (x := θ) (by rw [hθ]; have := dist_nonneg x; positivity) (by rw [hθ]; have := dist_half x; nlinarith [Real.pi_pos])
    refine le_trans (le_of_eq ?_) h
    rw [hθ]; field_simp
  have d0 := dist_nonneg x
  have pq : 0 ≤ p * (1 - p) := mul_nonneg p0 (by linarith)
  have b : ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * ZMod.stdAddChar x‖ ^ 2 ≤ Real.exp (-(8 * (p * (1 - p))) * dist x ^ 2) ^ 2 := by
    rw [sq, ← Real.exp_nat_mul]
    have : (2 * dist x) ^ 2 ≤ Real.sin θ ^ 2 := by gcongr
    have h := Real.add_one_le_exp (((2 : ℕ) : ℝ) * (-(8 * (p * (1 - p))) * dist x ^ 2))
    refine le_trans ?_ h
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left this pq]
  exact le_of_sq_le_sq b (Real.exp_pos _).le

/-- The probability of a prescribed inner product. -/
def atom (p : ℝ) (v : Fin n → ZMod q) (t : ZMod q) : ℝ :=
  ∑ x : Fin n → Bool, if ∑ i, (if x i then v i else 0) = t then ∏ i, (if x i then p else 1 - p) else 0

lemma char_sum [NeZero q] {ι : Type} (χ : AddChar (ZMod q) ℂ) (s : Finset ι) (f : ι → ZMod q) : χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

lemma atom_fourier [NeZero q] {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (v : Fin n → ZMod q) (t : ZMod q) :
    atom p v t ≤ 1 / q * ∑ z : ZMod q, Real.exp (-(8 * (p * (1 - p))) * energy z v) := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  let χ : AddChar (ZMod q) ℂ := ZMod.stdAddChar
  have ind : ∀ y : ZMod q, (if y = t then (1 : ℂ) else 0) = 1 / q * ∑ z : ZMod q, χ (z * (y - t)) := by
    intro y
    have h := AddChar.sum_mulShift (y - t) (ZMod.isPrimitive_stdAddChar q)
    rw [show ∑ z : ZMod q, χ (z * (y - t)) = _ from h, ZMod.card]
    simp only [sub_eq_zero]
    split_ifs
    · have : (q : ℂ) ≠ 0 := by exact_mod_cast q0.ne'
      field_simp
    · simp
  have main : ((atom p v t : ℝ) : ℂ) = 1 / q * ∑ z : ZMod q, χ (-(z * t)) * ∏ i, (((1 - p : ℝ) : ℂ) + (p : ℂ) * χ (z * v i)) := by
    have pr : ∀ z : ZMod q, ∏ i, (((1 - p : ℝ) : ℂ) + (p : ℂ) * χ (z * v i)) = ∑ x : Fin n → Bool, χ (z * ∑ i, (if x i then v i else 0)) * ∏ i, (if x i then (p : ℂ) else ((1 - p : ℝ) : ℂ)) := by
      intro z
      have h := (Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset Bool)) (fun i b => (if b then (p : ℂ) * χ (z * v i) else ((1 - p : ℝ) : ℂ))))
      simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Fintype.piFinset_univ] at h
      calc _ = ∏ i, ((p : ℂ) * χ (z * v i) + ((1 - p : ℝ) : ℂ)) := prod_congr rfl fun i _ => add_comm _ _
        _ = _ := h
        _ = _ := by
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum, char_sum, ← prod_mul_distrib]
          refine prod_congr rfl fun i _ => ?_
          split_ifs
          · ring
          · simp
    simp only [pr]
    unfold atom
    push_cast
    have : ∀ x : Fin n → Bool, (((if ∑ i, (if x i then v i else 0) = t then ∏ i, (if x i then p else 1 - p) else 0 : ℝ)) : ℂ) =
        1 / q * ∑ z : ZMod q, χ (-(z * t)) * (χ (z * ∑ i, (if x i then v i else 0)) * ∏ i, (if x i then (p : ℂ) else ((1 - p : ℝ) : ℂ))) := by
      intro x
      have e : (((if ∑ i, (if x i then v i else 0) = t then ∏ i, (if x i then p else 1 - p) else 0 : ℝ)) : ℂ) =
          (if ∑ i, (if x i then v i else 0) = t then (1 : ℂ) else 0) * ∏ i, (if x i then (p : ℂ) else ((1 - p : ℝ) : ℂ)) := by
        split_ifs
        · rw [one_mul]; push_cast; exact prod_congr rfl fun i _ => by split_ifs <;> simp
        · simp
      rw [e, ind, mul_assoc, sum_mul]
      congr 1
      refine sum_congr rfl fun z _ => ?_
      rw [← mul_assoc, ← AddChar.map_add_eq_mul]; congr 2; ring
    simp only [← Complex.ofReal_sum] at *
    rw [Complex.ofReal_sum]
    simp only [this]
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    push_cast; rfl
  have a0 : 0 ≤ atom p v t := sum_nonneg fun x _ => by
    split_ifs
    · exact prod_nonneg fun i _ => by split_ifs <;> linarith
    · exact le_rfl
  calc atom p v t = ‖((atom p v t : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg a0]
    _ ≤ 1 / q * ∑ z : ZMod q, ‖χ (-(z * t)) * ∏ i, (((1 - p : ℝ) : ℂ) + (p : ℂ) * χ (z * v i))‖ := by
        rw [main, norm_mul]
        have : ‖(1 / q : ℂ)‖ = 1 / q := by simp
        rw [this]
        gcongr
        exact norm_sum_le _ _
    _ ≤ _ := by
        gcongr with z _
        rw [norm_mul]
        have u : ‖χ (-(z * t))‖ = 1 := by
          show ‖(ZMod.stdAddChar (-(z * t)) : ℂ)‖ = 1
          rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _
        rw [u, one_mul, norm_prod]
        unfold energy
        rw [mul_sum, Real.exp_sum]
        exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => factor p0 p1 _

/-- The mean over the anchors dominates. -/
lemma anchors [NeZero q] (n0 : 0 < n) {κ : ℝ} (hκ : 0 ≤ κ) (v : Fin n → ZMod q) :
    1 / q * ∑ z : ZMod q, Real.exp (-(4 * κ) * energy z v) ≤ T κ v := by
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have mean : ∀ z : ZMod q, Real.exp (-(4 * κ) * energy z v) ≤ ∑ b : Fin n, (1 / n : ℝ) * Real.exp (-κ * energy z fun i => v i - v b) := by
    intro z
    have jen := convexOn_exp.map_sum_le (t := (univ : Finset (Fin n))) (w := fun _ => (1 / n : ℝ)) (p := fun b => -κ * energy z fun i => v i - v b)
      (fun _ _ => by positivity) (by simp [nr.ne']) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at jen
    refine le_trans (Real.exp_le_exp.2 ?_) jen
    have tri : ∑ b : Fin n, energy z (fun i => v i - v b) ≤ 4 * (n * energy z v) := by
      calc _ ≤ ∑ b : Fin n, ∑ i, (2 * dist (z * v i) ^ 2 + 2 * dist (z * v b) ^ 2) := by
            refine sum_le_sum fun b _ => sum_le_sum fun i _ => ?_
            have h1 : dist (z * (v i - v b)) ≤ dist (z * v i) + dist (z * v b) := by
              have := dist_add (z * v i) (-(z * v b))
              rw [dist_neg] at this
              rwa [mul_sub, sub_eq_add_neg]
            have h0 := dist_nonneg (z * (v i - v b))
            nlinarith [sq_nonneg (dist (z * v i) - dist (z * v b))]
        _ = _ := by
            simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
            unfold energy; ring
    calc -(4 * κ) * energy z v = -κ * ((1 / n) * (4 * (n * energy z v))) := by field_simp
      _ ≤ -κ * ((1 / n) * ∑ b : Fin n, energy z (fun i => v i - v b)) := by
          have : (1 / n : ℝ) * ∑ b : Fin n, energy z (fun i => v i - v b) ≤ (1 / n) * (4 * (n * energy z v)) := by gcongr
          nlinarith
      _ = _ := by rw [mul_sum, mul_sum]; exact sum_congr rfl fun b _ => by ring
  calc _ ≤ 1 / q * ∑ z : ZMod q, ∑ b : Fin n, (1 / n : ℝ) * Real.exp (-κ * energy z fun i => v i - v b) := by
        gcongr with z _; exact mean z
    _ = ∑ b : Fin n, (1 / n : ℝ) * term κ v b := by
        rw [sum_comm, mul_sum]; refine sum_congr rfl fun b _ => ?_
        unfold term; rw [← mul_sum]; ring
    _ ≤ ∑ _b : Fin n, (1 / n : ℝ) * T κ v := sum_le_sum fun b _ => by gcongr; exact term_le κ v b
    _ = T κ v := by simp; field_simp

theorem atom_le [NeZero q] (n0 : 0 < n) {η p : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (p1 : η ≤ p) (p2 : p ≤ 1 - η) (v : Fin n → ZMod q) (t : ZMod q) :
    atom p v t ≤ T (η / 8) v := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  refine (atom_fourier (by linarith) (by linarith) v t).trans (le_trans ?_ (anchors n0 (by positivity) v))
  have : 4 * (η / 8) ≤ 8 * (p * (1 - p)) := by nlinarith
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => Real.exp_le_exp.2 ?_) (by positivity)
  have e0 : 0 ≤ energy z v := sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

end SquaresAt
