module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! # Coupling a law on a cube to independent bits

One bit after the other: the expected number of mismatches is at most t D + N / t for every t > 0, with D the relative entropy. -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalGiven
open Finset
open scoped Classical

/-- The weight of one bit. -/
def bw (δ : ℝ) (b : Bool) : ℝ := if b then δ else 1 - δ

/-- The product weight. -/
def pw (δ : ℝ) {N : ℕ} (y : Fin N → Bool) : ℝ := ∏ i, bw δ (y i)

/-- The number of mismatches. -/
def ham {N : ℕ} (x y : Fin N → Bool) : ℝ := ∑ i, if x i = y i then 0 else 1

theorem bw_pos {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (b : Bool) : 0 < bw δ b := by
  cases b <;> simp [bw] <;> linarith

theorem pw_pos {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {N : ℕ} (y : Fin N → Bool) : 0 < pw δ y :=
  prod_pos fun i _ => bw_pos h0 h1 _

theorem sum_cube {N : ℕ} (f : (Fin (N + 1) → Bool) → ℝ) :
    ∑ x, f x = ∑ x, f (Fin.cons false x) + ∑ x, f (Fin.cons true x) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv, add_comm]

theorem pw_cons (δ : ℝ) {N : ℕ} (b : Bool) (y : Fin N → Bool) : pw δ (Fin.cons b y : Fin (N + 1) → Bool) = bw δ b * pw δ y := by
  simp [pw, Fin.prod_univ_succ]

theorem ham_cons {N : ℕ} (a b : Bool) (x y : Fin N → Bool) :
    ham (Fin.cons a x : Fin (N + 1) → Bool) (Fin.cons b y) = (if a = b then 0 else 1) + ham x y := by
  simp [ham, Fin.sum_univ_succ]

/-- u log(u/w) ≥ 2u - 2 √(uw). -/
theorem log_sqrt {u w : ℝ} (hu : 0 ≤ u) (hw : 0 < w) : 2 * u - 2 * (√u * √w) ≤ u * (Real.log u - Real.log w) := by
  rcases hu.eq_or_lt with h | h
  · rw [← h]; simp
  have su := Real.sqrt_pos.mpr h
  have sw := Real.sqrt_pos.mpr hw
  have k := Real.log_le_sub_one_of_pos (div_pos sw su)
  rw [Real.log_div sw.ne' su.ne', Real.log_sqrt hu, Real.log_sqrt hw.le] at k
  have e : u * (√w / √u) = √u * √w := by
    rw [mul_div_assoc', div_eq_iff su.ne']; nlinarith [Real.mul_self_sqrt hu]
  nlinarith [mul_le_mul_of_nonneg_left k hu]

/-- One bit. -/
theorem one_bit {δ t : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (ht : 0 < t) {P0 P1 : ℝ} (p0 : 0 ≤ P0) (p1 : 0 ≤ P1) (hP : 0 < P0 + P1) :
    |P1 - (P0 + P1) * δ| ≤ t * (P0 * (Real.log P0 - Real.log (1 - δ)) + P1 * (Real.log P1 - Real.log δ) - (P0 + P1) * Real.log (P0 + P1)) +
      (P0 + P1) / t := by
  set P := P0 + P1 with hPd
  have d1 : 0 < 1 - δ := by linarith
  have a0 := log_sqrt p0 (mul_pos hP d1)
  have a1 := log_sqrt p1 (mul_pos hP h0)
  rw [Real.log_mul hP.ne' d1.ne'] at a0
  rw [Real.log_mul hP.ne' h0.ne'] at a1
  set x := √P1
  set y := √(P * δ)
  set x0 := √P0
  set y0 := √(P * (1 - δ))
  have ex : x ^ 2 = P1 := Real.sq_sqrt p1
  have ey : y ^ 2 = P * δ := Real.sq_sqrt (by positivity)
  have ex0 : x0 ^ 2 = P0 := Real.sq_sqrt p0
  have ey0 : y0 ^ 2 = P * (1 - δ) := Real.sq_sqrt (by positivity)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  set K := P0 * (Real.log P0 - Real.log (1 - δ)) + P1 * (Real.log P1 - Real.log δ) - P * Real.log P with hK
  have k1 : (x - y) ^ 2 + (x0 - y0) ^ 2 ≤ K := by
    have : K = P0 * (Real.log P0 - (Real.log P + Real.log (1 - δ))) + P1 * (Real.log P1 - (Real.log P + Real.log δ)) := by
      rw [hK, hPd]; ring
    rw [this]; nlinarith
  have k2 : (x - y) ^ 2 ≤ K := by nlinarith [sq_nonneg (x0 - y0)]
  have sP : (x + y) ^ 2 ≤ 4 * P := by
    have : P * δ ≤ P := by nlinarith
    nlinarith [sq_nonneg (x - y)]
  have e : P1 - P * δ = (x - y) * (x + y) := by rw [← ex, ← ey]; ring
  rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ x + y)]
  have am : |x - y| * (x + y) ≤ t * (x - y) ^ 2 + (x + y) ^ 2 / (4 * t) := by
    have e1 : t * (x - y) ^ 2 + (x + y) ^ 2 / (4 * t) - |x - y| * (x + y) = (2 * t * |x - y| - (x + y)) ^ 2 / (4 * t) := by
      rw [← sq_abs (x - y)]; field_simp; ring
    have : 0 ≤ (2 * t * |x - y| - (x + y)) ^ 2 / (4 * t) := by positivity
    linarith
  refine am.trans (add_le_add (by gcongr) ?_)
  rw [div_le_div_iff₀ (by positivity) ht]
  nlinarith

/-- The relative entropy of a positive mass function against the product weight. -/
def ent (δ : ℝ) {N : ℕ} (p : (Fin N → Bool) → ℝ) : ℝ := ∑ x, p x * (Real.log (p x) - Real.log (pw δ x))

/-- The coupling, for a mass function of any total mass P. -/
theorem couple {δ t : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (ht : 0 < t) : ∀ (N : ℕ) (p : (Fin N → Bool) → ℝ), (∀ x, 0 ≤ p x) →
    ∃ w : (Fin N → Bool) → (Fin N → Bool) → ℝ, (∀ x y, 0 ≤ w x y) ∧ (∀ x, ∑ y, w x y = p x) ∧
      (∀ y, ∑ x, w x y = (∑ x, p x) * pw δ y) ∧
      ∑ x, ∑ y, w x y * ham x y ≤ t * (ent δ p - (∑ x, p x) * Real.log (∑ x, p x)) + (∑ x, p x) * N / t := by
  intro N
  induction N with
  | zero =>
    intro p hp
    refine ⟨fun x _ => p x, fun x _ => hp x, fun x => by simp, fun y => by simp [pw], ?_⟩
    simp [ham, ent, pw]
  | succ N ih =>
    intro p hp
    obtain ⟨w0, a0, b0, c0, d0⟩ := ih (fun x => p (Fin.cons false x)) fun x => hp _
    obtain ⟨w1, a1, b1, c1, d1⟩ := ih (fun x => p (Fin.cons true x)) fun x => hp _
    set P0 := ∑ x : Fin N → Bool, p (Fin.cons false x) with hP0
    set P1 := ∑ x : Fin N → Bool, p (Fin.cons true x) with hP1
    have p0 : 0 ≤ P0 := sum_nonneg fun x _ => hp _
    have p1 : 0 ≤ P1 := sum_nonneg fun x _ => hp _
    have hP : ∑ x, p x = P0 + P1 := sum_cube p
    rw [hP]
    rcases (add_nonneg p0 p1).eq_or_lt with hz | hpos
    · have z : ∀ x, p x = 0 := fun x => (sum_eq_zero_iff_of_nonneg fun x _ => hp x).1 (hP.trans hz.symm) x (mem_univ _)
      refine ⟨fun _ _ => 0, fun _ _ => le_rfl, fun x => by simp [z], fun y => by simp [← hz], ?_⟩
      simp [← hz, ent, z]
    set P := P0 + P1 with hPd
    -- the joint mass of the first bits
    set V := P * δ with hV
    have V0 : 0 ≤ V := by positivity
    have VP : V ≤ P := by rw [hV]; nlinarith
    set M := min P1 V with hM
    have M1 : M ≤ P1 := min_le_left _ _
    have M2 : M ≤ V := min_le_right _ _
    have M0 : 0 ≤ M := le_min p1 V0
    have M3 : V - M ≤ P0 := by
      rcases min_choice P1 V with h | h
      · rw [hM, h]; linarith
      · rw [hM, h]; linarith
    have off : (P1 - M) + (V - M) = |P1 - V| := by
      rcases le_total P1 V with h | h
      · rw [hM, min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [hM, min_eq_right h, abs_of_nonneg (by linarith)]; ring
    let q : Bool → Bool → ℝ := fun a b => if a then (if b then M else P1 - M) else (if b then V - M else P0 - (V - M))
    let PP : Bool → ℝ := fun a => if a then P1 else P0
    let W : Bool → (Fin N → Bool) → (Fin N → Bool) → ℝ := fun a => if a then w1 else w0
    have q0 : ∀ a b, 0 ≤ q a b := by intro a b; cases a <;> cases b <;> simp [q] <;> linarith
    have PP0 : ∀ a, 0 ≤ PP a := by intro a; cases a <;> simp [PP, p0, p1]
    have qr : ∀ a, q a false + q a true = PP a := by intro a; cases a <;> simp [q, PP]
    have qc : ∀ b, q false b + q true b = P * bw δ b := by
      intro b; cases b <;> simp [q, bw]
      · rw [hPd]; linarith [hV, hPd]
      · exact hV
    have qz : ∀ a b, PP a = 0 → q a b = 0 := by
      intro a b h; have := qr a; have h1 := q0 a false; have h2 := q0 a true
      cases b <;> linarith
    have W0 : ∀ a x y, 0 ≤ W a x y := by intro a x y; cases a <;> simp [W, a0, a1]
    have Wr : ∀ a x, ∑ y, W a x y = p (Fin.cons a x) := by intro a x; cases a <;> simp [W, b0, b1]
    have Wc : ∀ a y, ∑ x, W a x y = PP a * pw δ y := by intro a y; cases a <;> simp [W, PP, c0, c1]
    have Ws : ∀ a, ∑ x, ∑ y, W a x y = PP a := by
      intro a; simp only [Wr]; cases a <;> simp [PP, hP0, hP1]
    have Wz : ∀ a x y, PP a = 0 → W a x y = 0 := by
      intro a x y h
      have h2 := (sum_eq_zero_iff_of_nonneg fun x _ => sum_nonneg fun y _ => W0 a x y).1 ((Ws a).trans h) x (mem_univ _)
      exact (sum_eq_zero_iff_of_nonneg fun y _ => W0 a x y).1 h2 y (mem_univ _)
    let w : (Fin (N + 1) → Bool) → (Fin (N + 1) → Bool) → ℝ := fun x y => W (x 0) (Fin.tail x) (Fin.tail y) * (q (x 0) (y 0) / PP (x 0))
    have we : ∀ a b x y, w (Fin.cons a x) (Fin.cons b y) = W a x y * (q a b / PP a) := fun a b x y => by
      simp [w, Fin.tail_cons]
    have one : ∀ a x y, W a x y * (q a false / PP a) + W a x y * (q a true / PP a) = W a x y := by
      intro a x y
      by_cases h : PP a = 0
      · rw [Wz a x y h]; ring
      · rw [← mul_add, ← add_div, qr, div_self h, mul_one]
    refine ⟨w, fun x y => mul_nonneg (W0 _ _ _) (div_nonneg (q0 _ _) (PP0 _)), ?_, ?_, ?_⟩
    · intro x
      rw [← Fin.cons_self_tail x, sum_cube]
      simp only [we]
      rw [← sum_add_distrib]
      simp only [one, Wr]
    · intro y
      rw [← Fin.cons_self_tail y, sum_cube]
      simp only [we]
      rw [← sum_mul, ← sum_mul, Wc, Wc, pw_cons, ← mul_assoc, ← qc]
      have k : ∀ a b, PP a * pw δ (Fin.tail y) * (q a b / PP a) = q a b * pw δ (Fin.tail y) := by
        intro a b
        by_cases h : PP a = 0
        · rw [qz a b h, h]; ring
        · field_simp
      rw [k, k]; ring
    · have cost : ∑ x, ∑ y, w x y * ham x y = ∑ x, ∑ y, w0 x y * ham x y + ∑ x, ∑ y, w1 x y * ham x y + |P1 - V| := by
        have k : ∀ a, ∑ x : Fin N → Bool, ∑ y : Fin (N + 1) → Bool, w (Fin.cons a x) y * ham (Fin.cons a x : Fin (N + 1) → Bool) y =
            ∑ x, ∑ y, W a x y * ham x y + q a (!a) := by
          intro a
          have k1 : ∀ x : Fin N → Bool, ∑ y : Fin (N + 1) → Bool, w (Fin.cons a x) y * ham (Fin.cons a x : Fin (N + 1) → Bool) y =
              ∑ y, W a x y * ham x y + (∑ y, W a x y) * (q a (!a) / PP a) := by
            intro x
            rw [sum_cube]
            simp only [we, ham_cons]
            rw [← sum_add_distrib, sum_mul, ← sum_add_distrib]
            refine sum_congr rfl fun y _ => ?_
            have o := one a x y
            cases a <;> simp <;> linear_combination ham x y * o
          simp only [k1]
          rw [sum_add_distrib, ← sum_mul, Ws]
          congr 1
          by_cases h : PP a = 0
          · rw [h, qz a _ h]; ring
          · field_simp
        rw [sum_cube, k, k, ← off]
        simp [W, q]; ring
      have en : ent δ p = ent δ (fun x => p (Fin.cons false x)) + ent δ (fun x => p (Fin.cons true x)) - P0 * Real.log (1 - δ) - P1 * Real.log δ := by
        rw [ent, sum_cube, ent, ent, hP0, hP1, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun x _ => ?_
        have h := (pw_pos h0 h1 x).ne'
        rw [pw_cons, pw_cons, Real.log_mul (bw_pos h0 h1 _).ne' h, Real.log_mul (bw_pos h0 h1 _).ne' h]
        simp only [bw, if_true, Bool.false_eq_true, if_false]
        ring
      have o := one_bit h0 h1 ht p0 p1 hpos
      rw [← hPd, ← hV] at o
      rw [cost, en]
      have ee : P * ((N + 1 : ℕ) : ℝ) / t = P0 * N / t + P1 * N / t + P / t := by push_cast; rw [hPd]; ring
      rw [ee]
      linarith

end DiagonalGiven
