module

public import Review.SymmLawsLossProof.Shape
public import Review.SymmLawsLossProof.Entropy
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! # From shapes to bits -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset
open scoped Classical

theorem lg_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : lg x ≤ lg y := Real.logb_le_logb_of_le one_lt_two hx h

theorem lg_small {n : ℕ} {w : ℝ} (w0 : 0 ≤ w) (hw : w ≤ (n:ℝ)^2) : lg (w+1) ≤ 2*n := by
  have h1 : ((n:ℝ)+1) ≤ 2^n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
  have h2 : w+1 ≤ (2:ℝ)^(2*n) := by
    calc w+1 ≤ ((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      _ ≤ (2^n)^2 := by gcongr
      _ = _ := by rw [← pow_mul, mul_comm]
  refine (lg_mono (by linarith) h2).trans (le_of_eq ?_)
  unfold lg
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; push_cast; ring

theorem gain_pos {y q : ℝ} (hy : 0 < y) (hq : 0 < q) : gain y q = y * lg ((y+q)/y) + q * lg ((y+q)/q) := by
  unfold gain lg
  rw [Real.logb_div (by linarith) hy.ne', Real.logb_div (by linarith) hq.ne']; ring

theorem free_le (n t : ℕ) : free n t ≤ ((n.choose 2 : ℕ):ℝ) := min_le_left _ _

set_option maxHeartbeats 2000000 in
theorem bound {n m t h : ℕ} (hh : 2 ≤ h) (ht : 2*h+8 ≤ t) (htn : t ≤ n) {x η Δ : ℝ} (η0 : 0 < η) (η1 : η < 1/2)
    (hxm : x ≤ m) (hx1 : η * free n t ≤ x) (hx2 : x ≤ (1-η) * free n t) (f0 : 0 < free n t) (Δ0 : 0 ≤ Δ)
    (hΔ : (m:ℝ) = x ∨ ((m:ℝ)-x) - (((n.choose 2 : ℕ):ℝ) - free n t) + 2*n + (25*((n:ℝ)-t)^2/h + h) ≤ Δ)
    (hs : 2*((h+5)*(n:ℝ)) + Δ ≤ η/4 * free n t) :
    0 < count n m t true ∧
    gain x (free n t - x) ≤ lg (count n m t true) + ((3*((h+5)*(n:ℝ)) + 2*Δ) * lg (2/η) + 2*n) ∧
    (x = free n t/2 → free n t ≤ lg (count n m t true) +
      ((h+5)*(n:ℝ) + 4*(3*((h+5)*(n:ℝ)) + 2*Δ)^2/free n t + 2*n)) := by
  obtain ⟨W, Y, δ, hW, δ0, hδ, hδ0, hY, hcount⟩ := shape hh ht htn hxm
  have fM := free_le n t
  set f := free n t with hf
  have δΔ : δ ≤ Δ := by
    rcases hΔ with h | h
    · rw [hδ0 h]; exact Δ0
    · exact hδ.trans (max_le Δ0 h)
  set e := ((h:ℝ)+5)*(n:ℝ) with he
  have e0 : 0 ≤ e := by positivity
  have ef : η * f < f/2 := by nlinarith
  have hW' := abs_le.1 hW
  have hY' := abs_le.1 hY
  have Yp : (0:ℝ) < Y := by nlinarith
  obtain ⟨y, hy⟩ : ∃ y : ℕ, (y:ℤ) = Y := ⟨Y.toNat, Int.toNat_of_nonneg (by exact_mod_cast Yp.le)⟩
  have hyr : (Y:ℝ) = y := by rw [← hy]; simp
  rw [hyr] at hY' Yp
  have yW : (y:ℝ) < W := by nlinarith
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_lt (by exact_mod_cast yW : y < W)
  set Q := q+1 with hQ
  have hWr : (W:ℝ) = y + Q := by rw [hq, hQ]; push_cast; ring
  have hWn : W = y + Q := by rw [hq, hQ]; ring
  have Q0 : (0:ℝ) < Q := by rw [hQ]; positivity
  have hyl : 3*η/4*f ≤ y := by nlinarith
  have hql : 3*η/4*f ≤ Q := by nlinarith
  have hWu : (W:ℝ) ≤ 9/8*f := by nlinarith
  have hWl : f/2 ≤ W := by nlinarith
  have hc := hcount y hy
  have c0 : 0 < W.choose y := Nat.choose_pos (by omega)
  have N0 : 0 < count n m t true := lt_of_lt_of_le c0 hc
  have L1 : gain y Q - 2*n ≤ lg (count n m t true) := by
    have h1 := binom_lower y Q
    rw [← hWn] at h1
    have h2 : lg ((W.choose y : ℕ):ℝ) ≤ lg (count n m t true) := lg_mono (by exact_mod_cast c0) (by exact_mod_cast hc)
    have h3 : lg ((y:ℝ)+Q+1) ≤ 2*n := by
      refine lg_small (by positivity) ?_
      rw [← hWr]
      rw [choose_real] at fM
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  refine ⟨N0, ?_, ?_⟩
  · have Λ : ∀ z : ℝ, 0 < z → z ≤ y + Q → 3*η/4*f ≤ z → 0 ≤ lg ((y+Q)/z) ∧ lg ((y+Q)/z) ≤ lg (2/η) := by
      intro z z0 zW hz
      refine ⟨Real.logb_nonneg one_lt_two ((one_le_div z0).2 zW), lg_mono (by positivity) ?_⟩
      rw [div_le_div_iff₀ z0 η0]
      rw [hWr] at hWu
      nlinarith
    obtain ⟨a1, a2⟩ := Λ y Yp (by linarith) hyl
    obtain ⟨b1, b2⟩ := Λ Q Q0 (by linarith) hql
    have g := gibbs (u := x) (v := f-x) (by nlinarith) (by nlinarith) Yp Q0
    rw [gain_pos Yp Q0] at L1
    have k1 : (x-y) * lg ((y+Q)/y) ≤ (e+Δ) * lg (2/η) := by
      calc (x-y) * lg ((y+Q)/y) ≤ (e+Δ) * lg ((y+Q)/y) := by gcongr; linarith
        _ ≤ _ := by gcongr
    have k2 : (f-x-Q) * lg ((y+Q)/Q) ≤ (2*e+Δ) * lg (2/η) := by
      rw [hWr] at hW'
      calc (f-x-Q) * lg ((y+Q)/Q) ≤ (2*e+Δ) * lg ((y+Q)/Q) := by gcongr; linarith
        _ ≤ _ := by gcongr
    linarith
  · intro hx
    have g := half Yp.le Q0.le (by linarith)
    have l2 : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have s1 : ((y:ℝ)-Q)^2 ≤ (3*e+2*Δ)^2 := by
      rw [hWr] at hW'
      refine sq_le_sq' ?_ ?_ <;> linarith
    have s2 : ((y:ℝ)-Q)^2/((y+Q)*Real.log 2) ≤ 4*(3*e+2*Δ)^2/f := by
      rw [← hWr]
      calc ((y:ℝ)-Q)^2/(W*Real.log 2) ≤ (3*e+2*Δ)^2/(f/2*(1/2)) := by gcongr
        _ = _ := by field_simp; ring
    rw [hWr] at hW'
    linarith

/-- The binary entropy term of the theorem. -/
def bits (n m t : ℕ) : ℝ :=
  free n t * H2 (min (1/2) (min (m / free n t) ((((n.choose 2 : ℕ):ℝ) - m) / free n t)))

theorem H2_symm (p : ℝ) : H2 (1-p) = H2 p := by unfold H2; rw [sub_sub_cancel]; ring

theorem gain_symm (u v : ℝ) : gain u v = gain v u := by unfold gain; rw [add_comm]; ring

theorem alloc {n m t : ℕ} {η : ℝ} (η0 : 0 < η) (η1 : η < 1/2) (f0 : 0 < free n t)
    (h1 : η * (n.choose 2 : ℕ) ≤ m) (h2 : (m:ℝ) ≤ (1-η) * (n.choose 2 : ℕ)) :
    ∃ x : ℝ, bits n m t = gain x (free n t - x) ∧ η * free n t ≤ x ∧ x ≤ (1-η) * free n t ∧ x ≤ m ∧
      (m:ℝ) - x ≤ (n.choose 2 : ℕ) - free n t ∧ ((m:ℝ) ≤ free n t/2 → x = m) ∧
      (free n t/2 ≤ m → (m:ℝ) ≤ (n.choose 2 : ℕ) - free n t/2 → x = free n t/2) ∧
      ((n.choose 2 : ℕ) - free n t/2 ≤ (m:ℝ) → free n t - x = (n.choose 2 : ℕ) - m) := by
  have fM := free_le n t
  unfold bits
  set f := free n t
  set M : ℝ := ((n.choose 2 : ℕ):ℝ)
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hη : η*f ≤ η*M := by gcongr
  rcases le_total (m:ℝ) (f/2) with c1 | c1
  · refine ⟨m, ?_, by linarith, by nlinarith, le_rfl, by linarith, fun _ => rfl, fun h _ => by linarith, fun h => by linarith⟩
    rw [min_eq_left (a := (m:ℝ)/f) (by gcongr; linarith), min_eq_right (by rw [div_le_iff₀ f0]; linarith),
      ← gain_eq m0 (by linarith) (by linarith)]
    rw [add_sub_cancel]
  rcases le_total (M - f/2) (m:ℝ) with c2 | c2
  · refine ⟨f - (M-m), ?_, by nlinarith, by linarith, by linarith, by linarith, fun h => by linarith, fun h _ => by linarith, fun h => by linarith⟩
    rw [min_eq_right (a := (m:ℝ)/f) (by gcongr; linarith), min_eq_right (by rw [div_le_iff₀ f0]; linarith),
      sub_sub_cancel, gain_symm, ← gain_eq (by nlinarith) (by linarith) (by linarith)]
    rw [add_sub_cancel]
  · refine ⟨f/2, ?_, by nlinarith, by nlinarith, c1, by linarith, fun h => by linarith, fun _ _ => rfl, fun h => by linarith⟩
    rw [min_eq_left (a := (1:ℝ)/2) (le_min (by rw [le_div_iff₀ f0]; linarith) (by rw [le_div_iff₀ f0]; linarith)),
      ← gain_eq (by linarith) (by linarith) (by linarith), add_sub_cancel]
    congr 2; field_simp

theorem gain_half {f : ℝ} (hf : 0 < f) : gain (f/2) (f - f/2) = f := by
  rw [show f - f/2 = f/2 by ring, gain_pos (by linarith) (by linarith)]
  have : (f/2+f/2)/(f/2) = 2 := by field_simp; ring
  rw [this]; unfold lg; rw [Real.logb_self_eq_one one_lt_two]; ring

theorem free_ge {n t : ℕ} (h4 : 4 ≤ n) (htn : t ≤ n) : 3/8*((n:ℝ)*t) ≤ free n t := by
  have h4r : (4:ℝ) ≤ n := by exact_mod_cast h4
  have hr : (t:ℝ) ≤ n := by exact_mod_cast htn
  have t0 : (0:ℝ) ≤ t := Nat.cast_nonneg _
  unfold free lead
  rw [choose_real]
  exact le_min (by nlinarith) (le_trans (by nlinarith) (le_max_right _ _))

theorem free_upper {n t : ℕ} (htn : t ≤ n) : free n t ≤ (n:ℝ)*t/2 := by
  have hr : (t:ℝ) ≤ n := by exact_mod_cast htn
  have t0 : (0:ℝ) ≤ t := Nat.cast_nonneg _
  exact (min_le_right _ _).trans (max_le (by nlinarith) (by nlinarith))

theorem choose_ge {n : ℕ} (h : 2 ≤ n) : (n:ℝ)^2/4 ≤ (n.choose 2 : ℕ) := by
  have hr : (2:ℝ) ≤ n := by exact_mod_cast h
  rw [choose_real]; nlinarith

end FiniteMath.SymmLaws
