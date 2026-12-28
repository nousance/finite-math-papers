module

public import Review.ExpansionProof.ConverseHSWDefs

@[expose] public section

/-! # A translated tube estimate from the HSW centers at one scale -/

noncomputable section
namespace FiniteMath.Boundary.Converse.HSW

open Finset Tikhomirov Tikhomirov.Compressible _root_.RareZero _root_.RareZero.Projection
open scoped Classical

variable {m n k : ℕ} {α ν L C M T K : ℝ}

/-- The point satisfying the all-center estimate is the original scaled
normal in the cell. No concentration assertion on its integer center enters. -/
theorem cover_level (hn : 1 ≤ n) (hK : 1 ≤ K) (hL : 1 ≤ L) (hbase : (1/2:ℝ)^n ≤ T)
    (V : Target m) (Y : Finset (Fin n → ℤ))
    (hY : ∀ x ∈ Incomp n α ν, T/2 < ternaryThreshold 0 x L → ternaryThreshold 0 x L ≤ T →
      ∃ y ∈ Y, ∀ i, |(y i : ℝ) - Real.sqrt n / ternaryThreshold 0 x L * x i| ≤ 1)
    (Z : Finset (EuclideanSpace ℝ (Fin m)))
    (hZ : ∀ z ∈ V, ‖z‖ ≤ 2 * K * n * 2 ^ n → ∃ z' ∈ Z, ‖z-z'‖ ≤ 4 * K * n)
    (A : Fin m → Fin n → Option Bool) (hA : Bounded K A) (h : level V α ν L T A) :
    ∃ y ∈ Y, ∃ z ∈ Z, Cell 0 (L*T/Real.sqrt n) K (fun i => (y i : ℝ)) z A := by
  obtain ⟨x, hx, hfit, hlo, hhi⟩ := h
  obtain ⟨y, hy, hclose⟩ := hY x hx hlo hhi
  let s := Real.sqrt n / ternaryThreshold 0 x L
  let u := s • x
  let z : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 ((ternaryRealMat A).mulVec u)
  have hzV : z ∈ V := by
    dsimp only [z, u]
    rw [Matrix.mulVec_smul]
    exact V.smul_mem s hfit
  have hzR : ‖z‖ ≤ 2 * K * n * 2^n := by
    dsimp only [z]
    rw [← l2norm_eq_norm]
    exact scaled_image (zero_le_one.trans hK) hbase hlo.le A hA x hx.1
  obtain ⟨z', hz', hd⟩ := hZ z hzV hzR
  refine ⟨y, hy, z', hz', hA, u,
    ⟨scaled_small x hn le_rfl zero_le_one hL hhi, ?_⟩, ?_⟩
  · unfold l2norm
    apply Real.sqrt_le_sqrt
    calc
      ∑ i, (u - fun i => (y i : ℝ)) i ^ 2 ≤ ∑ _i : Fin n, (1:ℝ) := by
        refine sum_le_sum fun i _ => (sq_le_one_iff_abs_le_one _).mpr ?_
        change |s * x i - (y i : ℝ)| ≤ 1
        rw [abs_sub_comm]
        exact hclose i
      _ = (n:ℝ) := by simp
  · rw [l2norm_eq_norm]
    exact hd

theorem level_bound (hn : 1 ≤ n) (hn4 : n ≤ 4*m) (hK : 1 ≤ K)
    (hL : 1 ≤ L) (hbase : (1/2:ℝ)^n ≤ T) (hcover : HSWCenters α ν L C M T n)
    (V : Target m) (hk : Module.finrank ℝ V ≤ k) :
    Tikhomirov.prob (ternaryMat 0 m n) (level V α ν L T) ≤
      (9:ℝ)^n * 9^m * Real.exp (-(K^2 * n / 16)) +
      (Real.exp (-(M * n)) * (C * 4^k * ((⌊ν/T⌋₊ - 1 : ℕ):ℝ))^n) *
        (tensorBase K * L * T)^m := by
  obtain ⟨Y, hY, hnet⟩ := hcover
  obtain ⟨Z, hZ, htarget⟩ := target_net hn hK V hk
  let E (y : Fin n → ℤ) (z : EuclideanSpace ℝ (Fin m)) :=
    Cell 0 (L*T/Real.sqrt n) K (fun i => (y i : ℝ)) z
  have hsplit (A : Fin m → Fin n → Option Bool) (hA : level V α ν L T A) :
      ¬ Bounded K A ∨ ∃ y ∈ Y, ∃ z ∈ Z, E y z A :=
    or_iff_not_imp_left.mpr fun hb => cover_level hn hK hL hbase V Y hnet Z htarget A
      (not_not.mp hb) hA
  have hlaw := isLaw_ternaryMat (ρ := 0) le_rfl zero_le_one m n
  have hT : 0 < T := (by positivity : (0:ℝ) < (1/2)^n).trans_le hbase
  have hspec := ternary_spectral_bad_le (ρ := 0) le_rfl zero_le_one (zero_le_one.trans hK) m n
  refine (Tikhomirov.prob_mono hlaw.nonneg hsplit).trans
    ((Tikhomirov.prob_or_le hlaw.nonneg _ _).trans (add_le_add hspec ?_))
  have hcount : (Y.card:ℝ) * Z.card ≤
      Real.exp (-(M * n)) * (C * 4^k * ((⌊ν/T⌋₊ - 1 : ℕ):ℝ))^n := by
    refine (mul_le_mul hY hZ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hY)).trans_eq ?_
    rw [mul_assoc, ← mul_pow]
    ring
  calc
    _ ≤ ∑ _y ∈ Y, ∑ _z ∈ Z, (tensorBase K * L * T)^m := by
      refine (Tikhomirov.prob_exists_le hlaw.nonneg Y
        (fun y A => ∃ z ∈ Z, E y z A)).trans ?_
      refine sum_le_sum fun y _ => (Tikhomirov.prob_exists_le hlaw.nonneg Z (E y)).trans ?_
      exact sum_le_sum fun z _ => prob_cell_le le_rfl zero_le_one hn hn4 hK hL hT _ z
    _ = ((Y.card:ℝ) * Z.card) * (tensorBase K * L * T)^m := by
      rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_assoc (Y.card:ℝ) (Z.card:ℝ)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount
      (pow_nonneg (mul_nonneg (mul_nonneg (tensorBase_pos (zero_lt_one.trans_le hK)).le
        (zero_le_one.trans hL)) hT.le) _)

end FiniteMath.Boundary.Converse.HSW
end
