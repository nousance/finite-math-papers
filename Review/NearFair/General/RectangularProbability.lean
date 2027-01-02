module
public import Review.NearFair.General.RectangularDeterministic
public import Review.NearFair.Analytic.BlockIndependence
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
noncomputable section

/-- The actual pairless rectangular rank-defect probability. -/
def D (p : ℝ) (d m n : ℕ) : ℝ :=
  prob (bernMat p (Fin m) (Fin n)) (PairlessRankDefect d)

/-- The actual pairless square rank-defect probability. -/
def U (p : ℝ) (d m : ℕ) : ℝ := D p d m m

/-- The unrestricted square corank probability, with the additive rank predicate. -/
def R (p : ℝ) (d m : ℕ) : ℝ :=
  prob (bernMat p (Fin m) (Fin m)) (UnrestrictedRankDefect d)

theorem R_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d m : ℕ) : 0 ≤ R p d m :=
  (isLaw_bernMat hp0 hp1 (Fin m) (Fin m)).prob_nonneg _

theorem prob_squareRetainedDefect (p : ℝ) (d m : ℕ) :
    prob (bernMat p (Fin m) (Fin (m + 1))) (SquareRetainedDefect d m) = R p d m := by
  exact prob_bernMat_col_embedding p ⟨Fin.castSucc, Fin.castSucc_injective m⟩
    (UnrestrictedRankDefect d)

theorem rectangular_successor_to_square_le {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (d m n : ℕ) (hmn : m + 1 ≤ n) :
    D p d (m + 1) n ≤ U p d (m + 1) +
      2 * ((m : ℝ) + 1) * m * h ^ (m + 1) * R p d m := by
  let e : Fin (m + 1) ↪ Fin n := ⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩
  have hcover := prob_mono (isLaw_bernMat hp0 hp1 (Fin (m + 1)) (Fin n)).nonneg
    (fun W (hW : PairlessRankDefect d W) => rectangular_square_cover e W hW)
  have he := prob_bernMat_col_embedding p e
    (fun B => PairlessRankDefect d B ∨ PairReduction (SquareRetainedDefect d m) B)
  have hor := prob_or_le (isLaw_bernMat hp0 hp1 (Fin (m + 1)) (Fin (m + 1))).nonneg
    (PairlessRankDefect d) (PairReduction (SquareRetainedDefect d m))
  have hpair := prob_pairReduction_le (SquareRetainedDefect d m) hp0 hp1 hh hp hpc
  rw [prob_squareRetainedDefect] at hpair
  exact (hcover.trans_eq he).trans (hor.trans (add_le_add (le_refl _) hpair))

theorem rectangular_zero_le_square {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (d n : ℕ) : D p d 0 n ≤ U p d 0 := by
  let e : Fin 0 ↪ Fin n := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  have hc : ∀ W : Fin 0 → Fin n → Bool, PairlessRankDefect d W →
      PairlessRankDefect d (firstColumns e W) := by
    intro W hW
    refine ⟨?_, ?_, ?_⟩
    · have hr := rank_firstColumns_le e W
      have hh := hW.1
      omega
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  exact (prob_mono (isLaw_bernMat hp0 hp1 (Fin 0) (Fin n)).nonneg hc).trans_eq
    (prob_bernMat_col_embedding p e (PairlessRankDefect d))

/-- Direct square restriction gives a stronger finite comparison than
iterating one-column deletion: its polynomial factor is independent of the
number of additional columns. -/
theorem rectangular_to_square_le {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (d m n : ℕ) (hmn : m ≤ n) :
    D p d m n ≤ U p d m + 2 * (m : ℝ) ^ 2 * h ^ m * R p d (m - 1) := by
  cases m with
  | zero => simpa using rectangular_zero_le_square hp0 hp1 d n
  | succ m =>
      have ht := rectangular_successor_to_square_le hp0 hp1 hh hp hpc d m n hmn
      have hcoef : 2 * ((m : ℝ) + 1) * m ≤ 2 * ((m : ℝ) + 1) ^ 2 := by
        nlinarith only [Nat.cast_nonneg (α := ℝ) m]
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef (pow_nonneg hh (m + 1))) (R_nonneg hp0 hp1 d m)
      simpa only [Nat.cast_succ, Nat.add_sub_cancel] using ht.trans (add_le_add (le_refl _) hmul)

theorem rectangular_le_unrestricted_square {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d m n : ℕ) (hmn : m ≤ n) :
    D p d m n ≤ R p d m := by
  let e : Fin m ↪ Fin n := ⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩
  have hc : ∀ W : Fin m → Fin n → Bool, PairlessRankDefect d W →
      UnrestrictedRankDefect d (firstColumns e W) := by
    intro W hW
    have hr := rank_firstColumns_le e W
    have hh := hW.1
    change (signMatrixRect (firstColumns e W)).rank + d ≤ m
    omega
  exact (prob_mono (isLaw_bernMat hp0 hp1 (Fin m) (Fin n)).nonneg hc).trans_eq
    (prob_bernMat_col_embedding p e (UnrestrictedRankDefect d))

end
end NearFair.General
