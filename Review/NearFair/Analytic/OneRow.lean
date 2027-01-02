module

public import Review.NearFair.Analytic.TwoSpareDeterministic

@[expose] public section

/-!
# The incompressible part of the corank recurrence

Deleting a redundant row preserves the right kernel, hence preserves the
absence of proportional columns. The selected normal depends only on the
retained rows. The recurrence below concerns the actual rank and pairless
events under the Bernoulli matrix law.
-/

namespace FiniteMath.NearFair.Analytic

open Tikhomirov Matrix Finset
open _root_.NearFair

noncomputable section

def NoProportionalRows {ι κ : Type*} (A : Matrix ι κ ℝ) : Prop :=
  ∀ i j : ι, i ≠ j → ∀ c : ℝ, A i ≠ c • A j

def NoProportionalCols {ι κ : Type*} (A : Matrix ι κ ℝ) : Prop :=
  NoProportionalRows A.transpose

def PairlessRankDefect (d : ℕ) {m n : ℕ} (A : Fin m → Fin n → Bool) : Prop :=
  (signMatrixRect A).rank + d ≤ m ∧
    NoProportionalRows (signMatrixRect A) ∧ NoProportionalCols (signMatrixRect A)

theorem noProportionalRows_dropRow {m n : ℕ} {A : Fin (m + 1) → Fin n → Bool}
    (hA : NoProportionalRows (signMatrixRect A)) (k : Fin (m + 1)) :
    NoProportionalRows (signMatrixRect (dropRow k A)) := by
  intro i j hij c hcopy
  exact hA (k.succAbove i) (k.succAbove j) (Fin.succAbove_right_injective.ne hij) c hcopy

/-- Column proportionality is determined entirely by the right kernel. -/
theorem noProportionalCols_of_kernel_iff {m m' n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m') (Fin n) ℝ}
    (hA : NoProportionalCols A)
    (hker : ∀ x : Fin n → ℝ, B *ᵥ x = 0 ↔ A *ᵥ x = 0) :
    NoProportionalCols B := by
  intro i j hij c hcopy
  let x : Fin n → ℝ := Pi.single i 1 - c • Pi.single j 1
  have hBx : B *ᵥ x = 0 := by
    have h := UniformCorank.proportional_row_vecMul_eq_zero B.transpose
      (i := j) (i' := i) c hcopy
    simpa only [vecMul_transpose] using h
  have hAx := (hker x).mp hBx
  have hrel : x ᵥ* A.transpose = 0 := by
    rw [vecMul_transpose]
    exact hAx
  dsimp [x] at hrel
  rw [sub_vecMul, smul_vecMul, single_one_vecMul, single_one_vecMul] at hrel
  exact hA i j hij c (sub_eq_zero.mp hrel)

/-- A redundant-row choice retains both pairless conditions and decreases
the row-corank index by one. -/
theorem pairless_incomp_selected_row {δ ν : ℝ} {m n d : ℕ}
    (A : Fin (m + 1) → Fin n → Bool)
    (hA : PairlessRankDefect (d + 1) A) (hx : HasIncompressibleKernel δ ν A) :
    ∃ k : Fin (m + 1), PairlessRankDefect d (dropRow k A) ∧
      HasIncompressibleKernel δ ν (dropRow k A) ∧
        TailSmallBall.signSum (selectedIncomp δ ν (dropRow k A)) (A k) = 0 := by
  obtain ⟨hrank, hrows, hcols⟩ := hA
  obtain ⟨k, hrank', hker⟩ := exists_dropRow_same_kernel A (by omega)
  have hret : PairlessRankDefect d (dropRow k A) :=
    ⟨by omega, noProportionalRows_dropRow hrows k, noProportionalCols_of_kernel_iff hcols hker⟩
  obtain ⟨x, hxinc, hxker⟩ := hx
  have hinc : HasIncompressibleKernel δ ν (dropRow k A) := ⟨x, hxinc, (hker x).mpr hxker⟩
  have hsel := selectedIncomp_spec hinc
  have hfull := (hker (selectedIncomp δ ν (dropRow k A))).mp hsel.2
  exact ⟨k, hret, hinc, congrFun hfull k⟩

/-- The finite one-row recurrence. The rectangular remainder on the right
is the actual pairless rank-defect probability, not a numerical hypothesis. -/
theorem prob_pairless_incomp_le_one_row {p L δ ν b : ℝ} {m n d : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hL : 1 ≤ L) (hb : 0 ≤ b) :
    prob (bernMat p (Fin (m + 1)) (Fin n))
        (fun A => PairlessRankDefect (d + 1) A ∧ HasIncompressibleKernel δ ν A) ≤
      ((m : ℝ) + 1) *
        (prob (bernMat p (Fin m) (Fin n)) (Rectangular.BadThreshold p (-1 / 2) L δ ν b) +
          L * b ^ n * prob (bernMat p (Fin m) (Fin n)) (PairlessRankDefect d)) := by
  let Y : (Fin m → Fin n → Bool) → Fin n → ℝ := selectedIncomp δ ν
  let H : (Fin m → Fin n → Bool) → Prop := fun W =>
    PairlessRankDefect d W ∧ HasIncompressibleKernel δ ν W
  let B : (Fin m → Fin n → Bool) → Prop := Rectangular.BadThreshold p (-1 / 2) L δ ν b
  let E : Fin (m + 1) → (Fin (m + 1) → Fin n → Bool) → Prop :=
    fun k A => H (dropRow k A) ∧ TailSmallBall.signSum (Y (dropRow k A)) (A k) = 0
  have hgood : ∀ W, H W → ¬ B W → threshold p (Y W) L ≤ b ^ n := by
    intro W hW hB
    have hsel := selectedIncomp_spec hW.2
    by_contra ht
    exact hB ⟨Y W, hsel.1, (sign_kernel_iff_shift W _).mp hsel.2, lt_of_not_ge ht⟩
  have hpoint (k : Fin (m + 1)) :
      prob (bernMat p (Fin (m + 1)) (Fin n)) (E k) ≤
        prob (bernMat p (Fin m) (Fin n)) B +
          L * b ^ n * prob (bernMat p (Fin m) (Fin n)) (PairlessRankDefect d) := by
    have h := prob_selected_row_atom_le hp0 hp1 hL (pow_nonneg hb n) k Y H B hgood
    have hH := prob_mono (isLaw_bernMat hp0 hp1 (Fin m) (Fin n)).nonneg
      (fun W (h : H W) => h.1)
    exact h.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hH (mul_nonneg (by linarith only [hL]) (pow_nonneg hb n))))
  have hlaw := isLaw_bernMat hp0 hp1 (Fin (m + 1)) (Fin n)
  have hcover : ∀ A, (PairlessRankDefect (d + 1) A ∧ HasIncompressibleKernel δ ν A) →
      ∃ k ∈ (univ : Finset (Fin (m + 1))), E k A := by
    intro A hA
    obtain ⟨k, hret, hinc, hrow⟩ := pairless_incomp_selected_row A hA.1 hA.2
    exact ⟨k, mem_univ k, ⟨hret, hinc⟩, hrow⟩
  have hu := (prob_mono hlaw.nonneg hcover).trans (prob_exists_le hlaw.nonneg univ E)
  have hs := hu.trans (sum_le_sum fun k _ => hpoint k)
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, B] using hs

/-- A closed near-fair recurrence after inserting Proposition B″. The
window and atom constant precede the retained row deficit and error base. -/
theorem pairless_incomp_recurrence {δ ν η : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hν : 0 < ν) (hν1 : ν ≤ 1) (hη : 0 < η) :
    ∃ w L : ℝ, 0 < w ∧ w ≤ 1 / 4 ∧ 1 ≤ L ∧ ∀ j : ℕ, ∀ ξ : ℝ, 0 < ξ →
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n m d : ℕ, n₀ ≤ n → m ≤ n → n - m ≤ j →
        ∀ p : ℝ, |p - 1 / 2| ≤ w →
          prob (bernMat p (Fin (m + 1)) (Fin n))
              (fun A => PairlessRankDefect (d + 1) A ∧ HasIncompressibleKernel δ ν A) ≤
            ((m : ℝ) + 1) * (ξ ^ n + L * (1 / 2 + η) ^ n *
              prob (bernMat p (Fin m) (Fin n)) (PairlessRankDefect d)) := by
  obtain ⟨w, L, hw, hwcap, hL, hB⟩ := kernel_threshold_symmetric hδ hδ1 hν hν1 hη
  refine ⟨w, L, hw, hwcap, hL, ?_⟩
  intro j ξ hξ
  obtain ⟨n₀, hn₀, hB⟩ := hB j ξ hξ
  refine ⟨n₀, hn₀, ?_⟩
  intro n m d hn hmn hdef p hp
  obtain ⟨hplo, hphi⟩ := abs_le.mp hp
  have hp0 : 0 ≤ p := by linarith only [hplo, hwcap]
  have hp1 : p ≤ 1 := by linarith only [hphi, hwcap]
  have h := prob_pairless_incomp_le_one_row (m := m) (n := n) (d := d) (δ := δ) (ν := ν)
    hp0 hp1 hL (by linarith only [hη] : (0 : ℝ) ≤ 1 / 2 + η)
  have hb := hB n m hn hmn hdef p hp (-1 / 2) (by norm_num) (by norm_num)
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add hb le_rfl) (by positivity))

end

end FiniteMath.NearFair.Analytic
