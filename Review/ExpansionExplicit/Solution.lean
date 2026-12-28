module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.ExpansionExplicitProof.Gap
public import Review.ExpansionExplicitProof.RationalRank
public import Review.ExpansionProof.Endpoint
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! # Explicit constants for the finite expansion

The rates below hold for all sufficiently large sizes. The size from which they hold is
not specified. Throughout z = 2^(-44). -/

noncomputable section
namespace FiniteMath.Verification.ExpansionExplicit

open Filter Finset Matrix Module
open scoped Classical

/-! ## Laws and matrices -/

/-- The letters 0, 1, 2 stand for the entries 0, +1, −1. -/
def value : Fin 3 → ℤ := ![0, 1, -1]

/-- Zero has probability ρ and the signs have conditional bias δ. -/
def law (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

variable {m l : ℕ}

/-- The matrix with m rows whose l columns are the words x j. -/
def entries (x : Fin l → Fin m → Fin 3) : Matrix (Fin m) (Fin l) ℤ :=
  Matrix.of fun i j => value (x j i)

/-- Probability of an event for independent entries with letter probabilities w. -/
def prob (w : Fin 3 → ℝ) (E : Matrix (Fin m) (Fin l) ℤ → Prop) : ℝ :=
  ∑ x : Fin l → Fin m → Fin 3, if E (entries x) then ∏ j, ∏ i, w (x j i) else 0

/-- The rank over the reals. -/
def rank {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℤ) : ℕ := (A.map (Int.castRingHom ℝ)).rank

/-- The entry bounds of Lemma 4. -/
def Moderate (r p b : ℝ) : Prop :=
  0 ≤ r ∧ 1/4 ≤ p ∧ 1/4 ≤ b ∧ r ≤ 3/5 ∧ p ≤ 3/5 ∧ b ≤ 3/5 ∧ r + p + b = 1

/-- The entries of v generate the integers modulo q. -/
def Primitive (q : ℕ) (v : Fin m → ℤ) : Prop := ∃ c : Fin m → ℤ, (q : ℤ) ∣ (∑ i, v i * c i) - 1

def Annihilates (q : ℕ) (v : Fin m → ℤ) (A : Matrix (Fin m) (Fin l) ℤ) : Prop :=
  ∀ j, (q : ℤ) ∣ ∑ i, v i * A i j

/-- Probability that a new column is annihilated by v modulo q. -/
def zeroMass (w : Fin 3 → ℝ) (q : ℕ) (v : Fin m → ℤ) : ℝ :=
  ∑ y : Fin m → Fin 3, if (q : ℤ) ∣ ∑ i, v i * value (y i) then ∏ i, w (y i) else 0

/-- Squared distance to the nearest integer, summed over the entries of v/q. -/
def separation (q : ℕ) (v : Fin m → ℤ) : ℝ :=
  ∑ i, |(v i : ℝ)/q - round ((v i : ℝ)/q)|^2

/-- The least positive integer clearing all coordinates in the column lattice is at
least x. On full row rank this integer is the exponent of the cokernel. -/
def ExponentAtLeast (x : ℝ) (A : Matrix (Fin m) (Fin l) ℤ) : Prop :=
  ∀ h : ℕ, 0 < h → (∀ i : Fin m, ∃ u : Fin l → ℤ, A *ᵥ u = Pi.single i (h : ℤ)) → x ≤ h

/-- No zero column and no two columns equal up to sign. -/
def ColumnFree (A : Matrix (Fin m) (Fin l) ℤ) : Prop :=
  (∀ j, A.col j ≠ 0) ∧ ∀ i j, i ≠ j → A.col i ≠ A.col j ∧ A.col i ≠ -A.col j

/-- Rank at most t, with no nonzero relation on at most s rows or at most s columns. -/
def Unbordered (t s : ℕ) (A : Matrix (Fin m) (Fin l) ℤ) : Prop :=
  rank A ≤ t ∧
    (∀ I : Finset (Fin m), I.card ≤ s → I.card ≤ rank (A.submatrix (fun i : ↥I => i.val) id)) ∧
    ∀ J : Finset (Fin l), J.card ≤ s → J.card ≤ rank (A.submatrix id (fun j : ↥J => j.val))

/-- Rank at most t, with every set of at most as rows of defect below a and every set of
at most bs columns of defect below b. -/
def Unlocalized (t a b s : ℕ) (A : Matrix (Fin m) (Fin l) ℤ) : Prop :=
  rank A ≤ t ∧
    (∀ I : Finset (Fin m), I.card ≤ a*s →
      I.card < rank (A.submatrix (fun i : ↥I => i.val) id) + a) ∧
    ∀ J : Finset (Fin l), J.card ≤ b*s →
      J.card < rank (A.submatrix id (fun j : ↥J => j.val)) + b

/-! ## The choices of parameters -/

/-- H(1/N) is at most (log N + 1)/N. -/
theorem entropy_le {N : ℝ} (hN : 1 < N) : Real.binEntropy (1/N) ≤ (Real.log N + 1)/N := by
  have h₀ : 0 < N := zero_lt_one.trans hN
  have h₁ : 0 < 1 - 1/N := sub_pos.mpr ((div_lt_one h₀).mpr hN)
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr h₁)) h₁.le
  rw [mul_sub, mul_inv_cancel₀ h₁.ne', mul_one, sub_sub_cancel, Real.log_inv] at h
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  have he : -(1/N) * Real.log (1/N) = Real.log N / N := by
    rw [one_div, Real.log_inv]
    ring
  rw [he, add_div]
  linarith only [h]

/-- The two restrictions on β = 2^(-24), the free proportion for c₀ = 2^(-36) and the
limiting exponent at the end of the proof of Lemma 4. -/
theorem modular_choices :
    2 * (1/2^24) * Real.pi^2 ≤ 1/4 ∧
    2 * (1/2^24) * Real.pi^2 * (96^2 * 16) ≤ Real.log 2 ∧
    (1/2^36) / (-Real.log (1 - (1/2^24)/4)) ≤ 1/1024 ∧
    ∀ x : ℝ, 0 ≤ x → x ≤ 1/1024 →
      1/2^36 + 2 * Real.binEntropy x + x * Real.log 16 + (1-x) * Real.log (3/4) < -1/8 := by
  have hπ := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
  have hlog := Real.log_two_gt_d9
  have hlog' := Real.log_two_lt_d9
  refine ⟨by linarith only [hπ], by linarith only [hπ, hlog], ?_, ?_⟩
  · have h : (1/2^24)/4 ≤ -Real.log (1 - (1/2^24)/4) := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1 - (1/2^24)/4)]
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) h)]
    linarith only [h]
  · intro x hx hx'
    have h₁ := Real.binEntropy_strictMonoOn.monotoneOn ⟨hx, by linarith⟩
      (⟨by norm_num, by norm_num⟩ : (1/1024 : ℝ) ∈ Set.Icc 0 2⁻¹) hx'
    have h₂ := entropy_le (by norm_num : (1:ℝ) < 1024)
    have h₃ : Real.log 1024 = 10 * Real.log 2 := by
      rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; norm_num
    have h₄ : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have h₅ : Real.log (3/4) ≤ -1/4 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/4)]
    rw [h₃] at h₂
    rw [h₄]
    have h₆ : x * (4 * Real.log 2) ≤ 1/1024 * (4 * 1) :=
      mul_le_mul hx' (by linarith) (by positivity) (by norm_num)
    have h₇ : (1-x) * Real.log (3/4) ≤ (1-x) * (-1/4) :=
      mul_le_mul_of_nonneg_left h₅ (by linarith)
    linarith only [h₁, h₂, h₆, h₇, hlog', hx']

#print axioms modular_choices

/-- The parameters Q₀ = 512, α = 1/512, c₃ = 2^(-30) and c₂ = 2^(-40). -/
theorem metric_choices :
    (1/2^30 : ℝ) ≤ (1/512) / 512^2 ∧
    Real.binEntropy (1/512) + 1/512 * Real.log 512 + Real.log (3/5) < -1/4 ∧
    16 * Real.exp 1 * (1/512 + 2 * √(1/2^30)) < 1/4 ∧
    (1/2^40 : ℝ) < (1/2^30) / 8 := by
  have hlog' := Real.log_two_lt_d9
  refine ⟨by norm_num, ?_, ?_, by norm_num⟩
  · have h₂ := entropy_le (by norm_num : (1:ℝ) < 512)
    have h₃ : Real.log 512 = 9 * Real.log 2 := by
      rw [show (512 : ℝ) = 2 ^ 9 by norm_num, Real.log_pow]; norm_num
    have h₅ : Real.log (3/5) ≤ -2/5 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/5)]
    rw [h₃] at h₂ ⊢
    linarith only [h₂, h₅, hlog']
  · rw [show (1/2^30 : ℝ) = (1/2^15)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith only [Real.exp_one_lt_d9]

#print axioms metric_choices

/-! ## The arithmetic estimates -/

namespace Bridge

open FiniteMath.Boundary (Sample mat pos realMat)

theorem prob_eq (r p b : ℝ) (E : Matrix (Fin m) (Fin l) ℤ → Prop) (F : Sample m l → Prop)
    (h : ∀ x, E (mat x) ↔ F x) : prob ![r,p,b] E = Boundary.prob r p b F := by
  refine sum_congr rfl fun x _ => ?_
  exact ite_congr (propext (h x)) (fun _ => rfl) (fun _ => rfl)

theorem prob_law (ρ δ : ℝ) (E : Matrix (Fin m) (Fin l) ℤ → Prop) (F : Sample m l → Prop)
    (h : ∀ x, E (mat x) ↔ F x) :
    prob (law ρ δ) E = Boundary.prob ρ (pos ρ δ) (Boundary.neg ρ δ) F := prob_eq _ _ _ E F h

theorem full_iff (x : Sample m l) : rank (mat x) = m ↔ Boundary.full (mat x) :=
  (Boundary.full_iff_real_rank_eq (mat x)).symm

theorem not_full_iff (x : Sample m l) : rank (mat x) < m ↔ ¬ Boundary.full (mat x) := by
  rw [← full_iff]
  exact lt_iff_le_and_ne.trans (and_iff_right (Matrix.rank_le_height _))

theorem separation_eq (q : ℕ) [NeZero q] (v : Fin m → ℤ) :
    separation q v = Boundary.energy q v := by
  refine sum_congr rfl fun i _ => ?_
  rw [ZMod.toAddCircle_intCast, UnitAddCircle.norm_eq]

theorem unlocalized_iff (t a b s : ℕ) (x : Sample m l) :
    Unlocalized t a b s (mat x) ↔ Boundary.unlocalized t a b s x := by
  simp only [Unlocalized, Boundary.unlocalized, Boundary.rowLocal, Boundary.realMat_transpose,
    ← Matrix.transpose_submatrix, Matrix.rank_transpose, not_exists, not_and, not_le]
  rfl

theorem unbordered_iff (t s : ℕ) (x : Sample m l) :
    Unbordered t s (mat x) ↔ Boundary.unbordered t s x := by
  simp only [Unbordered, Boundary.unbordered, Boundary.rowLocal, Boundary.realMat_transpose,
    ← Matrix.transpose_submatrix, Matrix.rank_transpose, not_exists, not_and, not_le,
    Nat.lt_succ_iff, one_mul]
  rfl

theorem two_z : -(1/2^43 : ℝ) = -(2 * Boundary.Explicit.z) := by
  unfold Boundary.Explicit.z
  norm_num

end Bridge

open Bridge
open FiniteMath.Boundary (Sample mat pos realMat)

/-- Lemma 4 with c₀ = 2^(-36). -/
theorem modular_exponent :
    ∀ᶠ m : ℕ in atTop, ∀ l : ℕ, m ≤ l → l ≤ m+1 → ∀ r p b : ℝ, Moderate r p b →
      prob (m := m) (l := l) ![r,p,b] (fun A => rank A = m ∧ ∃ q : ℕ, 2 ≤ q ∧ ∃ v : Fin m → ℤ,
        Primitive q v ∧ Annihilates q v A ∧
          max (16/(q:ℝ)) (Real.exp (-(1/2^36 * m))) < zeroMass ![r,p,b] q v) ≤
        Real.exp (-(1/16 * m)) := by
  filter_upwards [Boundary.Explicit.modular_bound] with m h l hml hlm r p b ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  refine le_of_eq_of_le (prob_eq r p b _ _ fun x => ?_) (h l hml hlm r p b h₁ h₂ h₃ h₄ h₅ h₆ h₇)
  exact and_congr_left' (full_iff x)

#print axioms modular_exponent

/-- Rational rank failure of a square under the same entry bounds, with exponent c₀/2. -/
theorem rational_rank :
    ∀ᶠ m : ℕ in atTop, ∀ r p b : ℝ, Moderate r p b →
      prob (m := m) (l := m) ![r,p,b] (fun A => rank A < m) ≤ Real.exp (-(1/2^37 * m)) := by
  filter_upwards [Boundary.Explicit.rational_rank] with m h r p b ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  refine (prob_eq r p b _ _ not_full_iff).trans_le ((h r p b h₁ h₂ h₃ h₄ h₅ h₆ h₇).trans_eq ?_)
  unfold Boundary.Explicit.c₀
  congr 1
  ring

#print axioms rational_rank

/-- The separation (5.1) with c₂ = 2^(-40) and c₃ = 2^(-30). -/
theorem separation_constants :
    ∀ᶠ m : ℕ in atTop, ∀ r p b : ℝ, Moderate r p b →
      prob (m := m) (l := m+1) ![r,p,b] (fun A => rank A = m ∧ ∃ q : ℕ, 3 ≤ q ∧
        (q : ℝ) ≤ Real.exp (1/2^40 * m) ∧ ∃ v : Fin m → ℤ,
          Primitive q v ∧ Annihilates q v A ∧ separation q v < 1/2^30 * m) ≤
        Real.exp (-(1/32 * m)) := by
  filter_upwards [Boundary.Explicit.metric_bound] with m h r p b ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  refine le_of_eq_of_le (prob_eq r p b _ _ fun x => ?_) (h r p b h₁ h₂ h₃ h₄ h₅ h₆ h₇)
  refine and_congr (full_iff x) ?_
  unfold Boundary.metricGood
  push Not
  constructor
  · rintro ⟨q, hq, hq', v, hv, hk, he⟩
    have : NeZero q := ⟨by omega⟩
    exact ⟨q, this, hq, hq', v, hv, hk, by rwa [← separation_eq]⟩
  · rintro ⟨q, hq₀, hq, hq', v, hv, hk, he⟩
    exact ⟨q, hq, hq', v, hv, hk, by rwa [separation_eq]⟩

#print axioms separation_constants

/-- Theorem 3 with exponent min(κ/4, 2^(-43)). -/
theorem exponent_tail : ∀ T κ : ℝ, 0 < κ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
    ∀ᶠ m : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → m*δ^2 ≤ T →
      prob (m := m) (l := m+1) (law ρ δ)
        (fun A => rank A = m ∧ ExponentAtLeast (Real.exp (κ*m)) A) ≤
        Real.exp (-(min (κ/4) (1/2^43) * m)) := by
  intro T κ hκ
  obtain ⟨w, hw, h⟩ := Boundary.Explicit.smith_tail T κ hκ
  refine ⟨w, hw, h.mono fun m hm ρ δ hρ hρ' hδ => ?_⟩
  refine le_of_eq_of_le (prob_law ρ δ _ _ fun x => ?_) (hm ρ δ hρ hρ' hδ)
  exact and_congr_left' (full_iff x)

#print axioms exponent_tail

/-! ## Squares and rectangles without small relations -/

/-- Lemma 7 at every base above exp(-2z)/2. -/
theorem pair_free : ∀ T C : ℝ, 1/2 * Real.exp (-(1/2^43)) < C → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → n*δ^2 ≤ T →
      prob (m := n) (l := n) (law ρ δ)
        (fun A => rank A < n ∧ ColumnFree A ∧ ColumnFree Aᵀ) ≤ C^n := by
  intro T C hC
  rw [two_z] at hC
  obtain ⟨w, hw, h⟩ := Boundary.Explicit.square_base (max T 0) (le_max_right _ _) C hC
  refine ⟨w, hw, h.mono fun n hn ρ δ hρ hρ' hδ => ?_⟩
  refine le_of_eq_of_le (prob_law ρ δ _ _ fun x => ?_)
    (hn ρ δ hρ hρ' (hδ.trans (le_max_left _ _)))
  exact and_congr (not_full_iff x) Iff.rfl

#print axioms pair_free

/-- The unbordered case of Lemma 8 at every base above 2^(1-a-b) exp(-2z). -/
theorem two_sides : ∀ a b : ℕ, 0 < a → 0 < b → ∀ T C : ℝ,
    (1/2)^(a+b-1) * Real.exp (-(1/2^43)) < C → ∃ s : ℕ, 2 ≤ s ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
    ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → t*δ^2 ≤ T →
      prob (m := t+a) (l := t+b) (law ρ δ) (Unbordered t s) ≤ C^t := by
  intro a b ha hb T C hC
  rw [two_z] at hC
  obtain ⟨s, c, w, hs, hc, hc', hw, h⟩ :=
    Boundary.Explicit.two_side a b ha hb (max T 0) (le_max_right _ _) C hC
  refine ⟨s, hs, w, hw, h.mono fun t ht ρ δ hρ hρ' hδ => ?_⟩
  refine le_of_eq_of_le (prob_law ρ δ _ _ (unbordered_iff t s)) ?_
  exact (ht ρ δ hρ hρ' (hδ.trans (le_max_left _ _))).trans (pow_le_pow_left₀ hc.le hc'.le _)

#print axioms two_sides

/-- Lemma 9 keeps the same relative saving. -/
theorem localization : ∀ a b : ℕ, 0 < a → 0 < b → ∀ T C : ℝ,
    (1/2)^(a+b-1) * Real.exp (-(1/2^43)) < C → ∃ s : ℕ, 2 ≤ s ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
    ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → t*δ^2 ≤ T →
      prob (m := t+a) (l := t+b) (law ρ δ) (Unlocalized t a b s) ≤ C^t := by
  intro a b ha hb T C hC
  rw [two_z] at hC
  obtain ⟨s, c, w, hs, hc, hc', hw, h⟩ := Boundary.Explicit.unlocalized_tail a b ha hb T C hC
  refine ⟨s, hs, w, hw, h.mono fun t ht ρ δ hρ hρ' hδ => ?_⟩
  refine le_of_eq_of_le (prob_law ρ δ _ _ (unlocalized_iff t a b s)) ?_
  exact (ht ρ δ hρ hρ' hδ).trans (pow_le_pow_left₀ hc.le hc'.le _)

#print axioms localization

/-! ## Theorem 1 -/

/-- The proportion of sign matrices of order n whose real rank satisfies P. -/
def signProbability (n : ℕ) (P : ℕ → Prop) : ℝ :=
  (((univ : Finset (Fin n → Fin n → Bool)).filter fun x =>
    P (Matrix.of fun i j => if x i j then (1 : ℝ) else -1).rank).card : ℝ) / 2^(n*n)

theorem Bridge.sign_eq (n : ℕ) (P : ℕ → Prop) :
    signProbability n P = Boundary.prob 0 (1/2) (1/2) (fun x : Sample n n => P (realMat x).rank) := by
  rw [Boundary.fair_rank_eq]
  rfl

/-- The first formula of Theorem 1 with γ = exp(-z)/2, for singularity and for corank one. -/
theorem singularity : ∀ᶠ n : ℕ in atTop,
    |signProbability n (fun r => r < n) - 4 * n.choose 2 * (1/2)^n| ≤
      (1/2 * Real.exp (-(1/2^44)))^n ∧
    |signProbability n (fun r => r = n-1) - 4 * n.choose 2 * (1/2)^n| ≤
      (1/2 * Real.exp (-(1/2^44)))^n := by
  obtain ⟨w, hw, h⟩ := Boundary.Explicit.uniform_square 0 le_rfl
  refine h.mono fun n hn => ?_
  obtain ⟨h₁, h₂, _⟩ := hn 0 0 le_rfl hw.le (by simp)
  have hm : 2 * Boundary.Pairs.main 0 0 n n = 4 * (n.choose 2 : ℝ) * (1/2)^n := by
    unfold Boundary.Pairs.main
    norm_num [Boundary.pairPlus_eq, Boundary.pairMinus_eq]
    ring
  have hp : pos 0 0 = 1/2 := by norm_num [pos]
  have hn' : Boundary.neg 0 0 = 1/2 := by norm_num [Boundary.neg]
  rw [hm, hp, hn'] at h₁ h₂
  rw [sign_eq, sign_eq]
  exact ⟨h₁, h₂⟩

#print axioms singularity

/-- The same remainder for the ternary laws, with the two signed-pair probabilities. -/
theorem law_singularity : ∀ T : ℝ, ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → n*δ^2 ≤ T →
      let p := ρ^2 + (1-ρ)^2 * (1/2 + 2*δ^2)
      let q := ρ^2 + (1-ρ)^2 * (1/2 - 2*δ^2)
      |prob (m := n) (l := n) (law ρ δ) (fun A => rank A < n) - 2 * n.choose 2 * (p^n + q^n)| ≤
        (1/2 * Real.exp (-(1/2^44)))^n ∧
      |prob (m := n) (l := n) (law ρ δ) (fun A => rank A = n-1) -
          2 * n.choose 2 * (p^n + q^n)| ≤ (1/2 * Real.exp (-(1/2^44)))^n := by
  intro T
  obtain ⟨w, hw, h⟩ := Boundary.Explicit.uniform_square (max T 0) (le_max_right _ _)
  refine ⟨w, hw, h.mono fun n hn ρ δ hρ hρ' hδ => ?_⟩
  obtain ⟨h₁, h₂, _⟩ := hn ρ δ hρ hρ' (hδ.trans (le_max_left _ _))
  have hm : 2 * Boundary.Pairs.main ρ δ n n = 2 * (n.choose 2 : ℝ) *
      ((ρ^2 + (1-ρ)^2 * (1/2 + 2*δ^2))^n + (ρ^2 + (1-ρ)^2 * (1/2 - 2*δ^2))^n) := by
    unfold Boundary.Pairs.main
    rw [Boundary.pairPlus_eq, Boundary.pairMinus_eq]
    ring
  rw [hm] at h₁ h₂
  dsimp only
  rw [prob_law ρ δ (fun A => rank A < n) _ fun x => Iff.rfl,
    prob_law ρ δ (fun A => rank A = n-1) _ fun x => Iff.rfl]
  exact ⟨h₁, h₂⟩

#print axioms law_singularity

def largerTerms (n : ℕ) : ℝ :=
  (24 * n.choose 4 + 8 * n.choose 3) * (1/4)^n +
  (480 * n.choose 6 + 320 * n.choose 5) * (3/16)^n +
  (3584 * n.choose 8 + 2688 * n.choose 7 + 960 * n.choose 6) * (5/32)^n +
  (4480 * n.choose 8 + 8960 * n.choose 7) * (9/64)^n +
  (23040 * n.choose 10 + 18432 * n.choose 9) * (35/256)^n

/-- The sixth polynomial for corank at least two. -/
def tailCoefficient (n : ℕ) : ℝ :=
  53760 * n.choose 8 + 6720 * n.choose 7 + 4800 * n.choose 6 - 1440 * n.choose 5 -
    96 * n.choose 4

/-- The sixth polynomial for exact corank two. -/
def pointCoefficient (n : ℕ) : ℝ :=
  53760 * n.choose 8 + 6720 * n.choose 7 + 4560 * n.choose 6 - 1600 * n.choose 5 -
    112 * n.choose 4

/-- The second formula of Theorem 1 with θ = exp(-z)/8. -/
theorem corank_two : ∀ᶠ n : ℕ in atTop,
    |signProbability n (fun r => r+2 ≤ n) - (largerTerms n + tailCoefficient n * (1/8)^n)| ≤
      (1/8 * Real.exp (-(1/2^44)))^n ∧
    |signProbability n (fun r => r+2 = n) - (largerTerms n + pointCoefficient n * (1/8)^n)| ≤
      (1/8 * Real.exp (-(1/2^44)))^n := by
  obtain ⟨w, hw, h⟩ := Boundary.Explicit.expansion_at Boundary.Explicit.two_gap (by norm_num)
    Boundary.Explicit.theta_bounds.2.2.1 (Boundary.Explicit.theta_bounds.2.1.le.trans (by norm_num))
    Boundary.Explicit.theta_bounds.2.2.2 (a := 2) (b := 2) (by norm_num) (by norm_num) le_rfl
    le_rfl (by norm_num) 0 false
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨N + 2, fun n hn => ?_⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t, N ≤ t ∧ n = t + 2 := ⟨n - 2, by omega, by omega⟩
  obtain ⟨h₁, h₂⟩ := Boundary.Expansion.Sixth.counts.bounds
    (hN t ht 0 0 le_rfl hw.le (by simp) (Or.inr rfl))
  rw [sign_eq, sign_eq]
  have e₁ : largerTerms (t+2) + tailCoefficient (t+2) * (1/8)^(t+2) =
      Boundary.Expansion.Sixth.sixTerms (t+2) 1 := by
    unfold largerTerms tailCoefficient Boundary.Expansion.Sixth.sixTerms
      Boundary.Expansion.Sixth.fiveTerms Boundary.Expansion.Sixth.sixthCoeff
    ring
  have e₀ : largerTerms (t+2) + pointCoefficient (t+2) * (1/8)^(t+2) =
      Boundary.Expansion.Sixth.sixTerms (t+2) 0 := by
    unfold largerTerms pointCoefficient Boundary.Expansion.Sixth.sixTerms
      Boundary.Expansion.Sixth.fiveTerms Boundary.Expansion.Sixth.sixthCoeff
    ring
  rw [e₁, e₀]
  exact ⟨h₁, h₂⟩

#print axioms corank_two

/-! ## Theorem 2 -/

/-- The allowed column space V is the orthogonal complement of the relation space, so the
relation dimension d is the codimension of V. -/
abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

/-- Mass of V under fair signs. -/
def fairMass (V : Space m) : ℝ :=
  (((univ : Finset (Fin m → Bool)).filter fun y =>
    (fun i => if y i then (1:ℝ) else -1) ∈ V).card : ℝ) / 2^m

/-- A coordinate is active if some relation involves it. -/
def activeLabels (V : Space m) : Finset (Fin m) := univ.filter fun i => Pi.single i (1:ℝ) ∉ V

/-- V is spanned by its grid points, has codimension at least k and fair mass at least B.
The grid is ternary for D true and consists of the sign vectors for D false. -/
def Admissible (D : Bool) (B : ℝ) (k : ℕ) (V : Space m) : Prop :=
  Submodule.span ℝ {x : Fin m → ℝ | x ∈ V ∧
    ∀ i, x i = 1 ∨ x i = -1 ∨ (D = true ∧ x i = 0)} = V ∧
  finrank ℝ V + k ≤ m ∧ B ≤ fairMass V

/-- Every admissible space once, with the weights of the inclusion recursion. -/
def WeightedList (D : Bool) (B : ℝ) (k : ℕ) (L : Finset (Space m)) (w : Space m → ℝ) : Prop :=
  (∀ V, V ∈ L ↔ Admissible D B k V) ∧ ∀ V ∈ L, (∑ U ∈ L with V ≤ U, w U) = 1

def mass (ρ δ : ℝ) (V : Space m) : ℝ :=
  ∑ y : Fin m → Fin 3, if (fun i => (value (y i) : ℝ)) ∈ V then ∏ i, law ρ δ (y i) else 0

/-- The finite sum for m labels, relation dimension at least k and l trials. -/
def Represents (D : Bool) (B : ℝ) (Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ m k : ℕ,
    (∃ (L : Finset (Space m)) (w : Space m → ℝ), WeightedList D B k L w) ∧
    ∀ (L : Finset (Space m)) (w : Space m → ℝ), WeightedList D B k L w →
      ∀ (l : ℕ) (ρ δ : ℝ), Z m k l ρ δ = ∑ V ∈ L, w V * mass ρ δ V ^ l

/-- The largest length whose central binomial fraction is at least 2^(-j). -/
def ell (j : ℕ) : ℕ := sSup {s : ℕ | 1 ≤ s ∧ (1/2:ℝ)^j ≤ (s.choose (s/2) : ℝ) / 2^s}

/-- D_* = max d ell_(n+1-d) over 1 ≤ d ≤ n, for n = a+b. -/
def supportBound (n : ℕ) : ℕ := (Icc 1 n).sup fun d => d * ell (n+1-d)

theorem Bridge.ell_eq {j : ℕ} (hj : 1 ≤ j) : ell j = Boundary.Expansion.ell j :=
  (Boundary.Expansion.ell_isGreatest hj).csSup_eq

theorem Bridge.reach_eq (n : ℕ) : supportBound n = Boundary.Explicit.reach n := by
  refine sup_congr rfl fun d hd => ?_
  rw [mem_Icc] at hd
  rw [ell_eq (by omega)]

/-- Fair masses in [B/2, B) use at most D_* active coordinates and are at most
B - 2^(-D_*). Here B = 2^(1-a-b). -/
theorem mass_gap : ∀ a b : ℕ, 0 < a → 0 < b → ∀ (m : ℕ) (V : Space m),
    a+b ≤ supportBound (a+b) ∧
    ((1/2)^(a+b) ≤ fairMass V → (activeLabels V).card ≤ supportBound (a+b)) ∧
    ((1/2)^(a+b) ≤ fairMass V → fairMass V < (1/2)^(a+b-1) →
      fairMass V ≤ (1/2)^(a+b-1) - (1/2)^supportBound (a+b)) := by
  intro a b ha hb m V
  rw [reach_eq]
  refine ⟨Boundary.Explicit.le_reach (by omega), Boundary.Explicit.active_le_reach, ?_⟩
  intro h h'
  exact Boundary.Explicit.fair_gap (Boundary.Explicit.active_le_reach h)
    ((Nat.sub_le _ _).trans (Boundary.Explicit.le_reach (by omega))) h'

#print axioms mass_gap

/-- The sharper count for a = b = 2 and at least two relations. -/
theorem sixteen_labels : ∀ (m : ℕ) (V : Space m), finrank ℝ V + 2 ≤ m →
    (127/1024 ≤ fairMass V → (activeLabels V).card ≤ 16) ∧
    (fairMass V < 1/8 → fairMass V ≤ 1/8 - 1/2^16) := by
  intro m V hV
  refine ⟨Boundary.Explicit.active_le_sixteen hV, fun h => ?_⟩
  exact Boundary.Explicit.two_gap m V hV (h.trans_eq (by norm_num))

#print axioms sixteen_labels

namespace Bridge

open FiniteMath.Boundary FiniteMath.Boundary.Expansion

variable {D : Bool} {B : ℝ} {m k : ℕ} {L : Finset (Space m)} {α : Space m → ℝ}

theorem admissible_iff (V : Space m) : Admissible D B k V ↔ listed D B k V := by
  have he : {x : Fin m → ℝ | x ∈ V ∧ ∀ i, x i = 1 ∨ x i = -1 ∨ (D = true ∧ x i = 0)} =
      wordVec '' {y : Word m | grid D y ∧ wordVec y ∈ V} := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      have hh (i : Fin m) : ∃ a : Fin 3, (D = true ∨ a ≠ 0) ∧ (letter a : ℝ) = x i := by
        rcases h i with hi | hi | ⟨hd, hi⟩
        · exact ⟨1, Or.inr (by decide), by norm_num [letter, hi]⟩
        · exact ⟨2, Or.inr (by decide), by norm_num [letter, hi]⟩
        · exact ⟨0, Or.inl hd, by norm_num [letter, hi]⟩
      choose y hy hy' using hh
      have he' : wordVec y = x := funext hy'
      refine ⟨y, ⟨?_, he'.symm ▸ hx⟩, he'⟩
      exact or_iff_not_imp_left.mpr fun hd i => (hy i).resolve_left hd
    · rintro ⟨y, ⟨hy, hx⟩, rfl⟩
      refine ⟨hx, fun i => ?_⟩
      have hi : D = true ∨ y i ≠ 0 := hy.imp_right fun h => h i
      unfold wordVec vector
      generalize y i = a at hi ⊢
      fin_cases a <;> norm_num [letter] at hi ⊢
      exact hi
  unfold Admissible
  rw [he]
  rfl

theorem mass_eq (ρ δ : ℝ) (V : Space m) :
    mass ρ δ V = actual ρ (pos ρ δ) (Boundary.neg ρ δ) V := rfl

theorem mem_image_space (V : Space m) :
    V ∈ (univ : Finset (Witness D B m k)).image space ↔ Admissible D B k V := by
  rw [admissible_iff, mem_image]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact space_listed i
  · exact fun h => ⟨OrderDual.toDual ⟨V, h⟩, mem_univ _, rfl⟩

theorem reindex (hL : ∀ V, V ∈ L ↔ Admissible D B k V) (f : Space m → ℝ) :
    (∑ V ∈ L, f V) = ∑ i : Witness D B m k, f (space i) := by
  have he : L = (univ : Finset (Witness D B m k)).image space :=
    Finset.ext fun V => (hL V).trans (mem_image_space V).symm
  rw [he, sum_image space_injective.injOn]

theorem superspaces (hL : ∀ V, V ∈ L ↔ Admissible D B k V)
    (α : Space m → ℝ) (j : Witness D B m k) :
    (∑ U ∈ L with space j ≤ U, α U) =
      ∑ i : Witness D B m k, if i ≤ j then α (space i) else 0 := by
  rw [sum_filter, reindex hL]
  refine sum_congr rfl fun i _ => ?_
  exact ite_congr (propext witness_le_iff.symm) (fun _ => rfl) (fun _ => rfl)

theorem weights_eq (h : WeightedList D B k L α) :
    (α ∘ space : Witness D B m k → ℝ) = w := by
  apply w_unique
  intro j
  have hj := h.2 (space j) ((h.1 _).mpr ((admissible_iff _).mpr (space_listed j)))
  rw [superspaces h.1 α j] at hj
  rw [eq_sub_iff_add_eq, ← hj, predecessors, sum_filter]
  rw [show (α ∘ space) j = ∑ i : Witness D B m k, if i = j then α (space i) else 0 by simp,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i = j
  · subst i
    simp
  · simp [h, lt_iff_le_and_ne]

theorem represents_Z (D : Bool) (B : ℝ) :
    Represents D B (fun m k l ρ δ => Z D B m k l ρ (pos ρ δ) (Boundary.neg ρ δ)) := by
  intro m k
  constructor
  · let L := (univ : Finset (Witness D B m k)).image space
    let α : Space m → ℝ := Function.extend (space (D := D) (B := B) (k := k)) w (fun _ => 0)
    have hα (i : Witness D B m k) : α (space i) = w i := space_injective.extend_apply _ _ _
    have hL : ∀ V, V ∈ L ↔ Admissible D B k V := fun V => mem_image_space V
    refine ⟨L, α, hL, ?_⟩
    intro V hV
    obtain ⟨j, _, rfl⟩ := mem_image.mp hV
    rw [superspaces hL α j]
    simp_rw [hα]
    exact w_spec j
  · intro L α h l ρ δ
    rw [reindex h.1]
    refine sum_congr rfl fun i _ => ?_
    have hα : α (space i) = w i := congrFun (weights_eq h) i
    rw [hα, mass_eq]

end Bridge

/-- Theorem 2 with θ = B exp(-min(z, 2^(-D_*))). -/
theorem expansion : ∀ a b : ℕ, 0 < a → 0 < b → ∀ D : Bool,
    let B := (1/2:ℝ)^(a+b-1)
    let θ := B * Real.exp (-min (1/2^44) ((1/2)^supportBound (a+b)))
    ∃ Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ, Represents D B Z ∧
      ∀ T : ℝ, ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ →
        ((t+b:ℕ):ℝ)*δ^2 ≤ T → (D = true ∨ ρ = 0) →
        let m := t+a
        let n := t+b
        let Z₀ := Z m a n ρ δ + Z n b m ρ δ
        let Z₁ := Z m (a+1) n ρ δ + Z n (b+1) m ρ δ
        |prob (m := m) (l := n) (law ρ δ) (fun A => rank A ≤ t) - Z₀| ≤ θ^n ∧
        |prob (m := m) (l := n) (law ρ δ) (fun A => rank A = t) - (Z₀ - Z₁)| ≤ θ^n := by
  intro a b ha hb D
  dsimp only
  refine ⟨_, Bridge.represents_Z D _, ?_⟩
  intro T
  obtain ⟨h₀, h₁, h₂, h₃⟩ := Boundary.Explicit.remainder_bounds a b ha hb
  have hgap := Boundary.Explicit.general_gap (a+b-1)
  rw [show a+b-1+1 = a+b by omega] at hgap
  have hle : Boundary.Explicit.remainder a b ≤ 1 :=
    h₁.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨w, hw, h⟩ := Boundary.Explicit.expansion_at hgap (le_max_of_le_left (by positivity))
    h₂ hle h₃ ha hb (Nat.zero_le _) (Nat.zero_le _) le_rfl T D
  refine ⟨w, hw, ?_⟩
  filter_upwards [h] with t ht ρ δ hρ hρ' hδ hD
  have hd : (t:ℝ)*δ^2 ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right t b)) (sq_nonneg δ)).trans hδ
  rw [reach_eq, prob_law ρ δ (fun A => rank A ≤ t) _ fun x => Iff.rfl,
    prob_law ρ δ (fun A => rank A = t) _ fun x => Iff.rfl]
  exact ht ρ δ hρ hρ' hd hD

#print axioms expansion

end FiniteMath.Verification.ExpansionExplicit
