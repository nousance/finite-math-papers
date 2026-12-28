module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.LiminfLimsup
public import Review.ExpansionConverse.Solution
public import Review.ExpansionKnown.Solution
public import Review.ExpansionFinite.Solution
public import Review.ExpansionEndpoint.Solution

@[expose] public section

/-!
# The last part of Theorem 11 of Paper 4

Which of the two cited statements are needed. All probabilities, ranks and coefficients
are defined below. The definitions agree with those of `ExpansionConverse`.
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionTransferKnown

open Filter Module Finset Asymptotics Topology
open scoped Classical

/-- An allowed column space V is the orthogonal complement of the
relation space H. Thus the defect is the codimension of V. -/
abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m : ℕ}

/-- Set D to true for the ternary grid and false for the sign grid.
Closure requires the accepted grid points to span V. The mass cutoff
uses fair signs, including when D is true. -/
def Admissible (D : Bool) (B : ℝ) (k : ℕ) (V : Space m) : Prop :=
  Submodule.span ℝ {x : Fin m → ℝ | x ∈ V ∧
    ∀ i, x i = 1 ∨ x i = -1 ∨ (D = true ∧ x i = 0)} = V ∧
  finrank ℝ V + k ≤ m ∧
  B ≤ (((univ : Finset (Fin m → Bool)).filter fun y =>
    (fun i => if y i then (1:ℝ) else -1) ∈ V).card : ℝ) / 2^m

/-- Every admissible space occurs once. Summing the weights over all
superspaces, including V itself, is the recursion for its coefficient. -/
def WeightedList (D : Bool) (B : ℝ) (k : ℕ) (L : Finset (Space m)) (w : Space m → ℝ) : Prop :=
  (∀ V, V ∈ L ↔ Admissible D B k V) ∧
  ∀ V ∈ L, (∑ U ∈ L with V ≤ U, w U) = 1

/-- Index the three letters by 0, 1 and 2 in the order 0, +1 and −1. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

def mass (ρ δ : ℝ) (V : Space m) : ℝ :=
  ∑ y : Fin m → Fin 3,
    if (fun i => ![(0:ℝ),1,-1] (y i)) ∈ V then ∏ i, entry ρ δ (y i) else 0

/-- Z takes the ambient size, defect, number of trials and entry law.
The enumerations exist independently of the law and every valid choice
gives the same finite sum. -/
def Represents (D : Bool) (B : ℝ) (Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ m k : ℕ,
    (∃ (L : Finset (Space m)) (w : Space m → ℝ), WeightedList D B k L w) ∧
    ∀ (L : Finset (Space m)) (w : Space m → ℝ), WeightedList D B k L w →
      ∀ (l : ℕ) (ρ δ : ℝ), Z m k l ρ δ = ∑ V ∈ L, w V * mass ρ δ V ^ l

def rankProbability (m n : ℕ) (ρ δ : ℝ) (P : ℕ → Prop) : ℝ :=
  ∑ x : Fin n → Fin m → Fin 3,
    let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => ![(0:ℝ),1,-1] (x j i)
    if P A.rank then ∏ j, ∏ i, entry ρ δ (x j i) else 0

/-- Every Boolean array is one equally likely sign matrix. All ranks are real. -/
def signProbability (n : ℕ) (P : ℕ → Prop) : ℝ :=
  (((univ : Finset (Fin n → Fin n → Bool)).filter fun x =>
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if x i j then 1 else -1
    P A.rank).card : ℝ) / 2^(n*n)

def largerTerms (n : ℕ) : ℝ :=
  (24 * (n.choose 4 : ℝ) + 8 * n.choose 3) * (1/4)^n +
  (480 * (n.choose 6 : ℝ) + 320 * n.choose 5) * (3/16)^n +
  (3584 * (n.choose 8 : ℝ) + 2688 * n.choose 7 + 960 * n.choose 6) * (5/32)^n +
  (4480 * (n.choose 8 : ℝ) + 8960 * n.choose 7) * (9/64)^n +
  (23040 * (n.choose 10 : ℝ) + 18432 * n.choose 9) * (35/256)^n

def tailCoefficient (n : ℕ) : ℝ :=
  53760 * (n.choose 8 : ℝ) + 6720 * n.choose 7 + 4800 * n.choose 6 -
    1440 * n.choose 5 - 96 * n.choose 4

def pointCoefficient (n : ℕ) : ℝ :=
  53760 * (n.choose 8 : ℝ) + 6720 * n.choose 7 + 4560 * n.choose 6 -
    1600 * n.choose 5 - 112 * n.choose 4

def tailRemainder (n : ℕ) : ℝ :=
  signProbability n (fun r => r+2 ≤ n) - (largerTerms n + tailCoefficient n * (1/8)^n)

def pointRemainder (n : ℕ) : ℝ :=
  signProbability n (fun r => r+2 = n) - (largerTerms n + pointCoefficient n * (1/8)^n)

/-! ## The two cited statements -/

def incompressible {n : ℕ} (α ν : ℝ) (x : Fin n → ℝ) : Prop :=
  (∑ i, x i ^ 2) = 1 ∧ ∀ y : Fin n → ℝ,
    ((univ.filter (fun i => y i ≠ 0)).card : ℝ) ≤ α * n →
      ν < Real.sqrt (∑ i, (x i - y i)^2)

/-- Maximum interval probability under n independent fair signs. -/
def concentration {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ⨆ z : ℝ, (((univ : Finset (Fin n → Bool)).filter fun b =>
    |(∑ i, (if b i then (1:ℝ) else -1) * x i) - z| ≤ t).card : ℝ) / 2^n

def threshold {n : ℕ} (x : Fin n → ℝ) (L : ℝ) : ℝ :=
  sSup {t : ℝ | 0 < t ∧ t ≤ 1 ∧ L * t < concentration x t}

/-- External input from Hu, Song and Wu, Lemma 5.3, specialized to
degree two. Only the threshold cap, center count and coordinate
approximation are used. L and C must be fixed before the saving M. -/
def HSWCover : Prop :=
  ∀ α ν : ℝ, 0 < α → α ≤ 1/4 → 0 < ν → ν ≤ 1/2 →
  ∃ L C : ℝ, 1 ≤ L ∧ 1 ≤ C ∧ ∀ M : ℝ, 1 ≤ M →
    ∀ᶠ n : ℕ in atTop,
      (∀ x : Fin n → ℝ, incompressible α ν x → threshold x L ≤ ν / Real.sqrt n) ∧
      ∀ T : ℝ, 0 < T → T ≤ ν/4 →
        ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ) ≤ 2^n / ((n:ℝ)+1)^2 →
        ∃ Y : Finset (Fin n → ℤ),
          (Y.card : ℝ) ≤ Real.exp (-(M * n)) * (C * ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ)) ^ n ∧
          ∀ x : Fin n → ℝ, incompressible α ν x →
            T/2 < threshold x L → threshold x L ≤ T →
            ∃ y ∈ Y, ∀ i, |(y i : ℝ) - Real.sqrt n / threshold x L * x i| ≤ 1

/-- External input from Xie, Theorem 3 and Remark 4. For n−1 independent
uniform sign rows, the probability of any additional sign vector in the
real row span is bounded at every prescribed inverse-power order. -/
def XieSpan : Prop :=
  ∀ H : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    (n:ℝ)^H *
      ((((univ : Finset (Fin (n-1) → Fin n → Bool)).filter fun x =>
        let A : Matrix (Fin (n-1)) (Fin n) ℝ := Matrix.of fun i j => if x i j then 1 else -1
        ∃ v : Fin n → ℝ, (∀ j, v j = 1 ∨ v j = -1) ∧
          v ∈ Submodule.span ℝ (Set.range A.row) ∧
          ∀ i, v ≠ A.row i ∧ v ≠ -A.row i).card : ℝ) / 2^((n-1)*n)) ≤ C

/-- The two finite sums of the expansion and their errors at fixed positive deficits, for
fair signs, with every inverse power below the rate B^n. -/
def PolynomialErrors : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → ∀ D : Bool,
    let B := (1/2:ℝ)^(a+b-1)
    ∃ Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ, Represents D B Z ∧ ∀ A : ℝ, 0 < A →
      let P := fun n => rankProbability (n-b+a) n 0 0
      let Z₀ := fun n => Z (n-b+a) a n 0 0 + Z n b (n-b+a) 0 0
      let Z₁ := fun n => Z (n-b+a) (a+1) n 0 0 + Z n (b+1) (n-b+a) 0 0
      let rate := fun n : ℕ => (n:ℝ)^(-A) * B^n
      ((fun n => P n (fun r => r ≤ n-b) - Z₀ n) =O[atTop] rate) ∧
      ((fun n => P n (fun r => r = n-b) - (Z₀ n - Z₁ n)) =O[atTop] rate)

/-- The errors of the six numerical terms at corank two. -/
def PolynomialSix : Prop :=
  ∀ A : ℝ, 0 < A →
    let rate := fun n : ℕ => (n:ℝ)^(-A) * (1/8)^n
    (tailRemainder =O[atTop] rate) ∧ (pointRemainder =O[atTop] rate)

/-! ## Proofs -/

section Bridge

open FiniteMath.Boundary.Verification in
theorem hsw_iff : HSWCover ↔ FiniteMath.Boundary.Verification.Transfer.HSWCover := Iff.rfl

/-- An exponential error absorbs every power. -/
theorem power_mul_exp_le {c : ℝ} (hc : 0 < c) (H : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^H * Real.exp (-(c*n)) ≤ 1 := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero H).comp
    (tendsto_id.const_mul_atTop hc)).comp tendsto_natCast_atTop_atTop
  have h₁ := h.const_mul ((1/c)^H)
  rw [mul_zero] at h₁
  filter_upwards [h₁.eventually (ge_mem_nhds zero_lt_one)] with n hn
  simp only [Function.comp_apply, id] at hn
  rw [← mul_assoc, ← mul_pow, ← mul_assoc, one_div, inv_mul_cancel₀ hc.ne', one_mul] at hn
  exact hn

/-- An error of smaller base is smaller by every inverse power. -/
theorem isBigO_of_base {f : ℕ → ℝ} {B θ A : ℝ} (hθ : 0 < θ) (hB : θ < B)
    (h : ∀ᶠ n : ℕ in atTop, |f n| ≤ θ ^ n) :
    f =O[atTop] fun n : ℕ => (n:ℝ)^(-A) * B^n := by
  have hB₀ : 0 < B := hθ.trans hB
  have hratio : 0 < Real.log (B/θ) := Real.log_pos (by rwa [one_lt_div hθ])
  apply IsBigO.of_bound 1
  filter_upwards [h, eventually_gt_atTop 0, power_mul_exp_le hratio ⌈A⌉₊] with n h₄ hn h₃
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₅ : θ ^ n = B ^ n * Real.exp (-(Real.log (B/θ) * n)) := by
    rw [Real.exp_neg, mul_comm (Real.log _), Real.exp_natCast_mul, Real.exp_log (by positivity),
      div_pow]
    field_simp
  have h₆ : Real.exp (-(Real.log (B/θ) * n)) ≤ (n:ℝ)^(-A) := by
    rw [Real.rpow_neg hn₀.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hn₀ _), mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) h₃
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (Nat.le_ceil A)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (Real.rpow_nonneg hn₀.le _) (by positivity : (0:ℝ) ≤ B^n))]
  calc |f n| ≤ B ^ n * Real.exp (-(Real.log (B/θ) * n)) := h₄.trans_eq h₅
    _ ≤ B ^ n * (n:ℝ)^(-A) := mul_le_mul_of_nonneg_left h₆ (by positivity)
    _ = _ := mul_comm _ _

end Bridge

/-- The statement of Xie holds: it is a consequence of the expansion. -/
theorem xie_span : XieSpan := by
  intro H
  obtain ⟨c, hc, h⟩ := FiniteMath.Verification.ExpansionKnown.span_exact
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [h, power_mul_exp_le hc H, eventually_ge_atTop 2] with n hn hp hn2
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hp
  have h₁ := hn (n-1) (by omega) le_rfl
  have h₂ : (0:ℝ) < 2^((n-1)*n) := by positivity
  let G := (univ : Finset (Fin (n-1) → Fin n → Bool)).filter fun x =>
    FiniteMath.Verification.ExpansionKnown.Exact (FiniteMath.Verification.ExpansionKnown.vectors x)
  have h₃ : (((univ : Finset (Fin (n-1) → Fin n → Bool)).filter fun x =>
      let A : Matrix (Fin (n-1)) (Fin n) ℝ := Matrix.of fun i j => if x i j then 1 else -1
      ∃ v : Fin n → ℝ, (∀ j, v j = 1 ∨ v j = -1) ∧
        v ∈ Submodule.span ℝ (Set.range A.row) ∧
        ∀ i, v ≠ A.row i ∧ v ≠ -A.row i).card : ℝ) + G.card ≤ 2^((n-1)*n) := by
    have hdisj : Disjoint ((univ : Finset (Fin (n-1) → Fin n → Bool)).filter fun x =>
        let A : Matrix (Fin (n-1)) (Fin n) ℝ := Matrix.of fun i j => if x i j then 1 else -1
        ∃ v : Fin n → ℝ, (∀ j, v j = 1 ∨ v j = -1) ∧
          v ∈ Submodule.span ℝ (Set.range A.row) ∧
          ∀ i, v ≠ A.row i ∧ v ≠ -A.row i) G := by
      rw [disjoint_filter]
      rintro x _ ⟨v, hv, hs, hne⟩ hE
      have : v ∈ {z | ∃ i, z = FiniteMath.Verification.ExpansionKnown.vectors x i ∨
          z = -FiniteMath.Verification.ExpansionKnown.vectors x i} := by
        rw [← hE.2]
        exact ⟨hs, hv⟩
      obtain ⟨i, hi | hi⟩ := this
      · exact (hne i).1 hi
      · exact (hne i).2 hi
    have h₄ := card_le_univ (((univ : Finset (Fin (n-1) → Fin n → Bool)).filter fun x =>
        let A : Matrix (Fin (n-1)) (Fin n) ℝ := Matrix.of fun i j => if x i j then 1 else -1
        ∃ v : Fin n → ℝ, (∀ j, v j = 1 ∨ v j = -1) ∧
          v ∈ Submodule.span ℝ (Set.range A.row) ∧
          ∀ i, v ≠ A.row i ∧ v ≠ -A.row i) ∪ G)
    rw [card_union_of_disjoint hdisj, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm n] at h₄
    exact_mod_cast h₄
  have h₅ : (G.card : ℝ) / 2^((n-1)*n) =
      FiniteMath.Verification.ExpansionKnown.pr (n-1) n
        FiniteMath.Verification.ExpansionKnown.Exact := rfl
  rw [← h₅] at h₁
  rw [div_le_iff₀ h₂]
  have h₆ : (1 - Real.exp (-(c*n))) * 2^((n-1)*n) ≤ G.card := by rwa [le_div_iff₀ h₂] at h₁
  linarith

/-- The last part of Theorem 11 with the covering lemma as its only hypothesis. -/
theorem polynomial_errors (h : HSWCover) : PolynomialErrors := by
  exact FiniteMath.Boundary.Verification.polynomial_errors h xie_span

theorem polynomial_six (h : HSWCover) : PolynomialSix := by
  exact FiniteMath.Boundary.Verification.polynomial_six h xie_span

/-- The same conclusions without hypotheses. The proof uses the strict gap for pair-free
singular squares. -/
theorem unconditional_errors : PolynomialErrors := by
  intro a b ha hb D
  obtain ⟨Z, hZ, h⟩ := FiniteMath.Boundary.Verification.finite_expansion a b ha hb D
  refine ⟨Z, hZ, fun A _ => ?_⟩
  obtain ⟨θ, ρ₀, hθ, hθB, hρ₀, _, h⟩ := h 0
  have h₁ := (tendsto_sub_atTop_nat b).eventually h
  constructor
  · refine isBigO_of_base hθ hθB ?_
    filter_upwards [h₁, eventually_ge_atTop b] with n hn hnb
    have h₂ := (hn 0 0 le_rfl hρ₀.le (by simp) (Or.inr rfl)).1
    rw [Nat.sub_add_cancel hnb] at h₂
    exact h₂
  · refine isBigO_of_base hθ hθB ?_
    filter_upwards [h₁, eventually_ge_atTop b] with n hn hnb
    have h₂ := (hn 0 0 le_rfl hρ₀.le (by simp) (Or.inr rfl)).2
    rw [Nat.sub_add_cancel hnb] at h₂
    exact h₂

theorem unconditional_six : PolynomialSix := by
  intro A _
  obtain ⟨θ, hθ, hθ', h⟩ := FiniteMath.Boundary.Verification.corank_two_six_terms
  exact ⟨isBigO_of_base hθ hθ' (h.mono fun n hn => hn.1),
    isBigO_of_base hθ hθ' (h.mono fun n hn => hn.2)⟩

end FiniteMath.Verification.ExpansionTransferKnown
end
