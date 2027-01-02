module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Review.LawProperProof.Explicit
public import Review.LawProperProof.ExtraUniform

@[expose] public section

/-! Paper 2, Section 21: Theorem 21.1 on the leading patterns of a rectangle and of a square with a vanishing
minor, and Lemma 21.2 on a rectangle with a bounded number of extra rows. The proofs are in the modules
of `LawProperProof`. This file does not import the statement file. -/

noncomputable section
namespace FiniteMath.Verification.LawProper
open Finset Matrix
open scoped Classical

variable {ι : Type} [Fintype ι]

/-- The probability vectors on the letters with largest weight at most `1 - η`. Weights may vanish. -/
def laws (ι : Type) [Fintype ι] (η : ℝ) : Set (ι → ℝ) :=
  {w | ((∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) ∧ ∀ i, w i ≤ 1 - η}

/-- The probability of an event for a matrix of independent letters of law `w`. -/
def prob {m n : ℕ} (w : ι → ℝ) (E : Matrix (Fin m) (Fin n) ι → Prop) : ℝ :=
  ∑ X, if E X then ∏ i, ∏ j, w (X i j) else 0

/-! ## Extra rows -/

section Rows
variable {q : ℕ} [Fact q.Prime] {m n : ℕ}

/-- The entropy, in natural logarithms. -/
def entropy (w : ι → ℝ) : ℝ := -∑ i, w i * Real.log (w i)

/-- The rank over the `q`-adic numbers is at most `n - r`, where `n` is the number of columns. -/
def Deficient (r : ℕ) (Y : Matrix (Fin m) (Fin n) ℤ_[q]) : Prop :=
  (Y.map (fun z : ℤ_[q] => (z : ℚ_[q]))).rank + r ≤ n

/-- No nonzero vector of weight at most `W` lies in the right kernel. -/
def NoShortRight (W : ℕ) (Y : Matrix (Fin m) (Fin n) (ZMod q)) : Prop :=
  ∀ v : Fin n → ZMod q, v ≠ 0 → Y *ᵥ v = 0 → W < #{j | v j ≠ 0}

/-- No nonzero vector of weight at most `W` lies in the left kernel. -/
def NoShortLeft (W : ℕ) (Y : Matrix (Fin m) (Fin n) (ZMod q)) : Prop :=
  ∀ v : Fin m → ZMod q, v ≠ 0 → v ᵥ* Y = 0 → W < #{i | v i ≠ 0}

/-- Lemma 21.2. The letters `x i` are `q`-adic integers with distinct residues. The matrix has `m` rows and `n`
columns with `0 ≤ m - n ≤ K`. Its entries are the letters plus arbitrary translations `U`. The cutoffs `W` and
`n₀` hold for all laws in the set at once. The first assertion excludes short vectors on both sides. The second
excludes them only on the right and holds on a neighbourhood `O` of the laws that are uniform on their support. -/
theorem extra_rows (x : ι → ℤ_[q]) (hx : Function.Injective fun i => PadicInt.toZMod (x i))
    (η : ℝ) (hη : 0 < η) (r K : ℕ) (hr : 1 ≤ r) (hK : 1 ≤ K) (ε : ℝ) (hε : 0 < ε) :
    (∃ W n₀ : ℕ, ∀ n ≥ n₀, ∀ w ∈ laws ι η, ∀ m : ℕ, n ≤ m → m ≤ n + K →
      ∀ U : Matrix (Fin m) (Fin n) ℤ_[q],
        prob w (fun X => Deficient r (X.map x + U) ∧ NoShortLeft W ((X.map x + U).map PadicInt.toZMod) ∧
          NoShortRight W ((X.map x + U).map PadicInt.toZMod)) ≤
        Real.exp (-(((m:ℝ) - n + r) * n * (entropy w - ε)))) ∧
    ∃ O : Set (ι → ℝ), IsOpen O ∧
      (∀ w ∈ laws ι η, (∀ i j, w i ≠ 0 → w j ≠ 0 → w i = w j) → w ∈ O) ∧
      ∃ W n₀ : ℕ, ∀ n ≥ n₀, ∀ w ∈ laws ι η ∩ O, ∀ m : ℕ, n ≤ m → m ≤ n + K →
        ∀ U : Matrix (Fin m) (Fin n) ℤ_[q],
          prob w (fun X => Deficient r (X.map x + U) ∧
            NoShortRight W ((X.map x + U).map PadicInt.toZMod)) ≤
          Real.exp (-(((m:ℝ) - n + r) * n * (entropy w - ε))) := by
  have mem (w : ι → ℝ) (hw : w ∈ laws ι η) : w ∈ JSS.Proper.laws ι η := hw
  have key (w : ι → ℝ) (n m : ℕ) (hm : n ≤ m) :
      Real.exp (-(((r+(m-n) : ℕ):ℝ) * n * (JSS.Shannon.entropy w - ε))) =
        Real.exp (-(((m:ℝ) - n + r) * n * (entropy w - ε))) := by
    push_cast [Nat.cast_sub hm]
    unfold entropy JSS.Shannon.entropy
    congr 2
    ring
  have left {m n W : ℕ} (Y : Matrix (Fin m) (Fin n) (ZMod q)) :
      JSS.NoShortRight W Yᵀ ↔ NoShortLeft W Y := by
    unfold JSS.NoShortRight NoShortLeft
    simp only [Matrix.mulVec_transpose]
  constructor
  · obtain ⟨W,N,h⟩ := JSS.Proper.uniform_extra (A := x) hx hε hη hr K
    refine ⟨W,N,fun n hn w hw m h1 h2 U => ?_⟩
    have h' := h n hn w (mem w hw) m h1 h2 U
    rw [key w n m h1,JSS.Sparse.mass_eq] at h'
    refine le_trans (le_of_eq ?_) h'
    unfold prob
    apply sum_congr rfl
    intro X _
    congr 1
    apply propext
    unfold JSS.Proper.Sided
    rw [left]
    exact and_congr Iff.rfl and_comm
  · obtain ⟨O,hO,hf,W,N,h⟩ := JSS.Proper.flat_extra (A := x) hx hε hη hr K
    refine ⟨O,hO,fun w hw hu => hf w (mem w hw) (fun i j hi hj => hu i j hi.ne' hj.ne'),W,N,
      fun n hn w hw m h1 h2 U => ?_⟩
    have h' := h n hn w ⟨mem w hw.1,hw.2⟩ m h1 h2 U
    rw [key w n m h1,JSS.Sparse.mass_eq] at h'
    refine le_trans (le_of_eq ?_) h'
    unfold prob
    apply sum_congr rfl
    intro X _
    congr 1
    apply propext
    exact ⟨fun h => ⟨h.1,h.2,JSS.Proper.noShort_zero _⟩,fun h => ⟨h.1,h.2.1⟩⟩

end Rows

/-! ## The leading patterns -/

variable {F : Type*} [Field F]

/-- The law extended by zero to the whole field. -/
def mass (a : ι → F) (w : ι → ℝ) (y : F) : ℝ := ∑ i, if a i = y then w i else 0

/-- The set of all ratios of two nonzero letters. -/
def ratios (a : ι → F) : Finset F :=
  ((univ : Finset (ι × ι)).filter (fun p => a p.1 ≠ 0 ∧ a p.2 ≠ 0)).image (fun p => a p.1 / a p.2)

/-- The number `D_j(g)`, the probability that `j` letters are the multiples by `g` of one further letter. -/
def D (a : ι → F) (w : ι → ℝ) {j : ℕ} (g : Fin j → ratios a) : ℝ :=
  ∑ x, w x * ∏ i, mass a w ((g i : F) * a x)

/-- The number `W_j` for rows of length `n`. -/
def W (a : ι → F) (w : ι → ℝ) (n j : ℕ) : ℝ := ∑ g : Fin j → ratios a, D a w g ^ n

/-- The number `Z`, the probability that a row of length `n` vanishes. -/
def Z (a : ι → F) (w : ι → ℝ) (n : ℕ) : ℝ := mass a w 0 ^ n

/-- The number `B_k(m,n)`. The sum runs over the numbers `z` of zero rows and `l j` of blocks of size `j+2`, where
`j` runs from `0` to `k-1`, with total loss `k`. The size of a block is one more than its loss, which is `j+1`
here. -/
def B (a : ι → F) (w : ι → ℝ) (k m n : ℕ) : ℝ :=
  ∑ z ∈ range (k+1), ∑ l ∈ Fintype.piFinset (fun _ : Fin k => range (k+1)),
    if z + ∑ j, (j.val+1) * l j = k then
      (m.descFactorial (z + ∑ j, (j.val+2) * l j) : ℝ) /
        (z.factorial * ∏ j, (((j.val+2).factorial : ℝ) ^ l j * (l j).factorial)) *
        Z a w n ^ z * ∏ j, W a w n (j.val+1) ^ l j
    else 0

/-- The number `M_k`. -/
def M (a : ι → F) (w : ι → ℝ) (k : ℕ) : ℝ := max (mass a w 0 ^ k) (∑ i, w i ^ (k+1))

/-- The event `F_k`: some minor of order `n-k` vanishes. -/
def VanishingMinor {n : ℕ} (k : ℕ) (Y : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ r c : Fin (n-k) ↪o Fin n, (Y.submatrix r c).det = 0

theorem prob_mass {m n : ℕ} (w : ι → ℝ) (E E' : Matrix (Fin m) (Fin n) ι → Prop) (h : ∀ X, E X ↔ E' X) :
    prob w E = JSS.Sparse.mass w E' := by
  have e : E = E' := funext fun X => propext (h X)
  subst e
  rfl

/-- Theorem 21.1. The letters `a i` are distinct elements of a field that contains the rational numbers. The saving
`γ`, the constant `C` and the cutoff `n₀` are the same for all laws with largest weight at most `1 - η`, and for
all numbers of rows between `k` and `n`. -/
theorem leading_patterns [Algebra ℚ F] (a : ι → F) (ha : Function.Injective a) (k : ℕ) (hk : 1 ≤ k)
    (η : ℝ) (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w ∈ laws ι η,
      (∀ m : ℕ, k < m → m < n →
        |prob w (fun X : Matrix (Fin m) (Fin n) ι => (X.map a).rank ≤ m - k) - B a w k m n| ≤
          C * (M a w k ^ n * Real.exp (-γ * n)) ∧
        |prob w (fun X : Matrix (Fin m) (Fin n) ι => (X.map a).rank = m - k) - B a w k m n| ≤
          C * (M a w k ^ n * Real.exp (-γ * n))) ∧
      |prob w (fun X : Matrix (Fin n) (Fin n) ι => (X.map a).rank ≤ n - k ∧ VanishingMinor k (X.map a)) -
          2 * B a w k n n| ≤ C * (M a w k ^ n * Real.exp (-γ * n)) ∧
      |prob w (fun X : Matrix (Fin n) (Fin n) ι => (X.map a).rank = n - k ∧ VanishingMinor k (X.map a)) -
          2 * B a w k n n| ≤ C * (M a w k ^ n * Real.exp (-γ * n)) := by
  obtain ⟨γ,hγ,h⟩ := JSS.Proper.uniform_good (k := k) a ha hk hη
  obtain ⟨n₀,h⟩ := Filter.eventually_atTop.mp h
  refine ⟨γ,hγ,1,max n₀ (k+1),fun n hn w hw => ?_⟩
  have g := h n ((le_max_left _ _).trans hn) w hw
  have hkn : k < n := (le_max_right _ _).trans hn
  have hB (m : ℕ) : B a w k m n = JSS.Proper.expected a w k m n :=
    (JSS.Proper.expected_explicit a w k m n).symm
  have hM : M a w k = JSS.Exact.base a w k := rfl
  rw [hB,hM]
  simp only [one_mul]
  refine ⟨fun m hkm hmn => ?_,?_,?_⟩
  · rw [hB]
    constructor
    · rw [prob_mass w _ _ fun X => (by omega : (X.map a).rank ≤ m - k ↔ (X.map a).rank + k ≤ m)]
      exact (JSS.Proper.rect_abs hw.1.1 hw.1.2 _).trans (g.rect_tail m hmn)
    · rw [prob_mass w _ _ fun X => (by omega : (X.map a).rank = m - k ↔ (X.map a).rank + k = m)]
      exact (JSS.Proper.rect_abs hw.1.1 hw.1.2 _).trans (g.rect_exact m hmn)
  · rw [prob_mass w _ _ fun X => and_congr_left fun _ =>
      (by omega : (X.map a).rank ≤ n - k ↔ (X.map a).rank + k ≤ n)]
    exact (JSS.Proper.square_abs hw.1.1 hw.1.2 _).trans g.square_tail
  · rw [prob_mass w _ _ fun X => and_congr_left fun _ =>
      (by omega : (X.map a).rank = n - k ↔ (X.map a).rank + k = n)]
    exact (JSS.Proper.square_abs hw.1.1 hw.1.2 _).trans g.square_exact

/-- The remark after the theorem: `B_k(m,n)` is at least `M_k^n`. So the relative error is exponentially small. -/
theorem leading_lower (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (k m n : ℕ) (hk : 1 ≤ k) (hm : k < m) :
    M a w k ^ n ≤ B a w k m n := by
  have h := JSS.Proper.expected_lower ha hw hs hk hm n
  rw [JSS.Proper.expected_explicit] at h
  exact h

end FiniteMath.Verification.LawProper
