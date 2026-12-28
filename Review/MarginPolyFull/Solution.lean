module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Review.MarginTailProof.Completion

@[expose] public section

/-! # Polynomial bounds for dense regular squares and digraphs

Paper 8. The fixed-phase tail estimate, the bound on simultaneous admission
and the transfer between digraph models are unconditional. The normalized
starting estimates, dyadic moments and polynomial rates take the dense
enumeration theorem of Canfield, Greenhill and McKay as an explicit input. -/

noncomputable section
namespace FiniteMath.Verification.MarginPolyFull
open Finset MeasureTheory
open scoped Classical

/-- All rows and all columns have d ones. -/
def Regular {n : ℕ} (d : ℕ) (A : Fin n → Fin n → Bool) : Prop :=
  (∀ i, #{j | A i j = true} = d) ∧ ∀ j, #{i | A i j = true} = d

/-- There are no loops. -/
def Loopless {n : ℕ} (A : Fin n → Fin n → Bool) : Prop := ∀ i, A i i = false

/-- The adjacency matrix is singular over the reals. -/
def Singular {n : ℕ} (A : Fin n → Fin n → Bool) : Prop :=
  (Matrix.of fun i j => if A i j then (1 : ℝ) else 0).det = 0

/-- The probability that a uniform d-regular digraph on n vertices is singular, loops allowed. -/
def singularLoops (n d : ℕ) : ℝ :=
  (#{A : Fin n → Fin n → Bool | Regular d A ∧ Singular A} : ℝ) / #{A : Fin n → Fin n → Bool | Regular d A}

/-- The probability that a uniform d-regular digraph on n vertices without loops is singular. -/
def singularLoopless (n d : ℕ) : ℝ :=
  (#{A : Fin n → Fin n → Bool | (Regular d A ∧ Loopless A) ∧ Singular A} : ℝ) /
    #{A : Fin n → Fin n → Bool | Regular d A ∧ Loopless A}

/-- Rank deficiency over the reals. -/
def deficiency {n : ℕ} (A : Fin n → Fin n → Bool) : ℕ :=
  n - (Matrix.of fun i j => if A i j then (1 : ℝ) else 0).rank

/-- The uniform law on regular squares with unrestricted diagonal. -/
def pr (n d : ℕ) (E : (Fin n → Fin n → Bool) → Prop) : ℝ :=
  (#{A : Fin n → Fin n → Bool | Regular d A ∧ E A} : ℝ) /
    #{A : Fin n → Fin n → Bool | Regular d A}

/-- The number of binary m by n tables with row sums r and column sums t. -/
def tables {m n : ℕ} (r : Fin m → ℕ) (t : Fin n → ℕ) : ℕ :=
  #{X : Fin m → Fin n → Bool |
    (∀ i, #{j | X i j = true} = r i) ∧ ∀ j, #{i | X i j = true} = t j}

/-- The number of tables predicted by Canfield, Greenhill and McKay for row sums r and column
sums t of common total S. With q = S / (mn) the correction factor is
exp(-(1 - R / (q(1-q)mn)) (1 - C / (q(1-q)mn)) / 2), where R and C are the sums of the squared
deviations of the row sums and of the column sums from their means. -/
def predicted {m n : ℕ} (q : ℝ) (r : Fin m → ℕ) (t : Fin n → ℕ) : ℝ :=
  ((m * n).choose (∑ i, r i) : ℝ)⁻¹ * (∏ i, (n.choose (r i) : ℝ)) * (∏ j, (m.choose (t j) : ℝ)) *
    Real.exp (-(1 / 2) * (1 - (∑ i, ((r i : ℝ) - q * n) ^ 2) / (q * (1 - q) * m * n)) *
      (1 - (∑ j, ((t j : ℝ) - q * m) ^ 2) / (q * (1 - q) * m * n)))

/-- Canfield, Greenhill and McKay, Theorem 1, for comparable dimensions and a density between
η and 1 - η. The row sums deviate from their mean by O(n^(1/2+θ)) and the column sums by
O(m^(1/2+θ)) for some small θ > 0. Then the number of tables is (1 + o(1)) times the
predicted number, uniformly. -/
def DenseEnumeration : Prop :=
  ∀ lam η : ℝ, 0 < lam → 0 < η → ∃ θ : ℝ, 0 < θ ∧ ∀ K δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ m n : ℕ,
    n₀ ≤ n → lam * n ≤ m → lam * m ≤ n → ∀ q, η ≤ q → q ≤ 1 - η →
      ∀ (r : Fin m → ℕ) (t : Fin n → ℕ), (∑ i, r i : ℝ) = q * m * n → ∑ j, t j = ∑ i, r i →
        (∀ i, |(r i : ℝ) - q * n| ≤ K * (n : ℝ) ^ (1 / 2 + θ)) →
        (∀ j, |(t j : ℝ) - q * m| ≤ K * (m : ℝ) ^ (1 / 2 + θ)) →
          |(tables r t : ℝ) / predicted q r t - 1| ≤ δ

/-- A dyadic coefficient vector and a common target, indexed by none. -/
abbrev Point (n s : ℕ) := Option (Fin n) → ZMod (2 ^ s)

/-- The column congruence. -/
def Admits {n s : ℕ} (u : Point n s) (x : Fin n → Bool) : Prop :=
  ∑ i, (if x i then u (some i) else 0) = u none

/-- The indicator of the admitted words of weight d. -/
def weight {n s : ℕ} (d : ℕ) (u : Point n s) (x : Fin n → Bool) : ℝ :=
  if ∑ i, (x i).toNat = d then (if Admits u x then 1 else 0) else 0

/-- The absolute n-th moment of the unnormalized transform over the torus. -/
def moment {n s : ℕ} (d : ℕ) (u : Point n s) : ℝ :=
  ∫ y : Fin n → UnitAddCircle, ‖∑ x : Fin n → Bool, (weight d u x : ℂ) *
    ∏ i, (if x i then (AddCircle.toCircle (y i) : ℂ) else 1)‖ ^ n

/-- Reduction of a rational vector with odd denominators. -/
def reduce {n : ℕ} (s : ℕ) (w : Option (Fin n) → ℚ) : Point n s :=
  fun i => ((w i).num : ZMod (2 ^ s)) * ((w i).den : ZMod (2 ^ s))⁻¹

/-- The starting and final exponents. -/
def first (δ p : ℝ) (n : ℕ) : ℕ := ⌊(1 - δ) * n * Real.binEntropy p / Real.log 2⌋₊
def last (n d : ℕ) : ℕ := Nat.log 2 (n.choose d / n ^ 16)

/-- The rational equation is imposed before reduction, cancelling the common divisor. -/
def plane (n d s : ℕ) : Finset (Point n s) :=
  univ.filter fun u => ∃ w : Option (Fin n) → {q : ℚ // Odd q.den},
    (n : ℚ) * (w none : ℚ) = d * ∑ i, (w (some i) : ℚ) ∧ u = reduce s (fun i => w i)

/-- Absolute normalized transform of all admitted words. -/
def height {n s : ℕ} (d : ℕ) (u : Point n s) (y : Fin n → UnitAddCircle) : ℝ :=
  (2 : ℝ) ^ s * ‖∑ x : Fin n → Bool, (weight d u x : ℂ) *
    ∏ i, (if x i then (AddCircle.toCircle (y i) : ℂ) else 1)‖ / n.choose d

/-- The modulus of the odd translate at the newly added bit. -/
def oddHeight {n s : ℕ} (d : ℕ) (u : Point n (s + 1)) (y : Fin n → UnitAddCircle) : ℝ :=
  height d (fun i => ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ s)) (ZMod (2 ^ s)) (u i))
    (y + fun i => ZMod.toAddCircle (u (some i)))

/-- Lifts of the point v at the lower modulus, omitting X. -/
def cell {n s h : ℕ} (X : Finset (Point n (s + 1))) (d : ℕ) (v : Point n h) :
    Finset (Point n (s + 1)) :=
  {u ∈ plane n d (s + 1) \ X | (fun i => ZMod.cast (u i)) = v}

/-- A single-phase tail at exponent s+1, allowing exp(−5n) exceptional lifts.
The exponent h = s+1−k is k bits lower. The expected count is scaled by
the number (2^k)^n of possible lifts. -/
def FixedPhase (n d s h k : ℕ) (τ f : ℝ) : Prop :=
  ∃ X : Finset (Point n (s + 1)), (#X : ℝ) ≤ Real.exp (-(5 * n)) * ((2 : ℝ) ^ (s + 1)) ^ n ∧
    ∀ v ∈ plane n d h, height d v 0 ≤ 2 → ∀ y : Fin n → UnitAddCircle,
      (#{u ∈ cell X d v | τ < oddHeight d u y} : ℝ) ≤ f * ((2 : ℝ) ^ k) ^ n

/-- The fixed-phase estimate, with the constants of the growing moment argument.
L may be taken arbitrarily large and all cutoffs are uniform in the dense range. -/
def LiftTail (η : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ L : ℝ, A ≤ L ∧ ∃ k : ℕ, 1 ≤ k ∧ k * Real.log 2 ≤ 1.10 * L ∧
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∃ N : ℕ, ∀ n d : ℕ, N ≤ n →
      ∀ p, η ≤ p → p ≤ 1 - η → (d : ℝ) = p * n →
        ∀ s, first δ p n ≤ s → s < last n d →
          FixedPhase n d s (s + 1 - k) k
            (Real.exp (-(0.256 * (Real.log (n.choose d) - ((s + 1 : ℕ) : ℝ) * Real.log 2))))
            (Real.exp (-(0.19 * L * n)))

/-- Column characteristic-function envelope, normalized by the column mass. -/
def envelope {n : ℕ} (p : ℝ) (d : ℕ) (y : Fin n → UnitAddCircle) : ℝ :=
  ((∫ u : UnitAddCircle, ∏ i, ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * (AddCircle.toCircle (y i + u) : ℂ)‖)
    + 2 * ((n : ℝ) ^ 10)⁻¹) / (n.choose d * (p ^ d * (1 - p) ^ (n - d)))

/-- Chance of the prescribed row sums under independent columns of weight d. -/
def denom (n d : ℕ) : ℝ :=
  (#{A : Fin n → Fin n → Bool | Regular d A} : ℝ) / (n.choose d : ℝ) ^ n

/-- At exponent S one may exclude n²g^(n-3) normalized arrays,
where g = 2^S. At each later exponent s+1 one may mark an exp(-4n) fraction of
the points. Along every unmarked sequence the n-th absolute moment is at most
C times the number of regular squares divided by (2^t)^(n-1). This incorporates
the starting estimate as well as its continuation. -/
def DyadicMoments (η : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
    ∀ n d : ℕ, N ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → (d : ℝ) = p * n →
      let S := first δ p n
      ∃ (E : ∀ s, (Fin n → ZMod (2 ^ s)) → Prop) (M : ∀ s, Finset (Point n (s + 1))),
        #{u | E S u} ≤ n ^ 2 * (2 ^ S) ^ (n - 3) ∧
        (∀ s, S ≤ s → s < last n d →
          (#(M s) : ℝ) ≤ Real.exp (-(4 * n)) * ((2 : ℝ) ^ (s + 1)) ^ n) ∧
        ∀ w : Option (Fin n) → ℚ, (∀ i, Odd (w i).den) →
          (n : ℚ) * w none = d * ∑ i, w (some i) →
          (∃ i, w (some i) = 0) → (∃ i, w (some i) = 1) →
          (∀ v : ZMod 2, ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ < #{i | ((w (some i)).num : ZMod 2) = v}) →
          ¬ E S (fun i => reduce S w (some i)) →
          ∀ t, S ≤ t → t ≤ last n d →
            (∀ j, S ≤ j → j < t → reduce (j + 1) w ∉ M j) →
            ((2 : ℝ) ^ t) ^ n * moment d (reduce t w) ≤
              C * (2 : ℝ) ^ t * #{A : Fin n → Fin n → Bool | Regular d A}

/-- Logarithmic rate with a uniform constant and a positive probability. -/
def LogRate (D : ℝ) (n : ℕ) (p P : ℝ) : Prop :=
  0 < P ∧ |Real.log P + n * Real.binEntropy p| ≤ D * Real.log n

private theorem plane_eq (n d s : ℕ) : plane n d s = _root_.MarginPoly.plane n d s := by
  ext u
  simp only [plane, _root_.MarginPoly.plane, mem_filter, mem_univ, true_and, MarginGain.mem_points]
  rfl

private theorem phase_eq (n d s h k : ℕ) (τ f : ℝ) :
    FixedPhase n d s h k τ f = _root_.MarginPoly.FixedPhase n d s h k τ f := by
  simp only [FixedPhase, cell, plane_eq]
  rfl

private theorem tail_eq (η : ℝ) : LiftTail η = _root_.MarginPoly.LiftTail η := by
  simp only [LiftTail, phase_eq]
  rfl

/-- The absolute moment bounds the number of regular squares in a fixed slice. -/
theorem slice_integral {n s : ℕ} (d : ℕ) (u : Point n s) :
    (#{A : Fin n → Fin n → Bool | Regular d A ∧ ∀ j, Admits u (fun i => A i j)} : ℝ) ≤
      moment d u := by
  refine le_trans (Nat.cast_le.2 (MarginGain.Answer.count_mono _ _ ?_))
    (_root_.MarginPoly.slice_integral d u)
  intro X h
  exact ⟨(MarginLowRank.Answer.reg_same d d X).1 h.1, h.2⟩

/-- For l words that are independent modulo constants, at most this many
lower-modulus points satisfy all the congruences simultaneously. -/
theorem admission {n d l : ℕ} (hn : 0 < n) (hd : 0 < d) (X : Fin l → Fin n → Bool)
    (free : ∀ μ : Fin l → ℚ, ∀ q, (∀ j, (∑ i, if X i j then μ i else 0) = q) → μ = 0 ∧ q = 0)
    (h : ℕ) :
    (#{v ∈ plane n d h | ∀ i, Admits v (X i)} : ℝ) ≤
      ((2:ℝ)^h)^(n-l) * (d * Real.sqrt (l+1) ^ (l+1)) := by
  rw [plane_eq]
  exact _root_.MarginPoly.Tail.admission hn hd X free h

/-- The fixed-phase tail holds uniformly in the density range. -/
theorem fixed_phase_tail {η : ℝ} (hη : 0 < η) : LiftTail η := by
  rw [tail_eq]
  exact _root_.MarginPoly.Tail.fixed_phase_tail hη

/-- Sharp normalization for the two starting powers. This uses only dense enumeration. -/
theorem sharp_bounds (cgm : DenseEnumeration) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ n d : ℕ, N ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      (d : ℝ) = p * n →
        Real.exp (-(0.51 * n * Real.log n)) ≤ denom n d ∧
        (∀ y : Fin n → UnitAddCircle, envelope p d y ≤ 3 / 2) ∧
        (∫ y : Fin n → UnitAddCircle, envelope p d y ^ n) ≤ 1 / 2 * (C * denom n d) ∧
        (∫ y : Fin n → UnitAddCircle, envelope p d y ^ ⌊0.17 * (n : ℝ)⌋₊) ≤
          1 / 2 * (Real.exp (C * n) * denom n d) := by
  obtain ⟨C, c, N, h⟩ := _root_.MarginPoly.sharp_bounds cgm hη
  refine ⟨C, c, N, fun n d hn p p1 p2 hd => ?_⟩
  have eq : denom n d = _root_.MarginPoly.denom n d := by
    have reg : ∀ A : Fin n → Fin n → Bool, Regular d A ↔ MarginLowRank.Reg d d A :=
      MarginLowRank.Answer.reg_same d d
    simp only [denom, _root_.MarginPoly.denom, _root_.MarginPoly.total, reg]
  rw [eq]
  exact h n d hn p p1 p2 hd

/-- At both starting and later moduli the absolute moment is controlled on
unmarked sequences. The exceptional sets are bounded uniformly. -/
theorem moments (cgm : DenseEnumeration) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1/2) :
    DyadicMoments η := by
  obtain ⟨δ, hδ, hδ1, C, hC, N, H⟩ := _root_.MarginPoly.Tail.moments cgm hη hη1
  refine ⟨δ, hδ, hδ1, C, hC, N, fun n d hn p p1 p2 hd => ?_⟩
  obtain ⟨E, M, hE, hM, h⟩ := H n d hn p p1 p2 hd
  refine ⟨E, M, hE, hM, ?_⟩
  intro w odd balance zero one both ok t tl tu avoid
  let v : _root_.MarginPoly.Lift n := fun i => ⟨w i, odd i⟩
  have bal : _root_.MarginPoly.Balanced d v := by
    apply Subtype.ext
    simpa [v] using balance
  obtain ⟨i, hi⟩ := zero
  obtain ⟨j, hj⟩ := one
  have normal : _root_.MarginPoly.Normal v := ⟨⟨i,Subtype.ext hi⟩,⟨j,Subtype.ext hj⟩⟩
  have par : _root_.MarginPoly.Both v := by
    intro u
    refine (both u).trans_le (card_le_card fun k hk => ?_)
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    exact (MarginGood.par_eq _).trans (mem_filter.1 hk).2
  have eqT : (#{A : Fin n → Fin n → Bool | Regular d A} : ℝ) = _root_.MarginPoly.total n d := by
    unfold _root_.MarginPoly.total
    have eq : ∀ A : Fin n → Fin n → Bool, Regular d A ↔ MarginLowRank.Reg d d A :=
      MarginLowRank.Answer.reg_same d d
    simp only [eq]
  rw [eqT]
  exact h v bal normal par ok t tl tu avoid

/-- Polynomial bounds for exact deficiency one and singularity. -/
theorem poly_rate (cgm : DenseEnumeration) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n d : ℕ, N ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      (d : ℝ) = p * n →
        c * (n : ℝ) ^ 2 / n.choose d ≤ pr n d (fun X => deficiency X = 1) ∧
        pr n d (fun X => deficiency X = 1) ≤ pr n d (fun X => 1 ≤ deficiency X) ∧
        pr n d (fun X => 1 ≤ deficiency X) ≤ C * (n : ℝ) ^ 16 / n.choose d := by
  exact _root_.MarginPoly.poly_rate cgm hη hη1 (_root_.MarginPoly.Tail.moments cgm hη hη1)

/-- The transfer step, including the perfect matching bounds and entropy estimate. -/
theorem transfer {η c C : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hc : 0 < c) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, ∀ n d : ℕ, N ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      (d : ℝ) = p * n →
      c * (n : ℝ) ^ 2 / n.choose d ≤ singularLoops n d →
      singularLoops n d ≤ C * (n : ℝ) ^ 16 / n.choose d →
      LogRate D n p (singularLoops n d) ∧ LogRate D n p (singularLoopless n d) := by
  obtain ⟨D, hD, N, h⟩ := _root_.MarginPoly.transfer hη hη1 hc hC
  refine ⟨D, hD, N, fun n d hn p p1 p2 hd l u => ?_⟩
  obtain ⟨left, right⟩ := h n d hn p p1 p2 hd l u
  have b := right false
  rw [MarginDigraph.cond_eq] at b
  exact ⟨left, b⟩

/-- Uniform logarithmic error for dense regular digraphs, loops allowed and forbidden. -/
theorem digraphs (cgm : DenseEnumeration) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, ∀ n d : ℕ, N ≤ n → η * n ≤ d → (d : ℝ) ≤ (1 - η) * n →
      LogRate D n (d / n) (singularLoops n d) ∧ LogRate D n (d / n) (singularLoopless n d) := by
  obtain ⟨D, hD, N, h⟩ := _root_.MarginPoly.digraphs cgm hη hη1 (_root_.MarginPoly.Tail.moments cgm hη hη1)
  refine ⟨D, hD, N, fun n d hn l u => ?_⟩
  obtain ⟨left, right⟩ := h n d hn l u
  have b := right false
  rw [MarginDigraph.cond_eq] at b
  exact ⟨left, b⟩

end FiniteMath.Verification.MarginPolyFull

#print axioms FiniteMath.Verification.MarginPolyFull.slice_integral
#print axioms FiniteMath.Verification.MarginPolyFull.admission
#print axioms FiniteMath.Verification.MarginPolyFull.fixed_phase_tail
#print axioms FiniteMath.Verification.MarginPolyFull.sharp_bounds
#print axioms FiniteMath.Verification.MarginPolyFull.moments
#print axioms FiniteMath.Verification.MarginPolyFull.poly_rate
#print axioms FiniteMath.Verification.MarginPolyFull.transfer
#print axioms FiniteMath.Verification.MarginPolyFull.digraphs
