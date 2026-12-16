module

public import Mathlib.Probability.UniformOn
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
A stand-alone formulation using only Mathlib. Each coordinate gets its own fair coin.
A true bit means +1. The event tests the dimension of the real kernel.
-/
noncomputable section
namespace FairSigns
open ProbabilityTheory MeasureTheory Filter
open scoped Topology

abbrev Ω (n : ℕ) := (Fin n × Fin n) → Bool

def coins (n : ℕ) : Measure (Ω n) :=
  Measure.pi fun _ : Fin n × Fin n => uniformOn (Set.univ : Set Bool)

theorem fair (b : Bool) :
    (uniformOn (Set.univ : Set Bool)).real {b} = 1 / 2 := by
  rw [Measure.real_def, uniformOn_univ, Measure.count_singleton, Fintype.card_bool,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_one, Nat.cast_ofNat]

theorem probability_measure (n : ℕ) : IsProbabilityMeasure (coins n) := by
  unfold coins
  infer_instance

def matrix {n : ℕ} (ω : Ω n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if ω (i, j) then 1 else -1

/-- Every joint assignment of signs on an arbitrary set of positions has mass 2⁻ˢ. -/
theorem cylinder {n : ℕ} (S : Finset (Fin n × Fin n)) (b : Ω n) :
    (coins n).real {ω | ∀ p ∈ S, matrix ω p.1 p.2 = if b p then 1 else -1} =
      (1 / 2 : ℝ) ^ S.card := by
  have h : {ω : Ω n | ∀ p ∈ S, matrix ω p.1 p.2 = if b p then 1 else -1} =
      (S : Set (Fin n × Fin n)).pi (fun p => {b p}) := by
    ext ω
    apply forall_congr'
    intro p
    apply forall_congr'
    intro _
    change matrix ω p.1 p.2 = (if b p then 1 else -1) ↔ ω p = b p
    cases p with
    | mk i j =>
      cases hw : ω (i, j) <;> cases hb : b (i, j) <;> norm_num [matrix, hw, hb]
  rw [h, coins, Measure.real_def, Measure.pi_pi_finset, ENNReal.toReal_prod]
  simp_rw [← Measure.real_def, fair, Finset.prod_const]

theorem measurable_event (n k : ℕ) :
    MeasurableSet {ω : Ω n | k ≤ Module.finrank ℝ (LinearMap.ker (matrix ω).mulVecLin)} :=
  (Set.toFinite _).measurableSet

def tail (n k : ℕ) : ℝ :=
  (coins n).real {ω | k ≤ Module.finrank ℝ (LinearMap.ker (matrix ω).mulVecLin)}

/-- The error in the base of the probability is uniform in the corank. -/
def Rate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 0 < k → k < n →
    (1 / 2 : ℝ) ^ (n * k) ≤ tail n k ∧ tail n k ≤ (1 / 2 + ε) ^ (n * k)

/-- The same limit along every eventually admissible sequence. -/
def LogLimit : Prop :=
  ∀ k : ℕ → ℕ, (∀ᶠ n in atTop, 0 < k n ∧ k n < n) →
    Tendsto (fun n => Real.log (tail n (k n)) / (((n * k n : ℕ) : ℝ) * Real.log 2))
      atTop (𝓝 (-1))

/-- Raw count with all conventions fixed before importing any candidate proof. -/
def count (n k : ℕ) : ℝ :=
  (Nat.card {A : Matrix (Fin n) (Fin n) ℝ //
    (∀ i j, A i j = 1 ∨ A i j = -1) ∧ Matrix.rank A ≤ n - k} : ℝ) /
    (2 : ℝ) ^ (n * n)

def CountClaim : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → 1 ≤ k → k < n →
    (2 : ℝ) ^ (-(n : ℝ) * k) ≤ count n k ∧
    count n k ≤ (2 : ℝ) ^ (-(1 - ε) * n * k) ∧
    |(-Real.log (count n k)) / (Real.log 2 * ((n : ℝ) * k)) - 1| ≤ ε

def SequenceClaim : Prop :=
  ∀ k : ℕ → ℕ, (∀ᶠ n in atTop, 1 ≤ k n ∧ k n < n) →
    Tendsto (fun n => (-Real.log (count n (k n))) / (Real.log 2 * ((n : ℝ) * k n)))
      atTop (𝓝 1)

theorem measure_eq_uniform (n : ℕ) : coins n = uniformOn Set.univ := by
  unfold coins
  rw [← uniformOn_pi, Set.pi_univ]

theorem mass {n : ℕ} (E : Set (Ω n)) :
    (coins n).real E = (Nat.card E : ℝ) / (2 : ℝ) ^ (n * n) := by
  rw [measure_eq_uniform, Measure.real_def, uniformOn_univ,
    Measure.count_apply_finite E (Set.toFinite E), ← Set.ncard_eq_toFinset_card,
    ← Nat.card_coe_set_eq, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat]

theorem rank_nullity {n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    k ≤ Module.finrank ℝ (LinearMap.ker A.mulVecLin) ↔ A.rank ≤ n - k := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at h
  simp only [← Matrix.finrank_range_mulVecLin]
  omega

theorem signs {n : ℕ} (ω : Ω n) (i j : Fin n) :
    matrix ω i j = 1 ∨ matrix ω i j = -1 := by
  cases h : ω (i, j) <;> simp [matrix, h]

/-- A bijection of the events, including all matrices of larger than required corank. -/
def eventEquiv {n k : ℕ} (hk : k ≤ n) :
    {ω : Ω n // k ≤ Module.finrank ℝ (LinearMap.ker (matrix ω).mulVecLin)} ≃
    {A : Matrix (Fin n) (Fin n) ℝ //
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧ Matrix.rank A ≤ n - k} := by
  classical
  let decode (A : Matrix (Fin n) (Fin n) ℝ) : Ω n := fun p => decide (A p.1 p.2 = 1)
  have recover (A : Matrix (Fin n) (Fin n) ℝ) (h : ∀ i j, A i j = 1 ∨ A i j = -1) :
      matrix (decode A) = A := by
    ext i j
    rcases h i j with h | h <;> norm_num [matrix, decode, h]
  exact {
    toFun ω := ⟨matrix ω.val, signs ω.val, (rank_nullity hk _).mp ω.property⟩
    invFun A := ⟨decode A.val, (rank_nullity hk _).mpr (by
      rw [recover A.val A.property.1]
      exact A.property.2)⟩
    left_inv ω := by
      apply Subtype.ext
      funext p
      rcases p with ⟨i, j⟩
      change decide (matrix ω.val i j = 1) = ω.val (i, j)
      cases h : ω.val (i, j) <;> norm_num [matrix, h]
    right_inv A := Subtype.ext (recover A.val A.property.1)
  }

theorem event_finite {n k : ℕ} (hk : k ≤ n) :
    Finite {A : Matrix (Fin n) (Fin n) ℝ //
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧ Matrix.rank A ≤ n - k} :=
  Finite.of_equiv _ (eventEquiv hk)

theorem tail_eq_count {n k : ℕ} (hk : k ≤ n) : tail n k = count n k := by
  unfold tail count
  rw [mass]
  exact congrArg (fun m : ℕ => (m : ℝ) / (2 : ℝ) ^ (n * n)) (Nat.card_congr (eventEquiv hk))

theorem endpoint_zero (n : ℕ) : tail n 0 = 1 := by
  have := probability_measure n
  simp [tail]

theorem endpoint_full {n : ℕ} (hn : 0 < n) : tail n n = 0 := by
  have h : {ω : Ω n | n ≤ Module.finrank ℝ (LinearMap.ker (matrix ω).mulVecLin)} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro ω hω
    have hr := (rank_nullity le_rfl (matrix ω)).mp hω
    rw [Nat.sub_self, Nat.le_zero, ← Matrix.finrank_span_range_col, Submodule.finrank_eq_zero,
      Submodule.span_eq_bot] at hr
    let i : Fin n := ⟨0, hn⟩
    have hz : matrix ω i i = 0 := congrFun (hr _ ⟨i, rfl⟩) i
    rcases signs ω i i with h | h <;> linarith
  rw [tail, h, Measure.real_def, measure_empty, ENNReal.toReal_zero]

end FairSigns
