module

public import Mathlib.Probability.UniformOn
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Independent specification by a product of fair coins

A true bit gives +1. For an m by n matrix the deficiency on the row
side is the dimension of the kernel of the transpose. The rate and
logarithmic limit statements below depend only on Mathlib.
-/

noncomputable section
namespace RectCoins
open ProbabilityTheory MeasureTheory Filter Matrix
open scoped Topology

abbrev Ω (m n : ℕ) := (Fin m × Fin n) → Bool

def coins (m n : ℕ) : Measure (Ω m n) :=
  Measure.pi fun _ : Fin m × Fin n => uniformOn (Set.univ : Set Bool)

variable {m n k : ℕ}

def matrix (ω : Ω m n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => if ω (i, j) then 1 else -1

def deficiency (ω : Ω m n) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (matrix ω)ᵀ.mulVecLin)

def point (m n k : ℕ) : ℝ := (coins m n).real {ω | deficiency ω = k}

def tail (m n k : ℕ) : ℝ := (coins m n).real {ω | k ≤ deficiency ω}

def Rate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n k : ℕ, N ≤ n → 1 ≤ k → k < m → m ≤ n →
    (1/2 : ℝ)^(n*k) ≤ point m n k ∧ point m n k ≤ tail m n k ∧
    tail m n k ≤ (1/2 + ε)^(n*k)

def logError (n k : ℕ) (p : ℝ) : ℝ :=
  |(-Real.log p) / (Real.log 2 * ((n : ℝ) * k)) - 1|

def UniformLogLimit : Prop :=
  Tendsto (fun n : ℕ => sSup {e : ℝ | ∃ m k : ℕ, 1 ≤ k ∧ k < m ∧ m ≤ n ∧
    e = max (logError n k (point m n k)) (logError n k (tail m n k))}) atTop (𝓝 0)

def count (m n : ℕ) (P : ℕ → Prop) : ℝ :=
  (Nat.card {A : Matrix (Fin m) (Fin n) ℝ //
    (∀ i j, A i j = 1 ∨ A i j = -1) ∧ P A.rank} : ℝ) / (2 : ℝ)^(m*n)

def CountClaim : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n k : ℕ, N ≤ n → 1 ≤ k → k < m → m ≤ n →
    let q := count m n (fun r => r = m-k)
    let p := count m n (fun r => r ≤ m-k)
    (2 : ℝ)^(-(n:ℝ)*k) ≤ q ∧ q ≤ p ∧ p ≤ (2 : ℝ)^(-(1-ε)*n*k) ∧
    logError n k q ≤ ε ∧ logError n k p ≤ ε

theorem probability_measure (m n : ℕ) : IsProbabilityMeasure (coins m n) := by
  unfold coins
  infer_instance

theorem fair (b : Bool) :
    (uniformOn (Set.univ : Set Bool)).real {b} = 1 / 2 := by
  rw [Measure.real_def, uniformOn_univ, Measure.count_singleton, Fintype.card_bool,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_one, Nat.cast_ofNat]

/-- Every sign assignment on a prescribed set of positions has the expected mass. -/
theorem cylinder (S : Finset (Fin m × Fin n)) (b : Ω m n) :
    (coins m n).real {ω | ∀ p ∈ S, matrix ω p.1 p.2 = if b p then 1 else -1} =
      (1/2 : ℝ)^S.card := by
  have h : {ω : Ω m n | ∀ p ∈ S, matrix ω p.1 p.2 = if b p then 1 else -1} =
      (S : Set (Fin m × Fin n)).pi (fun p => {b p}) := by
    ext ω
    apply forall_congr'
    rintro ⟨i, j⟩
    apply forall_congr'
    intro _
    change matrix ω i j = (if b (i, j) then 1 else -1) ↔ ω (i, j) = b (i, j)
    cases hw : ω (i, j) <;> cases hb : b (i, j) <;> norm_num [matrix, hw, hb]
  rw [h, coins, Measure.real_def, Measure.pi_pi_finset, ENNReal.toReal_prod]
  simp_rw [← Measure.real_def, fair, Finset.prod_const]

theorem mass (E : Set (Ω m n)) :
    (coins m n).real E = (Nat.card E : ℝ) / (2 : ℝ)^(m*n) := by
  rw [coins, ← uniformOn_pi, Set.pi_univ, Measure.real_def, uniformOn_univ,
    Measure.count_apply_finite E (Set.toFinite E), ← Set.ncard_eq_toFinset_card,
    ← Nat.card_coe_set_eq, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat]

theorem signs (ω : Ω m n) (i : Fin m) (j : Fin n) :
    matrix ω i j = 1 ∨ matrix ω i j = -1 := by
  cases h : ω (i, j) <;> simp [matrix, h]

/-- This bijection works for any predicate on ordinary real rank. -/
def eventEquiv (m n : ℕ) (P : ℕ → Prop) :
    {ω : Ω m n // P (matrix ω).rank} ≃
    {A : Matrix (Fin m) (Fin n) ℝ // (∀ i j, A i j = 1 ∨ A i j = -1) ∧ P A.rank} := by
  classical
  let decode (A : Matrix (Fin m) (Fin n) ℝ) : Ω m n := fun p => decide (A p.1 p.2 = 1)
  have recover (A : Matrix (Fin m) (Fin n) ℝ) (h : ∀ i j, A i j = 1 ∨ A i j = -1) :
      matrix (decode A) = A := by
    ext i j
    rcases h i j with h | h <;> norm_num [matrix, decode, h]
  exact {
    toFun ω := ⟨matrix ω.val, signs ω.val, ω.property⟩
    invFun A := ⟨decode A.val, by rw [recover A.val A.property.1]; exact A.property.2⟩
    left_inv ω := by
      apply Subtype.ext
      funext p
      rcases p with ⟨i, j⟩
      change decide (matrix ω.val i j = 1) = ω.val (i, j)
      cases h : ω.val (i, j) <;> norm_num [matrix, h]
    right_inv A := Subtype.ext (recover A.val A.property.1)
  }

theorem rank_nullity (ω : Ω m n) : (matrix ω).rank + deficiency ω = m := by
  have h := LinearMap.finrank_range_add_finrank_ker (matrix ω)ᵀ.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at h
  rw [← Matrix.rank_transpose, ← Matrix.finrank_range_mulVecLin]
  exact h

theorem rank_law (m n : ℕ) (P : ℕ → Prop) :
    (coins m n).real {ω | P (matrix ω).rank} = count m n P := by
  rw [mass, count]
  exact congrArg (fun t : ℕ => (t : ℝ) / (2 : ℝ)^(m*n))
    (Nat.card_congr (eventEquiv m n P))

theorem point_eq_count (n : ℕ) (hk : k ≤ m) :
    point m n k = count m n (fun r => r = m-k) := by
  rw [point, ← rank_law]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  have := rank_nullity ω
  omega

theorem tail_eq_count (n : ℕ) (hk : k ≤ m) :
    tail m n k = count m n (fun r => r ≤ m-k) := by
  rw [tail, ← rank_law]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  have := rank_nullity ω
  omega

/-- A nonempty sign matrix has positive rank. -/
theorem deficiency_lt (hm : 0 < m) (hn : 0 < n) (ω : Ω m n) : deficiency ω < m := by
  by_contra h
  have hr : (matrix ω).rank = 0 := by
    have := rank_nullity ω
    omega
  rw [← Matrix.finrank_span_range_col, Submodule.finrank_eq_zero,
    Submodule.span_eq_bot] at hr
  let i : Fin m := ⟨0, hm⟩
  let j : Fin n := ⟨0, hn⟩
  have hz : matrix ω i j = 0 := congrFun (hr _ ⟨j, rfl⟩) i
  rcases signs ω i j with hh | hh <;> linarith

theorem endpoint (hm : 0 < m) (hn : 0 < n) : point m n m = 0 ∧ tail m n m = 0 := by
  have h : {ω : Ω m n | deficiency ω = m} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω => (deficiency_lt hm hn ω).ne
  have h' : {ω : Ω m n | m ≤ deficiency ω} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω => (deficiency_lt hm hn ω).not_ge
  simp [point, tail, h, h', Measure.real_def]

theorem rate_of_count (h : CountClaim) : Rate := by
  intro ε hε
  let δ := Real.log (1 + 2 * ε) / Real.log 2
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hpos : 0 < δ := div_pos (Real.log_pos (by linarith)) hlog
  have base : (2 : ℝ) ^ (δ - 1) = 1 / 2 + ε := by
    rw [Real.rpow_sub_one (by norm_num), Real.rpow_def_of_pos (by norm_num)]
    unfold δ
    rw [mul_div_cancel₀ _ hlog.ne', Real.exp_log (by linarith)]
    ring
  obtain ⟨N, hN⟩ := h δ hpos
  refine ⟨N, fun m n k hn hk hkm hmn => ?_⟩
  rw [point_eq_count n hkm.le, tail_eq_count n hkm.le]
  obtain ⟨hl, he, hu, _⟩ := hN m n k hn hk hkm hmn
  refine ⟨?_, he, ?_⟩
  · rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      Nat.cast_mul, ← mul_assoc, neg_one_mul]
    exact hl
  · rw [← base, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_mul,
      ← mul_assoc, ← neg_sub]
    exact hu

theorem uniformLogLimit_of_count (h : CountClaim) : UniformLogLimit := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (by positivity)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2] with n hn hn'
  let err (m k : ℕ) := max (logError n k (point m n k)) (logError n k (tail m n k))
  let E := {e : ℝ | ∃ m k : ℕ, 1 ≤ k ∧ k < m ∧ m ≤ n ∧ e = err m k}
  have h1 : err 2 1 ∈ E := ⟨2, 1, le_rfl, by decide, hn', rfl⟩
  have hub : ε / 2 ∈ upperBounds E := by
    rintro _ ⟨m, k, hk, hkm, hmn, rfl⟩
    unfold err
    rw [point_eq_count n hkm.le, tail_eq_count n hkm.le, max_le_iff]
    exact (hN m n k hn hk hkm hmn).2.2.2
  have hpos : 0 ≤ sSup E :=
    ((abs_nonneg _).trans (le_max_left _ _)).trans (le_csSup ⟨_, hub⟩ h1)
  change dist (sSup E) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos]
  exact (csSup_le ⟨_, h1⟩ hub).trans_lt (by linarith)

end RectCoins
