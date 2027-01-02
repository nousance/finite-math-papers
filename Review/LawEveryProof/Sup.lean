module

public import Review.LawEveryProof.Rows
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# The supremum form of Theorem 1.2

The equivalence of the upper bound with the supremum form, for any numbers that satisfy the lower bound. The proofs
were written by the second reader of the statements and first stood in the tests of `LawEveryCorank`.
-/

noncomputable section
namespace FiniteMath.LawEvery
open Finset Filter Matrix
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {F : Type*} [Field F] [Nontrivial ι]

/-- The largest value of `|log (P n k) / (n log M_k) - 1|` for `1 ≤ k ≤ n - 1`. -/
def error (a : ι → F) (w : ι → ℝ) (P : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ⨆ k : Set.Icc 1 (n - 1), |Real.log (P n k) / (n * Real.log (base a w k)) - 1|

theorem base_mem (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1)
    (k : ℕ) (hk : 1 ≤ k) : 0 < base a w k ∧ base a w k < 1 :=
  ⟨base_pos a w hw k, base_lt_one a ha w hw hs k hk⟩

omit [Nontrivial ι] in
/-- For `n ≥ 2` the number `error` is one of the values and an upper bound for all of them. -/
theorem error_isGreatest (a : ι → F) (w : ι → ℝ) (P : ℕ → ℕ → ℝ) (n : ℕ) (hn : 2 ≤ n) :
    IsGreatest ((fun k : ℕ => |Real.log (P n k) / (n * Real.log (base a w k)) - 1|) '' Set.Icc 1 (n - 1))
      (error a w P n) := by
  have : Nonempty (Set.Icc 1 (n - 1)) := ⟨⟨1, by simp; omega⟩⟩
  constructor
  · obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite
      (f := fun k : Set.Icc 1 (n - 1) => |Real.log (P n k) / (n * Real.log (base a w k)) - 1|)
    exact ⟨k, k.2, hk⟩
  · rintro _ ⟨k, hk, rfl⟩
    exact le_ciSup (f := fun k : Set.Icc 1 (n - 1) =>
      |Real.log (P n k) / (n * Real.log (base a w k)) - 1|) (Set.finite_range _).bddAbove ⟨k, hk⟩

/-- The lower bound with exponent `n`, the one in the theorem for the tail, implies the hypothesis of
`upper_iff_error`. -/
theorem hypothesis_of_lower (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 < w s)
    (hs : ∑ s, w s = 1) (P : ℕ → ℕ → ℝ) (hP : ∀ n k, 1 ≤ k → k ≤ n - 1 → base a w k ^ n ≤ P n k) :
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k, 1 ≤ k → k ≤ n - 1 →
      base a w k ^ ((1 + ε) * n) ≤ P n k := by
  refine fun ε hε _ => ⟨0, fun n _ k hk hkn => le_trans ?_ (hP n k hk hkn)⟩
  have h := base_mem a ha w hw hs k hk
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge h.1 h.2.le (by nlinarith [n.cast_nonneg (α := ℝ)])

/-- The equivalence in Theorem 1.2. -/
theorem upper_iff_error (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 < w s)
    (hs : ∑ s, w s = 1) (P : ℕ → ℕ → ℝ)
    (hP : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k, 1 ≤ k → k ≤ n - 1 →
      base a w k ^ ((1 + ε) * n) ≤ P n k) :
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k, 1 ≤ k → k ≤ n - 1 →
      P n k ≤ base a w k ^ ((1 - ε) * n)) ↔ Tendsto (error a w P) atTop (𝓝 0) := by
  have hL : ∀ n k : ℕ, 1 ≤ k → k ≤ n - 1 → (n : ℝ) * Real.log (base a w k) < 0 := fun n k hk hkn => by
    have h := base_mem a ha w hw hs k hk
    exact mul_neg_of_pos_of_neg (by exact_mod_cast (by omega : 0 < n)) (Real.log_neg h.1 h.2)
  constructor
  · intro hU
    rw [Metric.tendsto_atTop]
    intro ε hε
    set δ := min (ε / 2) (1 / 2) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
    obtain ⟨n₁, h1⟩ := hP δ hδ0 hδ1
    obtain ⟨n₂, h2⟩ := hU δ hδ0 hδ1
    refine ⟨max 2 (max n₁ n₂), fun n hn => ?_⟩
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hn1' : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn2' : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    obtain ⟨⟨k, ⟨hk, hkn⟩, he⟩, -⟩ := error_isGreatest a w P n hn2
    simp only at he
    rw [← he, Real.dist_eq, sub_zero, abs_abs]
    refine lt_of_le_of_lt ?_ hδε
    have hM := base_mem a ha w hw hs k hk
    have hlo := h1 n hn1' k hk hkn
    have hup := h2 n hn2' k hk hkn
    have hPos : 0 < P n k := (Real.rpow_pos_of_pos hM.1 _).trans_le hlo
    have l1 := Real.log_le_log (Real.rpow_pos_of_pos hM.1 _) hlo
    have l2 := Real.log_le_log hPos hup
    rw [Real.log_rpow hM.1] at l1 l2
    have hneg := hL n k hk hkn
    rw [abs_le]
    constructor
    · have : 1 - δ ≤ Real.log (P n k) / (n * Real.log (base a w k)) := by
        rw [le_div_iff_of_neg hneg]; linarith
      linarith
    · have : Real.log (P n k) / (n * Real.log (base a w k)) ≤ 1 + δ := by
        rw [div_le_iff_of_neg hneg]; linarith
      linarith
  · intro hT ε hε hε1
    rw [Metric.tendsto_atTop] at hT
    obtain ⟨n₁, h1⟩ := hP (1 / 2) (by norm_num) (by norm_num)
    obtain ⟨n₂, h2⟩ := hT ε hε
    refine ⟨max n₁ n₂, fun n hn k hk hkn => ?_⟩
    have hM := base_mem a ha w hw hs k hk
    have hPos : 0 < P n k := (Real.rpow_pos_of_pos hM.1 _).trans_le (h1 n (le_trans (le_max_left _ _) hn) k hk hkn)
    have h3 := h2 n (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq, sub_zero] at h3
    have h4 := (error_isGreatest a w P n (by omega)).2 ⟨k, ⟨hk, hkn⟩, rfl⟩
    have h5 := (abs_lt.1 ((h4.trans (le_abs_self _)).trans_lt h3)).1
    have hneg := hL n k hk hkn
    have h6 : 1 - ε < Real.log (P n k) / (n * Real.log (base a w k)) := by linarith
    rw [lt_div_iff_of_neg hneg] at h6
    rw [← Real.log_le_log_iff hPos (Real.rpow_pos_of_pos hM.1 _), Real.log_rpow hM.1]
    linarith

/-- The supremum form follows from the bounds of `every_corank` by the equivalence, used twice. -/
theorem relative_error_of_bounds (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 < w s)
    (hs : ∑ s, w s = 1)
    (H : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ k, 1 ≤ k → k ≤ n - 1 →
        base a w k ^ n ≤ tail a w n n k ∧ tail a w n n k ≤ base a w k ^ ((1 - ε) * n)) ∧
      ∀ k, 1 ≤ k → k ≤ n - 1 →
        base a w k ^ ((1 + ε) * n) ≤ exactMass a w n n k ∧ exactMass a w n n k ≤ base a w k ^ ((1 - ε) * n)) :
    Tendsto (error a w fun n k => tail a w n n k) atTop (𝓝 0) ∧
    Tendsto (error a w fun n k => exactMass a w n n k) atTop (𝓝 0) := by
  constructor
  · refine (upper_iff_error a ha w hw hs _ ?_).1 fun ε h0 h1 => ?_
    · exact hypothesis_of_lower a ha w hw hs (fun n k => tail a w n n k) (fun n k hk hkn => lower_bound a w (fun s => (hw s).le) hs n n k (by omega))
    · obtain ⟨n₀, h⟩ := H ε h0 h1
      exact ⟨n₀, fun n hn k hk hkn => ((h n hn).1 k hk hkn).2⟩
  · refine (upper_iff_error a ha w hw hs _ fun ε h0 h1 => ?_).1 fun ε h0 h1 => ?_
    · obtain ⟨n₀, h⟩ := H ε h0 h1
      exact ⟨n₀, fun n hn k hk hkn => ((h n hn).2 k hk hkn).1⟩
    · obtain ⟨n₀, h⟩ := H ε h0 h1
      exact ⟨n₀, fun n hn k hk hkn => ((h n hn).2 k hk hkn).2⟩

end FiniteMath.LawEvery
