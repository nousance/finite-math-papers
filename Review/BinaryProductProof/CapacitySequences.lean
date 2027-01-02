module

public import Review.BinaryProductProof.CapacityFive
public import Review.BinaryProductProof.CapacitySix
public import Review.BinaryProductProof.CapacityWeighed
public import Review.BinaryProductProof.CapacitySaturated
public import Review.BinaryProductProof.CapacityRecurrence
public import Review.BinaryProductProof.SpanningInformation

@[expose] public section

/-! # The sequences that follow from the tables -/

noncomputable section
namespace SignProjection.Spanning.Tables.Terms

open Finset
open scoped Classical Nat

def squareCount (d n : ℕ) : ℕ :=
  {M : Matrix (Fin n) (Fin n) ℝ | (∀ x y, M x y = 0 ∨ M x y = 1) ∧ M.rank = d}.ncard

def firstKind (d n : ℕ) (μ : Submodule ℝ (Fin n → ℝ) → ℤ) : ℤ :=
  ∑ᶠ V ∈ {V | Flat V ∧ Module.finrank ℝ V = d}, |μ V|

def secondKind (d n : ℕ) : ℕ :=
  {V : Submodule ℝ (Fin n → ℝ) | Flat V ∧ Module.finrank ℝ V = d}.ncard

theorem square_total (d n : ℕ) :
    (squareCount d n : ℚ) = gapMap 0 (fun i j => (basics d i j : ℚ)) n := (gap_counts d 0 n).symm

theorem square_six (h6 : ∀ i j, basics 6 i j = entry table6 i j) (n : ℕ) :
    (squareCount 6 n : ℚ) = powers square6 n / 5760 := by
  have e : (fun i j => (basics 6 i j : ℚ)) = fun i j => (entry table6 i j : ℚ) := by
    funext i j; rw [h6]
  have h := squares_rows low_six fits_six rows_six n
  rw [terms_six, pw_reverse, pw_times] at h
  rw [square_total, e, powers_eq]
  push_cast at h
  linear_combination h / 2903040

theorem square_five (h5 : ∀ i j, basics 5 i j = entry table5 i j) (n : ℕ) :
    (squareCount 5 n : ℚ) = powers square5 n / 2880 := by
  have e : (fun i j => (basics 5 i j : ℚ)) = fun i j => (entry table5 i j : ℚ) := by
    funext i j; rw [h5]
  have h := squares_rows low_five fits_five rows_five n
  rw [terms_five, pw_reverse, pw_times] at h
  rw [square_total, e, powers_eq]
  push_cast at h
  linear_combination h / 23040

theorem ev_row (n : ℕ) (l : List ℤ) : ev (n+1) 0 l = pw n (rowPowers 1 0 l) := by
  rw [pw_rowPowers, one_pow, Nat.cast_one, one_mul]

theorem first_six (h6 : ∀ i j, basics 6 i j = entry table6 i j) {n : ℕ}
    {μ : Submodule ℝ (Fin n → ℝ) → ℤ} (hμ : Mobius μ) :
    (firstKind 6 n μ : ℚ) = powers first6 n / 11520 := by
  have e : (fun i j => (basics 6 i j : ℚ)) = fun i j => (entry table6 i j : ℚ) := by
    funext i j; rw [h6]
  have h := weights_terms (d := 6) low_six fits_below_six n
  have e' : ev (n+1) 0 (weigh 6 2903040 table6) = 252 * pw n first6 := by
    rw [ev_row, weigh_six, pw_reverse, pw_times]
  rw [e'] at h
  rw [firstKind, ← weight_counts 6 hμ, e, powers_eq]
  push_cast at h
  linear_combination h / 2903040

theorem second_six (hJ : ∀ a q, J 6 a q q = lookup saturated6 a q) (n : ℕ) :
    (secondKind 6 n : ℚ) = powers second6 n / 11520 := by
  have h := ev_saturate n 2903040 saturated6 proper_six
  rw [ev_row, saturate_six, pw_reverse, pw_times] at h
  rw [secondKind, second_total, powers_eq]
  simp only [hJ]
  push_cast at h ⊢
  linear_combination -h / 2903040

theorem term_counts : square6.length = 189 ∧ square5.length = 94 ∧ first6.length = 37 ∧
    second6.length = 37 ∧ ∀ T ∈ [square6, square5, first6, second6],
      (T.map Prod.fst).Nodup ∧ ∀ t ∈ T, t.1 ≠ 0 ∧ t.2 ≠ 0 := by
  decide +kernel

/-! ## Values -/

theorem value_of {x : ℕ} {T : List (ℕ × ℤ)} {n D v : ℕ} (hD : D ≠ 0) (h : (x : ℚ) = powers T n / D)
    (e : pw n T = D * v) : x = v := by
  have : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  rw [powers_eq, e] at h
  push_cast at h
  rw [mul_div_cancel_left₀ _ this] at h
  exact_mod_cast h

theorem integer_of {x : ℤ} {T : List (ℕ × ℤ)} {n D v : ℕ} (hD : D ≠ 0) (h : (x : ℚ) = powers T n / D)
    (e : pw n T = D * v) : x = v := by
  have : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  rw [powers_eq, e] at h
  push_cast at h
  rw [mul_div_cancel_left₀ _ this] at h
  exact_mod_cast h

theorem square_values (h6 : ∀ i j, basics 6 i j = entry table6 i j) :
    (∀ n < 6, squareCount 6 n = 0) ∧ squareCount 6 6 = 28836612000 ∧
      squareCount 6 7 = 259286329895040 ∧ squareCount 6 8 = 720988662376725120 := by
  have zero : ∀ n < 6, pw n square6 = 0 := by decide +kernel
  refine ⟨fun n hn => value_of (D := 5760) (by norm_num) (square_six h6 n) ?_,
    value_of (D := 5760) (by norm_num) (square_six h6 6) ?_,
    value_of (D := 5760) (by norm_num) (square_six h6 7) ?_,
    value_of (D := 5760) (by norm_num) (square_six h6 8) ?_⟩
  · rw [zero n hn]; norm_num
  all_goals decide +kernel

theorem first_values (h6 : ∀ i j, basics 6 i j = entry table6 i j)
    {μ : ∀ n, Submodule ℝ (Fin n → ℝ) → ℤ} (hμ : ∀ n, Mobius (μ n)) :
    firstKind 6 6 (μ 6) = 371909 ∧ firstKind 6 7 (μ 7) = 169824305 ∧
    firstKind 6 8 (μ 8) = 30623870732 ∧ firstKind 6 9 (μ 9) = 3829831100340 ∧
    firstKind 6 10 (μ 10) = 391868440890003 ∧ firstKind 6 11 (μ 11) = 35316830041947300 := by
  refine ⟨integer_of (D := 11520) (by norm_num) (first_six h6 (hμ 6)) ?_,
    integer_of (D := 11520) (by norm_num) (first_six h6 (hμ 7)) ?_,
    integer_of (D := 11520) (by norm_num) (first_six h6 (hμ 8)) ?_,
    integer_of (D := 11520) (by norm_num) (first_six h6 (hμ 9)) ?_,
    integer_of (D := 11520) (by norm_num) (first_six h6 (hμ 10)) ?_,
    integer_of (D := 11520) (by norm_num) (first_six h6 (hμ 11)) ?_⟩
  all_goals decide +kernel

theorem second_values (hJ : ∀ a q, J 6 a q q = lookup saturated6 a q) :
    secondKind 6 6 = 1 ∧ secondKind 6 7 = 4793733 ∧ secondKind 6 8 = 2244857503 ∧
    secondKind 6 9 = 523095824475 ∧ secondKind 6 10 = 83929022113167 := by
  refine ⟨value_of (D := 11520) (by norm_num) (second_six hJ 6) ?_,
    value_of (D := 11520) (by norm_num) (second_six hJ 7) ?_,
    value_of (D := 11520) (by norm_num) (second_six hJ 8) ?_,
    value_of (D := 11520) (by norm_num) (second_six hJ 9) ?_,
    value_of (D := 11520) (by norm_num) (second_six hJ 10) ?_⟩
  all_goals decide +kernel

/-! ## Orders -/

theorem orders {T : List (ℕ × ℤ)} (hT : T ∈ [square6, square5, first6, second6]) {w : ℕ → ℚ} {D : ℚ}
    (hD : D ≠ 0) (hw : ∀ n, w n = powers T n / D) : LeastOrder w T.length := by
  obtain ⟨-, -, -, -, h⟩ := term_counts
  have := least_order (h T hT).1 (h T hT).2 hD
  rwa [← funext hw] at this

theorem square_order (h6 : ∀ i j, basics 6 i j = entry table6 i j) :
    LeastOrder (fun n => (squareCount 6 n : ℚ)) 189 :=
  term_counts.1 ▸ orders (by simp) (by norm_num) (square_six h6)

theorem first_order (h6 : ∀ i j, basics 6 i j = entry table6 i j)
    {μ : ∀ n, Submodule ℝ (Fin n → ℝ) → ℤ} (hμ : ∀ n, Mobius (μ n)) :
    LeastOrder (fun n => (firstKind 6 n (μ n) : ℚ)) 37 :=
  term_counts.2.2.1 ▸ orders (by simp) (by norm_num) fun n => first_six h6 (hμ n)

theorem second_order (hJ : ∀ a q, J 6 a q q = lookup saturated6 a q) :
    LeastOrder (fun n => (secondKind 6 n : ℚ)) 37 :=
  term_counts.2.2.2.1 ▸ orders (by simp) (by norm_num) (second_six hJ)

end SignProjection.Spanning.Tables.Terms
