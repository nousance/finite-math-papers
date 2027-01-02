module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Review.DiagonalRowsProof.Change
public import Review.DiagonalRowsProof.Tests
public import Review.DiagonalRowsProof.Displays
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! # The joint law of a few further rows of a regular table with prescribed rows

Companion to Paper 8 (Forbidding loops in a dense regular digraph), the steps "A bounded number of rows" and "Three residual rows"
in the proof of Lemma 6.1. A regular table is a binary m x n matrix with d = δn ones in every row and e = δm ones in every column,
with λn ≤ m ≤ n and η ≤ δ ≤ 1 - η. The product law makes the t further rows independent and uniform among the rows of weight d. The
theorem of Canfield, Greenhill and McKay on the number of dense binary tables with given line sums is a hypothesis,
`DenseEnumeration`. -/

noncomputable section
namespace FiniteMath.Verification.DiagonalDensity
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator

/-- All row sums are d and all column sums are e. -/
def Regular {m n : ℕ} (d e : ℕ) (H : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | H i j = true} = d) ∧ ∀ j, #{i | H i j = true} = e

/-- The density δ. -/
def density (n d : ℕ) : ℝ := (d : ℝ) / n

/-- The conditional expectation of X given E, for a uniform regular table. -/
def mean (m n d e : ℕ) (E : (Fin m → Fin n → Bool) → Prop) (X : (Fin m → Fin n → Bool) → ℝ) : ℝ :=
  (∑ H : Fin m → Fin n → Bool with Regular d e H ∧ E H, X H) / #{H : Fin m → Fin n → Bool | Regular d e H ∧ E H}

/-- The rows at the places ρ are the rows u. -/
def Given {m n h : ℕ} (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool) (H : Fin m → Fin n → Bool) : Prop :=
  ∀ i, H (ρ i) = u i

/-- The mean of f over t independent uniform rows of weight d. -/
def rowMean (n d t : ℕ) (f : (Fin t → Fin n → Bool) → ℝ) : ℝ :=
  (∑ x : Fin t → Fin n → Bool with ∀ i, #{j | x i j = true} = d, f x) /
    #{x : Fin t → Fin n → Bool | ∀ i, #{j | x i j = true} = d}

/-- The centered row u - δ. -/
def centered {n : ℕ} (d : ℕ) (u : Fin n → Bool) (j : Fin n) : ℝ := (if u j then 1 else 0) - density n d

/-- The density of the rows x at the places σ, given the rows u at the places ρ, relative to independent uniform rows of weight d. -/
def relative {m n h t : ℕ} (d e : ℕ) (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool) (σ : Fin t ↪ Fin m) (x : Fin t → Fin n → Bool) : ℝ :=
  (n.choose d : ℝ) ^ t * mean m n d e (Given ρ u) (fun H => if ∀ i, H (σ i) = x i then 1 else 0)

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

open DiagonalRows MarginMatch in
lemma rowMean_eq (n d t : ℕ) (f : (Fin t → Fin n → Bool) → ℝ) : rowMean n d t f = avP t n d f := by
  have : (univ.filter fun x : Fin t → Fin n → Bool => ∀ i, #{j | x i j = true} = d) = lists t n d := by
    ext x; simp [lists, words, Fintype.mem_piFinset]
  unfold rowMean avP
  rw [this, card_lists]; push_cast; rfl

lemma cast_density {n d : ℕ} (hn : 0 < n) : (d : ℝ) = density n d * n := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold density; field_simp

lemma cast_column {m n d e : ℕ} (hn : 0 < n) (h : m * d = n * e) : (e : ℝ) = density n d * m := by
  have h0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have : (m : ℝ) * d = n * e := by exact_mod_cast h
  unfold density; field_simp; linarith

lemma le_of_density {n d : ℕ} {η : ℝ} (hη : 0 < η) (hn : 0 < n) (h : density n d ≤ 1 - η) : d ≤ n := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold density at h
  rw [div_le_iff₀ h0] at h
  have : (d : ℝ) ≤ n := by nlinarith
  exact_mod_cast this

lemma bit_eq (p : ℝ) (b : Bool) : (if b = true then (1 : ℝ) else 0) - p = MarginMatch.bit p b := by
  unfold MarginMatch.bit; cases b <;> simp

lemma mean_eq {m n d e h : ℕ} (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool) (f : (Fin m → Fin n → Bool) → ℝ) :
    mean m n d e (Given ρ u) f = DiagonalRows.avU d e ρ u f := by
  unfold mean DiagonalRows.avU DiagonalRows.comp; congr!

lemma relative_eq {m n d e h t : ℕ} (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool) (σ : Fin t ↪ Fin m) (x : Fin t → Fin n → Bool) :
    relative d e ρ u σ x = DiagonalRows.rel d e ρ σ u x := by
  unfold relative DiagonalRows.rel
  rw [mean_eq, mul_div_assoc]
  congr 1
  unfold DiagonalRows.avU
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 3
  ext H; simp [funext_iff]

lemma lists_mem {n d t : ℕ} {x : Fin t → Fin n → Bool} (hx : ∀ i, #{j | x i j = true} = d) : x ∈ MarginMatch.lists t n d :=
  Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_univ _, hx i⟩

/-- Formula (16) of Paper 8 at h + t rows divided by the formula at h rows: with V the sum of the t centered rows x and U_i the
centered prescribed rows, the relative density is (1 + o(1)) exp((t n - s^(-1) (|V|^2 + 2 ⟨V, sum_i U_i⟩)) / (2m)). -/
theorem density_formula (cgm : DenseEnumeration) (h t : ℕ) {lam η ε : ℝ} (hl : 0 < lam) (hη : 0 < η) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ d e : ℕ, m * d = n * e →
      η ≤ density n d → density n d ≤ 1 - η →
        ∀ (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool), (∀ i, #{j | u i j = true} = d) →
          ∀ σ : Fin t ↪ Fin m, (∀ i j, ρ i ≠ σ j) →
            ∀ x : Fin t → Fin n → Bool, (∀ i, #{j | x i j = true} = d) →
              |relative d e ρ u σ x / Real.exp ((t * n - (density n d * (1 - density n d))⁻¹ *
                (∑ l, (∑ i, centered d (x i) l) ^ 2 + 2 * ∑ l, (∑ i, centered d (x i) l) * ∑ i, centered d (u i) l)) / (2 * m)) - 1| ≤ ε := by
  obtain ⟨n₀, H⟩ := DiagonalRows.rel_all cgm h t hl hη hε
  refine ⟨max n₀ 1, fun m n hn hm hmn d e hde h1 h2 ρ u hu σ hσ => ?_⟩
  have n0 : 0 < n := by omega
  have Q := H m n (by omega) hm hmn _ h1 h2 d e (cast_density n0) (cast_column n0 hde) ρ u (fun i => mem_filter.2 ⟨mem_univ _, hu i⟩) σ hσ
  intro x hx
  have m0 : 0 < m := by
    have : (0 : ℝ) < m := lt_of_lt_of_le (mul_pos hl (by exact_mod_cast n0)) hm
    exact_mod_cast this
  have q := (Q.1 x (lists_mem hx)).1
  rw [DiagonalRows.expo_eq (by linarith) (by linarith) m0 (cast_density n0) u (lists_mem hx)] at q
  rw [relative_eq]
  simp only [centered, bit_eq]
  exact q

/-- The relative density is uniformly bounded. -/
theorem density_bounded (cgm : DenseEnumeration) (h t : ℕ) {lam η : ℝ} (hl : 0 < lam) (hη : 0 < η) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ d e : ℕ, m * d = n * e →
      η ≤ density n d → density n d ≤ 1 - η →
        ∀ (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool), (∀ i, #{j | u i j = true} = d) →
          ∀ σ : Fin t ↪ Fin m, (∀ i j, ρ i ≠ σ j) →
            ∀ x : Fin t → Fin n → Bool, (∀ i, #{j | x i j = true} = d) → relative d e ρ u σ x ≤ C := by
  obtain ⟨n₀, H⟩ := DiagonalRows.rel_all cgm h t hl hη one_pos
  refine ⟨Real.exp (((t : ℝ) + (h : ℝ) ^ 2 / η ^ 2) / (2 * lam) + 1), max n₀ 1, fun m n hn hm hmn d e hde h1 h2 ρ u hu σ hσ => ?_⟩
  have n0 : 0 < n := by omega
  have Q := H m n (by omega) hm hmn _ h1 h2 d e (cast_density n0) (cast_column n0 hde) ρ u (fun i => mem_filter.2 ⟨mem_univ _, hu i⟩) σ hσ
  intro x hx
  rw [relative_eq]
  exact (Q.1 x (lists_mem hx)).2

/-- The relative density tends to one in mean square under the product law. -/
theorem density_square (cgm : DenseEnumeration) (h t : ℕ) {lam η ε : ℝ} (hl : 0 < lam) (hη : 0 < η) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ d e : ℕ, m * d = n * e →
      η ≤ density n d → density n d ≤ 1 - η →
        ∀ (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool), (∀ i, #{j | u i j = true} = d) →
          ∀ σ : Fin t ↪ Fin m, (∀ i j, ρ i ≠ σ j) →
            rowMean n d t (fun x => (relative d e ρ u σ x - 1) ^ 2) ≤ ε := by
  obtain ⟨n₀, H⟩ := DiagonalRows.rel_all cgm h t hl hη hε
  refine ⟨max n₀ 1, fun m n hn hm hmn d e hde h1 h2 ρ u hu σ hσ => ?_⟩
  have n0 : 0 < n := by omega
  have Q := H m n (by omega) hm hmn _ h1 h2 d e (cast_density n0) (cast_column n0 hde) ρ u (fun i => mem_filter.2 ⟨mem_univ _, hu i⟩) σ hσ
  simp only [relative_eq, rowMean_eq]
  exact Q.2

/-- Tests with bounded second moment change in expectation by o(1): uniformly in the h prescribed rows u, a test f of the t rows at the places σ whose second moment is at most K under the product
law of t uniform rows of weight d has mean under the regular law given u within ε of its mean under the product law. The test may
depend on m, n, d, u. There are such tables (the first claim), so that the mean makes sense. -/
theorem test_change (cgm : DenseEnumeration) (h t : ℕ) {lam η K ε : ℝ} (hl : 0 < lam) (hη : 0 < η) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ d e : ℕ, m * d = n * e →
      η ≤ density n d → density n d ≤ 1 - η →
        ∀ (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool), (∀ i, #{j | u i j = true} = d) →
          (∃ H : Fin m → Fin n → Bool, Regular d e H ∧ Given ρ u H) ∧
          ∀ σ : Fin t ↪ Fin m, (∀ i j, ρ i ≠ σ j) → ∀ f : (Fin t → Fin n → Bool) → ℝ,
            rowMean n d t (fun x => f x ^ 2) ≤ K →
              |mean m n d e (Given ρ u) (fun H => f fun i => H (σ i)) - rowMean n d t f| ≤ ε := by
  obtain ⟨n₀, H⟩ := DiagonalRows.change cgm h t hl hη (K := K) hε
  refine ⟨max n₀ 1, fun m n hn hm hmn d e hde h1 h2 ρ u hu => ?_⟩
  have n0 : 0 < n := by omega
  obtain ⟨P, Q⟩ := H m n (by omega) hm hmn _ h1 h2 d e (cast_density n0) (cast_column n0 hde) ρ u
    fun i => mem_filter.2 ⟨mem_univ _, hu i⟩
  obtain ⟨X, hX⟩ := card_pos.1 P
  refine ⟨⟨X, (mem_filter.1 hX).2⟩, fun σ hσ f hf => ?_⟩
  rw [mean_eq, rowMean_eq]
  rw [rowMean_eq] at hf
  exact Q σ hσ f hf

/-- Test 1: for a fixed centered row u of weight d and a uniform row x, ⟨u, x⟩^2/n has mean s^2 n/(n-1) and bounded second moment.
Test 2 ("Three residual rows"): the average of T_ijk - D_ijk over the split of rows i, j is, with I the set where rows 0, 1 differ
and b = |I|, (sum_I x_2^2 - (sum_I x_2)^2)/(b - 1), with bounded second moment and product mean 2 n s^2/(n-1). -/
theorem test_one {η : ℝ} (hη : 0 < η) : ∃ K : ℝ, ∀ n d : ℕ, 2 ≤ n → η ≤ density n d → density n d ≤ 1 - η →
    ∀ u : Fin n → Bool, #{j | u j = true} = d →
      let s := density n d * (1 - density n d)
      let f : (Fin 1 → Fin n → Bool) → ℝ := fun x => (∑ l, ((if u l then 1 else 0) - density n d) * ((if x 0 l then 1 else 0) - density n d)) ^ 2 / n
      rowMean n d 1 f = s ^ 2 * n / (n - 1) ∧ rowMean n d 1 (fun x => f x ^ 2) ≤ K := by
  refine ⟨2304, fun n d hn h1 h2 u hu => ?_⟩
  have dn := le_of_density hη (by omega) h2
  have b := Nat.choose_pos dn
  have b0 : (0 : ℝ) < (n.choose d : ℝ) ^ 1 := by have : (0 : ℝ) < n.choose d := by exact_mod_cast b
                                                 positivity
  simp only [bit_eq, rowMean_eq]
  unfold DiagonalRows.avP
  constructor
  · rw [DiagonalRows.one_mean hn b (cast_density (by omega)) (mem_filter.2 ⟨mem_univ _, hu⟩), mul_div_cancel_left₀ _ b0.ne']
  · rw [div_le_iff₀ b0, mul_comm]
    exact DiagonalRows.one_second (by linarith) (by linarith) hn dn (cast_density (by omega)) u

theorem test_two {η : ℝ} (hη : 0 < η) : ∃ K : ℝ, ∀ n d : ℕ, 2 ≤ n → η ≤ density n d → density n d ≤ 1 - η →
      let s := density n d * (1 - density n d)
      let f : (Fin 3 → Fin n → Bool) → ℝ := fun x =>
        ((∑ l with x 0 l ≠ x 1 l, ((if x 2 l then 1 else 0) - density n d) ^ 2) -
          (∑ l with x 0 l ≠ x 1 l, ((if x 2 l then 1 else 0) - density n d)) ^ 2) / ((#{l | x 0 l ≠ x 1 l} : ℝ) - 1)
      rowMean n d 3 f = 2 * n * s ^ 2 / (n - 1) ∧ rowMean n d 3 (fun x => f x ^ 2) ≤ K := by
  refine ⟨20000, fun n d hn h1 h2 => ?_⟩
  have dn := le_of_density hη (by omega) h2
  have b := Nat.choose_pos dn
  have b0 : (0 : ℝ) < (n.choose d : ℝ) ^ 3 := by have : (0 : ℝ) < n.choose d := by exact_mod_cast b
                                                 positivity
  have M := DiagonalRows.three_mean hn b (cast_density (by omega))
  have S := DiagonalRows.three_second (by linarith) (by linarith) (by omega) dn (cast_density (n := n) (d := d) (by omega))
  simp only [bit_eq, rowMean_eq]
  unfold DiagonalRows.avP
  unfold DiagonalRows.core DiagonalRows.dif at M S
  constructor
  · rw [M, mul_div_cancel_left₀ _ b0.ne']
  · rw [div_le_iff₀ b0, mul_comm]
    exact S

end FiniteMath.Verification.DiagonalDensity
