module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Review.DiagonalRowsProof.Mean
public import Review.DiagonalRowsProof.Displays

@[expose] public section

/-! # The fourth moment of a regular table with a bounded number of prescribed rows

Companion to Paper 8 (Forbidding loops in a dense regular digraph), the steps "A bounded number of rows", "Three residual rows" and
"Summing" in the proof of Lemma 6.1. A regular table is a binary m x n matrix with d = δn ones in every row and e = δm ones in every
column, with λn ≤ m ≤ n and η ≤ δ ≤ 1 - η. The rows at h places ρ are prescribed, U_i are their centered versions, X consists of the
other centered rows and M_0 = m - h. An error o(·), uniform in the prescribed rows, is written with ε and a cutoff for n that depends
on h, λ, η, ε only. The theorem of Canfield, Greenhill and McKay on the number of dense binary tables with given line sums is a
hypothesis, `DenseEnumeration`. -/

noncomputable section
namespace FiniteMath.Verification.DiagonalConditional
open Finset Matrix
open scoped Classical

/-- All row sums are d and all column sums are e. -/
def Regular {m n : ℕ} (d e : ℕ) (H : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | H i j = true} = d) ∧ ∀ j, #{i | H i j = true} = e

/-- The density δ. -/
def density (n d : ℕ) : ℝ := (d : ℝ) / n

/-- s = δ(1 - δ). -/
def var (n d : ℕ) : ℝ := density n d * (1 - density n d)

/-- The conditional expectation of X given E, for a uniform regular table. -/
def mean (m n d e : ℕ) (E : (Fin m → Fin n → Bool) → Prop) (X : (Fin m → Fin n → Bool) → ℝ) : ℝ :=
  (∑ H : Fin m → Fin n → Bool with Regular d e H ∧ E H, X H) / #{H : Fin m → Fin n → Bool | Regular d e H ∧ E H}

/-- The rows at the places ρ are the rows u. -/
def Given {m n h : ℕ} (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool) (H : Fin m → Fin n → Bool) : Prop :=
  ∀ i, H (ρ i) = u i

/-- The centered row u - δ. -/
def centered {n : ℕ} (d : ℕ) (u : Fin n → Bool) (j : Fin n) : ℝ := (if u j then 1 else 0) - density n d

/-- W = H - δJ. -/
def W {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i => centered d (H i)

/-- Y = tr (W W^t)^2. -/
def Y {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : ℝ := ((W d H * (W d H)ᵀ) ^ 2).trace

/-- X: the centered rows at the places without a prescribed row. -/
def residual {m n h : ℕ} (d : ℕ) (ρ : Fin h ↪ Fin m) (H : Fin m → Fin n → Bool) : Matrix {i : Fin m // ∀ q, ρ q ≠ i} (Fin n) ℝ :=
  (W d H).submatrix Subtype.val id

/-- Y_X = tr (X X^t)^2. -/
def Y_X {m n h : ℕ} (d : ℕ) (ρ : Fin h ↪ Fin m) (H : Fin m → Fin n → Bool) : ℝ :=
  ((residual d ρ H * (residual d ρ H)ᵀ) ^ 2).trace

/-- r = X^t 1: the column totals of X. -/
def total {m n h : ℕ} (d : ℕ) (ρ : Fin h ↪ Fin m) (H : Fin m → Fin n → Bool) (l : Fin n) : ℝ := ∑ i, residual d ρ H i l

/-- Y_0(M), with s_0 = 1 - 2s. -/
def Y₀ (M n d : ℕ) : ℝ :=
  let s := var n d
  let s₀ := 1 - 2 * s
  ((M : ℝ) ^ 2 * n ^ 2 * s ^ 2 + M ^ 2 * n * s * (M * s - s₀)) / (M - 1)

/-- T_ijk = (A_ik - A_jk)^2 for A = W W^t. -/
def tripleT {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) (i j k : Fin m) : ℝ :=
  ((W d H * (W d H)ᵀ) i k - (W d H * (W d H)ᵀ) j k) ^ 2

/-- D_ijk is the sum of W_kl^2 over the columns l where rows i and j differ. -/
def tripleD {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) (i j k : Fin m) : ℝ := ∑ l with H i l ≠ H j l, W d H k l ^ 2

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


lemma centered_eq {n : ℕ} (d : ℕ) (u : Fin n → Bool) (l : Fin n) : centered d u l = MarginMatch.bit (density n d) (u l) := bit_eq _ _

lemma gram_eq {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) (i j : Fin m) :
    (W d H * (W d H)ᵀ) i j = MarginMatch.lap (density n d) (H i) (H j) := by
  rw [Matrix.mul_apply]; unfold MarginMatch.lap
  exact sum_congr rfl fun l _ => by rw [Matrix.transpose_apply]; simp only [W, Matrix.of_apply, centered_eq]

lemma trace_sq {κ : Type} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℝ) : (A ^ 2).trace = ∑ i, ∑ j, A i j * A j i := by
  simp [pow_two, Matrix.trace, Matrix.mul_apply]

lemma Y_eq {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : Y d H = DiagonalRows.YY (density n d) H := by
  unfold Y DiagonalRows.YY
  rw [trace_sq]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [gram_eq, gram_eq, MarginMatch.lap_comm _ (H j), sq]

lemma YX_eq {m n h : ℕ} (d : ℕ) (ρ : Fin h ↪ Fin m) (H : Fin m → Fin n → Bool) :
    Y_X d ρ H = DiagonalRows.YX (density n d) ρ H := by
  unfold Y_X DiagonalRows.YX DiagonalRows.resid
  have g : ∀ i j, (residual d ρ H * (residual d ρ H)ᵀ) i j = MarginMatch.lap (density n d) (H i) (H j) := by
    intro i j; rw [← gram_eq]; rfl
  rw [trace_sq]
  simp only [g]
  rw [sum_subtype (p := fun i : Fin m => ∀ q, ρ q ≠ i) _ (by simp)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_subtype (p := fun i : Fin m => ∀ q, ρ q ≠ i) _ (by simp)]
  refine sum_congr rfl fun j _ => ?_
  rw [MarginMatch.lap_comm _ (H j), sq]

lemma tdiff_eq {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) (i j k : Fin m) :
    tripleT d H i j k - tripleD d H i j k = DiagonalRows.tdiff (density n d) H i j k := by
  unfold tripleT tripleD DiagonalRows.tdiff DiagonalRows.dif
  rw [gram_eq, gram_eq]
  congr 1
  exact sum_congr rfl fun l _ => by simp only [W, Matrix.of_apply, centered_eq]

lemma resid_mem {m h : ℕ} {ρ : Fin h ↪ Fin m} {k : Fin m} (hk : ∀ q, ρ q ≠ k) : k ∈ DiagonalRows.resid ρ :=
  mem_filter.2 ⟨mem_univ _, hk⟩

lemma card_res {m h : ℕ} (ρ : Fin h ↪ Fin m) : Fintype.card {i : Fin m // ∀ q, ρ q ≠ i} = m - h := by
  have hh : h ≤ m := by simpa using Fintype.card_le_of_embedding ρ
  have := DiagonalRows.card_resid ρ
  rw [← Nat.cast_sub hh] at this
  rw [Fintype.card_subtype]
  exact_mod_cast this

lemma res_bit {m n h : ℕ} (d : ℕ) (ρ : Fin h ↪ Fin m) (H : Fin m → Fin n → Bool) (i : {i : Fin m // ∀ q, ρ q ≠ i}) (l : Fin n) :
    residual d ρ H i l = MarginMatch.bit (density n d) (H i l) := centered_eq d (H i) l

lemma gr_eq {m n h : ℕ} (d : ℕ) (ρ : Fin h ↪ Fin m) (H : Fin m → Fin n → Bool) (i j : {i : Fin m // ∀ q, ρ q ≠ i}) :
    DiagonalRows.gr (residual d ρ H) i j = MarginMatch.lap (density n d) (H i) (H j) := by
  unfold DiagonalRows.gr; simp only [res_bit]; rfl

/-- The sum of T_ijk over the triples of residual rows, i < j and k different from both:
(M_0 - 1) Y_X - M_0^2 n^2 s^2 - |X r|^2 + 2 n s |r|^2. -/
theorem sum_T {m n d e h : ℕ} (hn : 1 ≤ n) (ρ : Fin h ↪ Fin m) (H : Fin m → Fin n → Bool) (hH : Regular d e H) :
    ∑ i : {i : Fin m // ∀ q, ρ q ≠ i}, ∑ j with i < j, ∑ k with k ≠ i ∧ k ≠ j, tripleT d H i j k =
      (((m - h : ℕ) : ℝ) - 1) * Y_X d ρ H - ((m - h : ℕ) : ℝ) ^ 2 * n ^ 2 * var n d ^ 2 -
        ∑ k, (residual d ρ H *ᵥ total d ρ H) k ^ 2 + 2 * n * var n d * ∑ l, total d ρ H l ^ 2 := by
  have K := DiagonalRows.sum_T (residual d ρ H) (N := n * var n d) fun k => by
    rw [gr_eq]
    exact MarginMatch.lap_self (cast_density hn) (mem_filter.2 ⟨mem_univ _, hH.1 k⟩)
  rw [card_res] at K
  have a1 : ∀ i j k : {i : Fin m // ∀ q, ρ q ≠ i}, tripleT d H i j k =
      (DiagonalRows.gr (residual d ρ H) i k - DiagonalRows.gr (residual d ρ H) j k) ^ 2 := by
    intro i j k; unfold tripleT; rw [gram_eq, gram_eq, gr_eq, gr_eq]
  have a2 : Y_X d ρ H = ∑ i, ∑ k, DiagonalRows.gr (residual d ρ H) i k ^ 2 := by
    unfold Y_X; rw [trace_sq]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have g : ∀ i j, (residual d ρ H * (residual d ρ H)ᵀ) i j = DiagonalRows.gr (residual d ρ H) i j := by
      intro i j; rw [Matrix.mul_apply]; rfl
    rw [g, g, gr_eq, gr_eq, MarginMatch.lap_comm _ (H j), sq]
  have a3 : ∀ k, (residual d ρ H *ᵥ total d ρ H) k = ∑ i, DiagonalRows.gr (residual d ρ H) i k := by
    intro k
    unfold DiagonalRows.gr Matrix.mulVec dotProduct total
    rw [sum_comm]
    exact sum_congr rfl fun l _ => by rw [mul_sum]; exact sum_congr rfl fun i _ => mul_comm _ _
  refine Eq.trans ?_ (K.trans ?_)
  · refine sum_congr rfl fun i _ => sum_congr (by ext j; simp) fun j _ => sum_congr (by ext k; simp) fun k _ => a1 i j k
  · rw [a2]; simp only [a3]; unfold total; ring

/-- The sum of D_ijk over the same triples: sum_l (δ M_0 + r_l)((1 - δ) M_0 - r_l)(M_0 s + (1 - 2δ) r_l - s_0). -/
theorem sum_D {m n h : ℕ} (d : ℕ) (ρ : Fin h ↪ Fin m) (H : Fin m → Fin n → Bool) :
    ∑ i : {i : Fin m // ∀ q, ρ q ≠ i}, ∑ j with i < j, ∑ k with k ≠ i ∧ k ≠ j, tripleD d H i j k =
      ∑ l, (density n d * (m - h : ℕ) + total d ρ H l) * ((1 - density n d) * (m - h : ℕ) - total d ρ H l) *
        ((m - h : ℕ) * var n d + (1 - 2 * density n d) * total d ρ H l - (1 - 2 * var n d)) := by
  have K := DiagonalRows.sum_D (residual d ρ H) (p := density n d)
    (fun k l => by rw [res_bit]; unfold MarginMatch.bit; cases H k l <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> push_cast <;> ring)
    (fun i j l => by
      rw [res_bit, res_bit]; unfold MarginMatch.bit
      cases H i l <;> cases H j l <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> push_cast <;> ring)
  rw [card_res] at K
  have a1 : ∀ i j k : {i : Fin m // ∀ q, ρ q ≠ i}, tripleD d H i j k =
      ∑ l, (residual d ρ H i l - residual d ρ H j l) ^ 2 * residual d ρ H k l ^ 2 := by
    intro i j k
    unfold tripleD
    rw [sum_filter]
    refine sum_congr rfl fun l _ => ?_
    have : W d H k l = residual d ρ H k l := rfl
    simp only [this, res_bit]
    unfold MarginMatch.bit
    cases H i l <;> cases H j l <;> simp <;> ring
  refine Eq.trans ?_ (K.trans ?_)
  · refine sum_congr rfl fun i _ => sum_congr (by ext j; simp) fun j _ => sum_congr (by ext k; simp) fun k _ => a1 i j k
  · rfl

/-- There are tables with the prescribed rows, for all large n, so that the conditional means below make sense. -/
theorem completions (cgm : DenseEnumeration) (h : ℕ) {lam η : ℝ} (hl : 0 < lam) (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ d e : ℕ, m * d = n * e →
      η ≤ density n d → density n d ≤ 1 - η →
        ∀ (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool), (∀ i, #{j | u i j = true} = d) →
          ∃ H : Fin m → Fin n → Bool, Regular d e H ∧ Given ρ u H := by
  obtain ⟨n₀, H⟩ := DiagonalRows.tests cgm h hl hη one_pos
  refine ⟨max n₀ 1, fun m n hn hm hmn d e hde h1 h2 ρ u hu => ?_⟩
  have n0 : 0 < n := by omega
  obtain ⟨X, hX⟩ := card_pos.1 (H m n (by omega) hm hmn _ h1 h2 d e (cast_density n0) (cast_column n0 hde) ρ u (fun i => mem_filter.2 ⟨mem_univ _, hu i⟩)).1
  exact ⟨X, (mem_filter.1 hX).2⟩

/-- E_U ⟨U_i, X_j⟩^2 = n s^2 + o(n) for every residual row j. -/
theorem inner_products (cgm : DenseEnumeration) (h : ℕ) {lam η ε : ℝ} (hl : 0 < lam) (hη : 0 < η) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ d e : ℕ, m * d = n * e →
      η ≤ density n d → density n d ≤ 1 - η →
        ∀ (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool), (∀ i, #{j | u i j = true} = d) →
          ∀ i, ∀ j, (∀ q, ρ q ≠ j) →
            |mean m n d e (Given ρ u) (fun H => (∑ l, centered d (u i) l * centered d (H j) l) ^ 2) - n * var n d ^ 2| ≤ ε * n := by
  obtain ⟨n₀, H⟩ := DiagonalRows.tests cgm h hl hη hε
  refine ⟨max n₀ 1, fun m n hn hm hmn d e hde h1 h2 ρ u hu => ?_⟩
  have n0 : 0 < n := by omega
  intro i j hj
  simp only [centered_eq, mean_eq]
  exact (H m n (by omega) hm hmn _ h1 h2 d e (cast_density n0) (cast_column n0 hde) ρ u (fun i => mem_filter.2 ⟨mem_univ _, hu i⟩)).2.2 i j (resid_mem hj)

/-- E_U (T_ijk - D_ijk) = 2 n s^2 / (n - 1) + o(1) for three different residual rows. -/
theorem three_rows (cgm : DenseEnumeration) (h : ℕ) {lam η ε : ℝ} (hl : 0 < lam) (hη : 0 < η) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ d e : ℕ, m * d = n * e →
      η ≤ density n d → density n d ≤ 1 - η →
        ∀ (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool), (∀ i, #{j | u i j = true} = d) →
          ∀ i j k, (∀ q, ρ q ≠ i) → (∀ q, ρ q ≠ j) → (∀ q, ρ q ≠ k) → i ≠ j → i ≠ k → j ≠ k →
            |mean m n d e (Given ρ u) (fun H => tripleT d H i j k - tripleD d H i j k) - 2 * n * var n d ^ 2 / (n - 1)| ≤ ε := by
  obtain ⟨n₀, H⟩ := DiagonalRows.tests cgm h hl hη hε
  refine ⟨max n₀ 1, fun m n hn hm hmn d e hde h1 h2 ρ u hu => ?_⟩
  have n0 : 0 < n := by omega
  intro i j k hi hj hk ij ik jk
  simp only [tdiff_eq, mean_eq]
  exact (H m n (by omega) hm hmn _ h1 h2 d e (cast_density n0) (cast_column n0 hde) ρ u (fun i => mem_filter.2 ⟨mem_univ _, hu i⟩)).2.1 i (resid_mem hi) j (resid_mem hj) k (resid_mem hk) ij ik.symm jk.symm

/-- E_U Y_X = Y_0(M_0) + M_0^2 s^2 + o(n^2). -/
theorem residual_fourth (cgm : DenseEnumeration) (h : ℕ) {lam η ε : ℝ} (hl : 0 < lam) (hη : 0 < η) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ d e : ℕ, m * d = n * e →
      η ≤ density n d → density n d ≤ 1 - η →
        ∀ (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool), (∀ i, #{j | u i j = true} = d) →
          |mean m n d e (Given ρ u) (Y_X d ρ) - (Y₀ (m - h) n d + ((m - h : ℕ) : ℝ) ^ 2 * var n d ^ 2)| ≤ ε * n ^ 2 := by
  obtain ⟨n₁, H⟩ := DiagonalRows.mean_YX cgm h hl hη (half_pos hε)
  obtain ⟨n₂, h3⟩ := exists_nat_ge ((2 * h + 4) / lam)
  obtain ⟨n₃, h4⟩ := exists_nat_ge (3 / (lam / 2) / (ε / 2))
  refine ⟨max n₁ (max n₂ (max n₃ 1)), fun m n hn hm hmn d e hde h1 h2 ρ u hu => ?_⟩
  have n0 : 0 < n := by omega
  obtain ⟨-, Q⟩ := H m n (by omega) hm hmn _ h1 h2 d e (cast_density n0) (cast_column n0 hde) ρ u (fun i => mem_filter.2 ⟨mem_univ _, hu i⟩)
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  have hh : h ≤ m := by simpa using Fintype.card_le_of_embedding ρ
  have cM : ((m - h : ℕ) : ℝ) = m - h := by rw [Nat.cast_sub hh]
  have mn : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have big : 2 * (h : ℝ) + 4 ≤ lam * n := by
    rw [div_le_iff₀ hl] at h3
    have : (n₂ : ℝ) ≤ n := by exact_mod_cast (by omega : n₂ ≤ n)
    nlinarith
  have N := DiagonalRows.Phi_near (M := (m : ℝ) - h) (n := n) (s := var n d) (g := lam / 2) (by linarith) (by linarith) (by positivity)
    (by linarith) (by unfold var; exact mul_nonneg (by linarith) (by linarith)) (by unfold var; nlinarith [sq_nonneg (density n d - 1 / 2)])
  have c2 : 3 / (lam / 2) * n ≤ ε / 2 * n ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at h4
    have : (n₃ : ℝ) ≤ n := by exact_mod_cast (by omega : n₃ ≤ n)
    have t : 3 / (lam / 2) ≤ ε / 2 * n := h4.trans (by rw [mul_comm]; gcongr)
    calc _ ≤ (ε / 2 * n) * n := mul_le_mul_of_nonneg_right t n1.le
      _ = _ := by ring
  have e1 : mean m n d e (Given ρ u) (Y_X d ρ) = DiagonalRows.avU d e ρ u (DiagonalRows.YX (density n d) ρ) := by
    rw [mean_eq]; congr 1; funext H; exact YX_eq d ρ H
  rw [e1]
  unfold Y₀
  simp only [cM]
  change |_ - DiagonalRows.Phi _ _ (var n d)| ≤ _ at Q
  rw [abs_le] at Q N ⊢
  constructor <;> linarith [Q.1, Q.2, N.1, N.2]

/-- E_U Y - E Y = sum_(i ≠ j) ⟨U_i, U_j⟩^2 + o(n^2). -/
theorem fourth_change (cgm : DenseEnumeration) (h : ℕ) {lam η ε : ℝ} (hl : 0 < lam) (hη : 0 < η) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ d e : ℕ, m * d = n * e →
      η ≤ density n d → density n d ≤ 1 - η →
        ∀ (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool), (∀ i, #{j | u i j = true} = d) →
          |mean m n d e (Given ρ u) (Y d) - mean m n d e (fun _ => True) (Y d) -
            ∑ i, ∑ j with j ≠ i, (∑ l, centered d (u i) l * centered d (u j) l) ^ 2| ≤ ε * n ^ 2 := by
  obtain ⟨n₁, H⟩ := DiagonalRows.mean_YY cgm h hl hη (half_pos hε)
  obtain ⟨n₂, H0⟩ := DiagonalRows.mean_YY cgm 0 hl hη (half_pos hε)
  refine ⟨max n₁ (max n₂ 1), fun m n hn hm hmn d e hde h1 h2 ρ u hu => ?_⟩
  have n0 : 0 < n := by omega
  obtain ⟨-, Q⟩ := H m n (by omega) hm hmn _ h1 h2 d e (cast_density n0) (cast_column n0 hde) ρ u (fun i => mem_filter.2 ⟨mem_univ _, hu i⟩)
  obtain ⟨-, Q0⟩ := H0 m n (by omega) hm hmn _ h1 h2 d e (cast_density n0) (cast_column n0 hde) ⟨Fin.elim0, fun x => x.elim0⟩ Fin.elim0 (fun i => i.elim0)
  have e1 : mean m n d e (Given ρ u) (Y d) = DiagonalRows.avU d e ρ u (DiagonalRows.YY (density n d)) := by
    rw [mean_eq]; congr 1; funext H; exact Y_eq d H
  have e2 : mean m n d e (fun _ => True) (Y d) =
      DiagonalRows.avU d e (⟨Fin.elim0, fun x => x.elim0⟩ : Fin 0 ↪ Fin m) (Fin.elim0 : Fin 0 → Fin n → Bool) (DiagonalRows.YY (density n d)) := by
    rw [← mean_eq]
    have : (fun _ : Fin m → Fin n → Bool => True) = Given (⟨Fin.elim0, fun x => x.elim0⟩ : Fin 0 ↪ Fin m) Fin.elim0 := by
      funext H; simp [Given]
    rw [this]; congr 1; funext H; exact Y_eq d H
  have z : ∑ i : Fin 0, ∑ j with j ≠ i, MarginMatch.lap (density n d) ((Fin.elim0 : Fin 0 → Fin n → Bool) i) ((Fin.elim0 : Fin 0 → Fin n → Bool) j) ^ 2 = 0 := by simp
  rw [z] at Q0
  have e3 : ∑ i, ∑ j with j ≠ i, (∑ l, centered d (u i) l * centered d (u j) l) ^ 2 =
      ∑ i, ∑ j with j ≠ i, MarginMatch.lap (density n d) (u i) (u j) ^ 2 := by simp only [centered_eq]; rfl
  rw [e1, e2, e3]
  rw [abs_le] at Q Q0 ⊢
  constructor <;> linarith [Q.1, Q.2, Q0.1, Q0.2]

end FiniteMath.Verification.DiagonalConditional
