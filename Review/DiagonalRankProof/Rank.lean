module

public import Review.DiagonalUpperProof.Blocks
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-! # Tables of rank 1/δ -/

set_option autoImplicit false

noncomputable section
namespace DiagonalRank
open Finset Matrix DiagonalUpper
open scoped Nat Classical

/-- Cauchy-Schwarz on the nonzero eigenvalues. -/
lemma trace_sq_le {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    A.trace ^ 2 ≤ A.rank * (A * A).trace := by
  have t2 : (A * A).trace = ∑ i, hA.eigenvalues i ^ 2 := by
    conv_lhs => rw [hA.spectral_theorem, ← map_mul, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
      diagonal_mul_diagonal, trace_diagonal]
    exact sum_congr rfl fun i _ => by simp [pow_two]
  have t1 : A.trace = ∑ i with hA.eigenvalues i ≠ 0, hA.eigenvalues i := by
    rw [sum_filter_ne_zero]
    simpa using hA.trace_eq_sum_eigenvalues
  have r : A.rank = #{i | hA.eigenvalues i ≠ 0} := by rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  rw [t1, t2, r]
  refine (sq_sum_le_card_mul_sum_sq).trans ?_
  gcongr
  · exact filter_subset _ _

variable {m n d e q : ℕ}

/-- The table as a real matrix. -/
def mat (H : Fin m → Fin n → Bool) : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => if H i j then 1 else 0

/-- Common neighbours. -/
def com (H : Fin m → Fin n → Bool) (i j : Fin m) : ℕ := #{l | H i l = true ∧ H j l = true}

lemma mat_mul (H : Fin m → Fin n → Bool) (i j : Fin m) : (mat H * (mat H)ᵀ) i j = com H i j := by
  rw [Matrix.mul_apply]
  unfold com mat
  rw [card_filter]
  push_cast
  apply sum_congr rfl; intro l _
  simp only [transpose_apply, of_apply]
  cases H i l <;> cases H j l <;> simp

variable {H : Fin m → Fin n → Bool}

lemma rowB (h : Bireg d e fun i j => H i j = true) (i : Fin m) : #{j | H i j = true} = d := by
  rw [← h.row i]; congr!

lemma colB (h : Bireg d e fun i j => H i j = true) (j : Fin n) : #{i | H i j = true} = e := by
  rw [← h.col j]; congr!

lemma com_row (h : Bireg d e fun i j => H i j = true) (i : Fin m) : ∑ j, com H i j = d * e := by
  unfold com
  have : ∀ j, #{l | H i l = true ∧ H j l = true} = ∑ l with H i l = true, if H j l = true then 1 else 0 := by
    intro j; rw [← card_filter, filter_filter]
  rw [sum_congr rfl fun j _ => this j, sum_comm]
  rw [sum_congr rfl (g := fun _ => e)]
  · rw [sum_const, rowB h i, smul_eq_mul]
  · intro l _; rw [← card_filter, colB h l]

lemma com_self (h : Bireg d e fun i j => H i j = true) (i : Fin m) : com H i i = d := by
  unfold com; simp only [and_self]; exact rowB h i

lemma com_le (h : Bireg d e fun i j => H i j = true) (i j : Fin m) : com H i j ≤ d := by
  rw [← rowB h i]; exact card_le_card fun l hl => by simp only [mem_filter, mem_univ, true_and] at hl ⊢; exact hl.1

lemma main_le (h : Bireg d e fun i j => H i j = true) :
    ((m : ℝ) * d) ^ 2 ≤ (mat H).rank * ∑ i, ∑ j, (com H i j : ℝ) ^ 2 := by
  have herm : (mat H * (mat H)ᵀ).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
  have a := trace_sq_le herm
  rw [rank_self_mul_transpose] at a
  have t1 : (mat H * (mat H)ᵀ).trace = m * d := by
    have : ∀ i, (mat H * (mat H)ᵀ).diag i = d := fun i => by rw [diag_apply, mat_mul, com_self h]
    unfold trace; rw [sum_congr rfl fun i _ => this i]; simp
  have t2 : (mat H * (mat H)ᵀ * (mat H * (mat H)ᵀ)).trace = ∑ i, ∑ j, (com H i j : ℝ) ^ 2 := by
    unfold trace
    apply sum_congr rfl; intro i _
    rw [diag_apply, Matrix.mul_apply]
    apply sum_congr rfl; intro j _
    rw [mat_mul, mat_mul, pow_two]
    congr 2
    unfold com; simp only [and_comm]
  rwa [t1, t2] at a

theorem blocks_of_rank (h : Bireg d e fun i j => H i j = true) (hm : 1 ≤ m) (hd : 1 ≤ d) (he : 1 ≤ e) (hq : q * d = n)
    (r : (mat H).rank = q) : Blocks d e fun i j => H i j = true := by
  have c := h.count
  simp only [Fintype.card_fin] at c
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have me : (m : ℝ) = q * e := by
    have : m * d = (q * e) * d := by rw [c, ← hq]; ring
    exact_mod_cast Nat.eq_of_mul_eq_mul_right hd this
  have q0 : (0 : ℝ) < q := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    rw [me] at this; exact pos_of_mul_pos_left this (by positivity)
  have a := main_le h
  rw [r] at a
  -- the upper bound for the squares
  have pt : ∀ i ∈ (univ : Finset (Fin m)), ∑ j, (com H i j : ℝ) ^ 2 ≤ ∑ j, (d : ℝ) * com H i j := fun i _ => sum_le_sum fun j _ => by
    have : (com H i j : ℝ) ≤ d := by exact_mod_cast com_le h i j
    rw [pow_two]; gcongr
  have tot : ∑ i, ∑ j, (d : ℝ) * com H i j = m * (d * (d * e)) := by
    have : ∀ i, ∑ j, (d : ℝ) * com H i j = d * (d * e) := by
      intro i; rw [← mul_sum]; congr 1; exact_mod_cast com_row h i
    rw [sum_congr rfl fun i _ => this i]; simp
  have b : ∑ i, ∑ j, (d : ℝ) * com H i j ≤ ∑ i, ∑ j, (com H i j : ℝ) ^ 2 := by
    rw [tot]
    apply le_of_mul_le_mul_left _ q0
    refine le_trans (le_of_eq ?_) a
    rw [me]; ring
  have eq1 := (sum_eq_sum_iff_of_le pt).1 (le_antisymm (sum_le_sum pt) b)
  have cc : ∀ i j, com H i j = 0 ∨ com H i j = d := by
    intro i j
    have := (sum_eq_sum_iff_of_le (fun j _ => by
      have : (com H i j : ℝ) ≤ d := by exact_mod_cast com_le h i j
      rw [pow_two]; gcongr)).1 (eq1 i (mem_univ i)) j (mem_univ j)
    have k : (com H i j : ℝ) * (com H i j - d) = 0 := by linear_combination this
    rcases mul_eq_zero.1 k with k | k
    · left; exact_mod_cast k
    · right; have : (com H i j : ℝ) = d := by linarith
      exact_mod_cast this
  apply blocks_of_same h hd he
  intro i j x hi hj y hy
  rcases cc i j with k | k
  · unfold com at k
    rw [card_eq_zero] at k
    have : x ∈ univ.filter fun l => H i l = true ∧ H j l = true := mem_filter.2 ⟨mem_univ _, hi, hj⟩
    rw [k] at this; exact absurd this (notMem_empty _)
  · have sub : (univ.filter fun l => H i l = true ∧ H j l = true) ⊆ univ.filter fun l => H i l = true := by
      intro l hl; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hl).2.1⟩
    have := eq_of_subset_of_card_le sub (by rw [rowB h i]; exact k.symm.le)
    have y1 : y ∈ univ.filter fun l => H i l = true ∧ H j l = true := by rw [this]; exact mem_filter.2 ⟨mem_univ _, hy⟩
    exact (mem_filter.1 y1).2.2

theorem rank_of_blocks (h : Bireg d e fun i j => H i j = true) (hm : 1 ≤ m) (hd : 1 ≤ d) (he : 1 ≤ e) (hq : q * d = n)
    (b : Blocks d e fun i j => H i j = true) : (mat H).rank = q := by
  have c := h.count
  simp only [Fintype.card_fin] at c
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have me : (m : ℝ) = q * e := by
    have : m * d = (q * e) * d := by rw [c, ← hq]; ring
    exact_mod_cast Nat.eq_of_mul_eq_mul_right hd this
  obtain ⟨q', ρ, κ, h1, h2, h3⟩ := b
  have w := blocks_width h2
  rw [Fintype.card_fin, ← hq] at w
  obtain rfl : q = q' := Nat.eq_of_mul_eq_mul_right hd w
  apply le_antisymm
  · have f : mat H = (Matrix.of fun (i : Fin m) (b : Fin q) => if ρ i = b then (1 : ℝ) else 0) *
        (Matrix.of fun (b : Fin q) (j : Fin n) => if b = κ j then (1 : ℝ) else 0) := by
      ext i j
      rw [Matrix.mul_apply]
      unfold mat
      simp only [of_apply]
      rw [sum_eq_single (ρ i)]
      · simp only [if_true, one_mul]
        by_cases k : ρ i = κ j
        · simp [k, (h3 i j).2 k]
        · have : ¬ H i j = true := fun l => k ((h3 i j).1 l)
          simp [k, this]
      · intro b _ hb; simp [Ne.symm hb]
      · intro k; exact absurd (mem_univ _) k
    rw [f]
    exact (rank_mul_le_left _ _).trans (rank_le_width _)
  · have a := main_le h
    have sq : ∑ i, ∑ j, (com H i j : ℝ) ^ 2 = m * (d * (d * e)) := by
      have : ∀ i j, (com H i j : ℝ) ^ 2 = d * com H i j := by
        intro i j
        by_cases k : ρ i = ρ j
        · have : com H i j = d := by
            rw [← rowB h i]; unfold com; congr 1; ext l
            simp only [mem_filter, mem_univ, true_and]
            exact ⟨fun x => x.1, fun x => ⟨x, (h3 j l).2 (k ▸ (h3 i l).1 x)⟩⟩
          rw [this]; ring
        · have : com H i j = 0 := by
            unfold com
            rw [card_eq_zero, filter_eq_empty_iff]
            intro l _ x
            exact k (((h3 i l).1 x.1).trans ((h3 j l).1 x.2).symm)
          rw [this]; simp
      have s : ∀ i, ∑ j, (d : ℝ) * com H i j = d * (d * e) := by
        intro i; rw [← mul_sum]; congr 1; exact_mod_cast com_row h i
      simp only [this]
      rw [sum_congr rfl fun i _ => s i]; simp
    rw [sq] at a
    have m0 : (0 : ℝ) < m := by exact_mod_cast hm
    have e0 : (0 : ℝ) < e := by exact_mod_cast he
    have k : (q : ℝ) * (m * (d * (d * e))) ≤ (mat H).rank * (m * (d * (d * e))) := by
      refine le_trans (le_of_eq ?_) a
      rw [me]; ring
    exact_mod_cast le_of_mul_le_mul_right k (by positivity)

end DiagonalRank
