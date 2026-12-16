module

public import FiniteMath.Corank.Normalize

@[expose] public section

/-!
# An elementary lower bound for the corank tail

Forcing the first k binary rows to vanish leaves all other entries free.
The dimension shift gives the exponent n*k for a sign matrix of order n+1.
The upper bound is a separate problem.
-/

noncomputable section
namespace SignRank
open Matrix
variable {n k m : ℕ} {K : Type*} [Field K]

private def pad (A : Fin m → Fin (k + m) → Bool) : Square (k + m) :=
  Fin.append (fun _ : Fin k => fun _ => false) A

private theorem rank_pad (K : Type*) [Field K] (A : Fin m → Fin (k + m) → Bool) :
    (bits K (pad A)).rank ≤ m := by
  let L : Matrix (Fin (k + m)) (Fin m) K :=
    Matrix.of (Fin.append (fun _ : Fin k => fun _ => 0) (fun i j => if i = j then 1 else 0))
  let R : Matrix (Fin m) (Fin (k + m)) K := Matrix.of fun i j => if A i j then 1 else 0
  have he : bits K (pad A) = L * R := by
    ext i j
    cases i using Fin.addCases with
    | left i => simp [pad, bits, L, Matrix.mul_apply]
    | right i =>
      simp only [L, Matrix.mul_apply, Matrix.of_apply, Fin.append_right, ite_mul,
        one_mul, zero_mul, Fintype.sum_ite_eq]
      simp [bits, pad, R]
  rw [he]
  exact (rank_mul_le_left L R).trans (rank_le_width L)

/-- There are at least as many low-rank squares as arbitrary arrays on the remaining rows. -/
theorem binary_count_lower (K : Type*) [Field K] (n k : ℕ) (hk : k ≤ n) :
    2 ^ (n * (n - k)) ≤ Nat.card {A : Square n // k ≤ n - (bits K A).rank} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  let f : (Fin m → Fin (k + m) → Bool) →
      {A : Square (k + m) // k ≤ k + m - (bits K A).rank} :=
    fun A => ⟨pad A, by have := rank_pad K A; omega⟩
  have hi : Function.Injective f := by
    intro A B h
    funext i j
    have he : pad A = pad B := congrArg Subtype.val h
    simpa [pad] using congrFun (congrFun he (Fin.natAdd k i)) j
  have hc := Nat.card_le_card_of_injective f hi
  simpa only [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, ← pow_mul, Nat.add_sub_cancel_left] using hc

theorem binary_tail_lower (K : Type*) [Field K] (n k : ℕ) (hk : k ≤ n) :
    (1 : ℚ) / 2 ^ (n * k) ≤ proportion (fun A : Square n => k ≤ n - (bits K A).rank) := by
  have hs : Nat.card (Square n) = 2 ^ (n * n) := by
    simp only [Square, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool, ← pow_mul]
  unfold proportion
  rw [hs, Nat.cast_pow, Nat.cast_ofNat, div_le_div_iff₀ (pow_pos zero_lt_two _)
    (pow_pos zero_lt_two _), one_mul]
  have h : (2 : ℚ) ^ (n * (n - k)) ≤
      (Nat.card {A : Square n // k ≤ n - (bits K A).rank} : ℚ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℚ)).mpr (binary_count_lower K n k hk)
  apply le_trans _ (mul_le_mul_of_nonneg_right h (pow_nonneg zero_lt_two.le _))
  rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hk]

theorem sign_tail_lower (h2 : (2 : K) ≠ 0) (n k : ℕ) (hk : k ≤ n) :
    (1 : ℚ) / 2 ^ (n * k) ≤
      proportion (fun A : Square (n + 1) => k ≤ n + 1 - (signs K A).rank) := by
  rw [corank_law h2 n (fun c => k ≤ c)]
  exact binary_tail_lower K n k hk

/-- The only binary matrix of rank zero is the zero matrix. -/
theorem bits_rank_zero_iff (K : Type*) [Field K] (A : Square n) :
    (bits K A).rank = 0 ↔ A = (fun _ _ => false) := by
  constructor
  · intro h
    rw [← finrank_span_range_col, Submodule.finrank_eq_zero, Submodule.span_eq_bot] at h
    funext i j
    have hij := congrFun (h _ (Set.mem_range_self j)) i
    cases ha : A i j with
    | false => rfl
    | true => simp [bits, col_apply, ha] at hij
  · intro h
    have he : bits K A = 0 := by ext i j; simp [bits, h]
    rw [he, Matrix.rank_zero]

/-- At maximal corank the lower bound is attained. -/
theorem sign_tail_maximal (h2 : (2 : K) ≠ 0) (n : ℕ) :
    proportion (fun A : Square (n + 1) => n ≤ n + 1 - (signs K A).rank) =
      (1 : ℚ) / 2 ^ (n * n) := by
  rw [corank_law h2 n (fun c => n ≤ c)]
  have he (A : Square n) : n ≤ n - (bits K A).rank ↔ A = (fun _ _ => false) := by
    rw [← bits_rank_zero_iff K]
    have := rank_le_width (bits K A)
    omega
  unfold proportion
  simp [he, ← pow_mul]


end SignRank
