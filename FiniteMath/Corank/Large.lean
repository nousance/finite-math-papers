module

public import FiniteMath.Corank.Scalar
public import FiniteMath.Corank.Restrict
public import FiniteMath.Corank.Bilinear
public import FiniteMath.Corank.Corner
public import FiniteMath.Corank.Sparse

@[expose] public section

/-!
# Uniform lower tail of the rank of a fair binary square

The same scalar moment estimate applies simultaneously at all pivot dimensions.
The constants below retain the loss from the two applications of Jensen.
The final estimate `uniform_tail` is unconditional over any characteristic-zero
field. Its additive ε n² error is uniform in k and gives the sharp leading
exponent for coranks proportional to the dimension.
-/

noncomputable section
namespace Large
open Finset BinaryBilinear
open scoped BigOperators

variable {q k : ℕ} [Fact q.Prime] {α γ η : ℝ}
variable {ψ : AddChar (ZMod q) ℂ}

/-- The one-dimensional scalar estimate implies the incidence hypothesis of
the counting theorem, with the same k for every t. -/
theorem incidence_of_scalar (hψ : ψ ≠ 0) (hk : 0 < k)
    (H : BinaryCube.ScalarBound ψ k (1 - α / (2 * k : ℝ)))
    (hα : 0 < α) (hq : (2 : ℝ) ^ ((1 + γ) * α) = q)
    (hη : 2 / (q : ℝ) < η) (t : ℕ) :
    Corner.Bilinear (ZMod q) t η (constant q k η α * (2 : ℝ) ^ ((1 + γ) * t)) := by
  have hR : Restriction ψ t k α := BinaryCube.restriction hk H
  exact bilinear hψ hR hα hq hη

/-- The scalar moment estimate gives a finite upper bound for the count of
binary matrices of rank at most t over the prime field. -/
theorem count_of_scalar (hψ : ψ ≠ 0) (hk : 0 < k)
    (H : BinaryCube.ScalarBound ψ k (1 - α / (2 * k : ℝ)))
    (hα : 0 < α) (hq : (2 : ℝ) ^ ((1 + γ) * α) = q)
    (hη : 2 / (q : ℝ) < η) (m t : ℕ) :
    (Nat.card {W : Corner.Square m // (Corner.bits (ZMod q) W).rank ≤ t} : ℝ) ≤
      ∑ s ∈ range (t + 1),
        Corner.bound m s η (constant q k η α * (2 : ℝ) ^ ((1 + γ) * s)) := by
  have hη₀ : 0 ≤ η := (by positivity : 0 ≤ 2 / (q : ℝ)).trans hη.le
  exact Corner.rank_le_sum (K := fun s => constant q k η α * (2 : ℝ) ^ ((1 + γ) * s))
    hη₀ (fun s _ => mul_nonneg (constant_pos hη k α).le (by positivity))
    (fun s _ => incidence_of_scalar hψ hk H hα hq hη s) m

open Filter

/-- For all sufficiently large k the same explicit constant works at every
dimension. This discharges the scalar estimate using the proved limit theorem. -/
theorem eventually_incidence (hγ : 0 < γ) (hη : 2 / (q : ℝ) < η) :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℕ, Corner.Bilinear (ZMod q) t η
      (constant q k η (exponent q γ) * (2 : ℝ) ^ ((1 + γ) * t)) := by
  obtain ⟨hα, hlt, heq⟩ := exponent_spec (q := q) hγ
  filter_upwards [Scalar.eventually_binary_real hα hlt, eventually_gt_atTop 0] with k h hk
  exact incidence_of_scalar standard_nontrivial hk h hα heq hη

/-- The two-sided product bound in the rank-tail argument, with the constant
chosen independently of the dimension, both subsets and the matrix. -/
theorem uniform_incidence (hγ : 0 < γ) (hη : 2 / (q : ℝ) < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ,
      Corner.Bilinear (ZMod q) t η (C * (2 : ℝ) ^ ((1 + γ) * t)) := by
  obtain ⟨k, h⟩ := (eventually_incidence hγ hη).exists
  exact ⟨_, constant_pos hη k (exponent q γ), h⟩

/-- The resulting count is uniform in m and t, including both zero and full rank. -/
theorem charZero_count_prime (K : Type*) [Field K] [CharZero K]
    (hγ : 0 < γ) (hη : 2 / (q : ℝ) < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ m t : ℕ,
      (Nat.card {W : Corner.Square m // (Corner.bits K W).rank ≤ t} : ℝ) ≤
        ∑ s ∈ range (t + 1), Corner.bound m s η (C * (2 : ℝ) ^ ((1 + γ) * s)) := by
  obtain ⟨C, hC, h⟩ := uniform_incidence hγ hη
  have hη₀ : 0 ≤ η := (by positivity : 0 ≤ 2 / (q : ℝ)).trans hη.le
  refine ⟨C, hC, fun m t => ?_⟩
  exact Corner.charZero_rank_le_sum K (K := fun s => C * (2 : ℝ) ^ ((1 + γ) * s))
    hη₀ (fun _ _ => by positivity) (fun s _ => h s) m

/-- The auxiliary prime can be selected after η is fixed. The result is
uniform in both matrix dimensions and has no remaining Fourier hypotheses. -/
theorem charZero_count (K : Type*) [Field K] [CharZero K]
    (hγ : 0 < γ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ m t : ℕ,
      (Nat.card {W : Corner.Square m // (Corner.bits K W).rank ≤ t} : ℝ) ≤
        ∑ s ∈ range (t + 1), Corner.bound m s η (C * (2 : ℝ) ^ ((1 + γ) * s)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / η)
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes n
  have h : 2 / (p : ℝ) < η := by
    rw [div_lt_comm₀ (by exact_mod_cast hp'.pos) hη]
    exact hn.trans_le (Nat.cast_le.mpr hp)
  let _ : Fact p.Prime := ⟨hp'⟩
  exact charZero_count_prime K hγ h

section Lower
variable {m t : ℕ}

private def padRows (x : Fin t → Corner.Cube m) : Corner.Square m :=
  fun i => if h : i.val < t then x ⟨i.val, h⟩ else fun _ => false

private lemma rank_padRows (F : Type*) [Field F] (x : Fin t → Corner.Cube m) :
    (Corner.bits F (padRows x)).rank ≤ t := by
  let P : Matrix (Fin m) (Fin t) F :=
    Matrix.of fun i j => if h : i.val < t then
      if (⟨i.val, h⟩ : Fin t) = j then 1 else 0 else 0
  let Q : Matrix (Fin t) (Fin m) F := Matrix.of fun i j => if x i j then 1 else 0
  have hPQ : Corner.bits F (padRows x) = P * Q := by
    ext i j
    by_cases hi : i.val < t <;>
      simp [Matrix.mul_apply, Corner.bits, padRows, P, hi, ite_mul]
    rfl
  rw [hPQ]
  exact (Matrix.rank_mul_le_right _ _).trans Q.rank_le_height

/-- Prescribe arbitrary initial rows and pad with zero rows. -/
theorem lower_count (F : Type*) [Field F] (h : t ≤ m) :
    2 ^ (m * t) ≤ Nat.card {W : Corner.Square m // (Corner.bits F W).rank ≤ t} := by
  let f : (Fin t → Corner.Cube m) →
      {W : Corner.Square m // (Corner.bits F W).rank ≤ t} :=
    fun x => ⟨padRows x, rank_padRows F x⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have heq : padRows x = padRows y := congrArg Subtype.val hxy
    funext i
    simpa [padRows, i.isLt] using congrFun heq (i.castLE h)
  have hcard := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Corner.card_cube,
    ← pow_mul] at hcard

end Lower

section Probability

/-- Uniform choice of a binary matrix, equivalently independent fair bits. -/
def rankProbability (F : Type*) [Field F] (m t : ℕ) : ℝ :=
  (Nat.card {W : Corner.Square m // (Corner.bits F W).rank ≤ t} : ℝ) /
    Nat.card (Corner.Square m)

lemma rankProbability_eq (F : Type*) [Field F] (m t : ℕ) :
    rankProbability F m t =
      𝔼 W : Corner.Square m, if (Corner.bits F W).rank ≤ t then (1 : ℝ) else 0 := by
  rw [rankProbability, Fintype.expect_eq_sum_div_card, sum_boole,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma probability_lower (F : Type*) [Field F] {m t : ℕ} (h : t ≤ m) :
    (2 : ℝ) ^ (-(m : ℝ) * ((m : ℝ) - t)) ≤ rankProbability F m t := by
  unfold rankProbability
  rw [Nat.card_eq_fintype_card (α := Corner.Square m), Corner.card_square, Nat.cast_pow,
    Nat.cast_ofNat, show -(m : ℝ) * ((m : ℝ) - t) = ((m * t : ℕ) : ℝ) - ((m * m : ℕ) : ℝ) by
      push_cast; ring,
    Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, Real.rpow_natCast]
  exact div_le_div_of_nonneg_right (by exact_mod_cast lower_count F h) (by positivity)

lemma probability_upper (F : Type*) [Field F] {m t : ℕ} {ε : ℝ}
    (h : (Nat.card {W : Corner.Square m // (Corner.bits F W).rank ≤ t} : ℝ) ≤
      (2 : ℝ) ^ ((m : ℝ) * t + ε * m ^ 2)) :
    rankProbability F m t ≤ (2 : ℝ) ^ (-(m : ℝ) * ((m : ℝ) - t) + ε * m ^ 2) := by
  unfold rankProbability
  rw [Nat.card_eq_fintype_card (α := Corner.Square m), Corner.card_square, Nat.cast_pow,
    Nat.cast_ofNat, show -(m : ℝ) * ((m : ℝ) - t) + ε * m ^ 2 =
      (m : ℝ) * t + ε * m ^ 2 - ((m * m : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- Uniform rank lower tail for square matrices of independent fair bits.
The additive loss in the exponent is at most ε m² for all sufficiently large
m simultaneously for every threshold t. -/
theorem rank_tail (K : Type*) [Field K] [CharZero K] (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ t ≤ m,
      (2 : ℝ) ^ (-(m : ℝ) * ((m : ℝ) - t)) ≤ rankProbability K m t ∧
      rankProbability K m t ≤ (2 : ℝ) ^ (-(m : ℝ) * ((m : ℝ) - t) + ε * m ^ 2) := by
  obtain ⟨M, hM⟩ := Corner.uniform_count K
    (fun {_ _} hγ hη => charZero_count K hγ hη) ε hε
  exact ⟨M, fun m hm t ht => ⟨probability_lower K ht, probability_upper K (hM m hm t ht)⟩⟩

/-- The common corank convention, including k = 0 and k = n. -/
theorem tail_eq (K : Type*) [Field K] {n k : ℕ} (hk : k ≤ n) :
    Sparse.tail K n k = rankProbability K n (n - k) := by
  have heq : (fun W : SignRank.Square n => k ≤ n - (SignRank.bits K W).rank) =
      (fun W : Corner.Square n => (Corner.bits K W).rank ≤ n - k) := by
    funext W
    apply propext
    change k ≤ n - (Corner.bits K W).rank ↔ _
    have hr := (Corner.bits K W).rank_le_height
    omega
  rw [Sparse.tail, heq, Sparse.prob, SignRank.proportion, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_natCast]
  rfl

/-- Forcing k zero rows supplies the lower bound in every field. -/
theorem lower_tail (K : Type*) [Field K] {n k : ℕ} (hk : k ≤ n) :
    (2 : ℝ) ^ (-(n : ℝ) * k) ≤ Sparse.tail K n k := by
  rw [tail_eq K hk]
  simpa only [Nat.cast_sub hk, sub_sub_cancel] using
    probability_lower K (Nat.sub_le n k)

/-- Uniform upper bound for every corank in characteristic zero. -/
theorem uniform_tail (K : Type*) [Field K] [CharZero K] {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → k ≤ n →
      Sparse.tail K n k ≤ (2 : ℝ) ^ (-(n : ℝ) * k + ε * (n : ℝ) ^ 2) := by
  obtain ⟨N, hN⟩ := rank_tail K ε hε
  refine ⟨N, fun n k hn hk => ?_⟩
  rw [tail_eq K hk]
  simpa only [Nat.cast_sub hk, sub_sub_cancel] using
    (hN n hn (n - k) (Nat.sub_le n k)).2

end Probability

end Large
