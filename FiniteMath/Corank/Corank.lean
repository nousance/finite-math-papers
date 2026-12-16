module

public import FiniteMath.Corank.Large

@[expose] public section

/-!
# Passing from two uniform regimes to arbitrary sign corank

The upper threshold in the large regime is chosen only after the
small regime has supplied its cut. A literal count of real matrices
avoids any convention about a random array or a probability measure.
-/

noncomputable section
namespace Corank
open SignRank
open Filter
open scoped Topology

variable (K : Type*) [Field K] [CharZero K]

def Small : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∃ ρ : ℝ, 0 < ρ ∧
    ∀ n k : ℕ, N ≤ n → 1 ≤ k → (k : ℝ) ≤ ρ * n →
      Sparse.tail K n k ≤ (2:ℝ)^(-(1-ε)*n*k)

/-- Both thresholds are chosen before the dimension and the corank. -/
theorem binary_of_small (h : Small K) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → 1 ≤ k → k ≤ n →
      (2:ℝ)^(-(n:ℝ)*k) ≤ Sparse.tail K n k ∧
      Sparse.tail K n k ≤ (2:ℝ)^(-(1-ε)*n*k) := by
  obtain ⟨N, ρ, hρ, hsmall⟩ := h ε hε
  obtain ⟨M, hlarge⟩ := Large.uniform_tail K (mul_pos hε hρ)
  refine ⟨max N M, fun n k hn hk hkn => ⟨Large.lower_tail K hkn, ?_⟩⟩
  obtain ⟨hn₁, hn₂⟩ := max_le_iff.mp hn
  rcases le_total (k : ℝ) (ρ * n) with hlow | hhigh
  · exact hsmall n k hn₁ hk hlow
  · refine (hlarge n k hn₂ hkn).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left hhigh
      (show 0 ≤ ε * (n:ℝ) by positivity)]

/-- Uniform probability on the 2^(n*n) real sign matrices, expressed
using the rank predicate directly. -/
def signProbability (n k : ℕ) : ℝ :=
  (Nat.card {A : Matrix (Fin n) (Fin n) K //
    (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A.rank ≤ n - k} : ℝ) /
  (2:ℝ)^(n*n)

lemma sign_law {n k : ℕ} (hk : k ≤ n) :
    signProbability K (n+1) k = Sparse.tail K n k := by
  have h2 : (2 : K) ≠ 0 := by norm_num
  have hne : (1 : K) ≠ -1 := by
    rw [Ne, eq_neg_iff_add_eq_zero, one_add_one_eq_two]
    exact h2
  let e := matrixEquiv (n+1) hne
  let predicate (A : Square (n+1)) := k ≤ n + 1 - (signs K A).rank
  let target := {A : Matrix (Fin (n+1)) (Fin (n+1)) K //
    (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A.rank ≤ n + 1 - k}
  let f : {A // predicate A} ≃ target :=
    { toFun := fun A => ⟨(e A.val).val, (e A.val).property, by
        change (signs K A.val).rank ≤ n + 1 - k
        have h : k ≤ n + 1 - (signs K A.val).rank := A.property
        have hr : (signs K A.val).rank ≤ n + 1 := (signs K A.val).rank_le_height
        omega⟩
      invFun := fun A => ⟨e.symm ⟨A.val, A.property.1⟩, by
        let B : TwoValue (n+1) (1 : K) (-1) := ⟨A.val, A.property.1⟩
        change k ≤ n + 1 - (e (e.symm B)).val.rank
        rw [e.apply_symm_apply]
        change k ≤ n + 1 - A.val.rank
        have h := A.property.2
        omega⟩
      left_inv := fun A => Subtype.ext (e.symm_apply_apply A.val)
      right_inv := fun A => Subtype.ext (congrArg (fun z : TwoValue (n+1) (1 : K) (-1) => z.val)
        (e.apply_symm_apply ⟨A.val, A.property.1⟩)) }
  have heq : (proportion predicate : ℝ) = Sparse.tail K n k :=
    congrArg Rat.cast (corank_law h2 n (fun t => k ≤ t))
  refine Eq.trans ?_ heq
  have hcard : Nat.card (Square (n+1)) = 2 ^ ((n+1)*(n+1)) :=
    by rw [Nat.card_eq_fintype_card]; exact Corner.card_square _
  change (Nat.card target : ℝ) / _ = _
  rw [proportion, ← Nat.card_congr f, hcard, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    Nat.cast_pow, Nat.cast_ofNat]

theorem signs_of_small (h : Small K) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → 1 ≤ k → k < n →
      (2:ℝ)^(-(n:ℝ)*k) ≤ signProbability K n k ∧
      signProbability K n k ≤ (2:ℝ)^(-(1-ε)*n*k) := by
  obtain ⟨N, hb⟩ := binary_of_small K h (show 0 < ε/2 by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt (2/ε)
  refine ⟨max N M + 1, ?_⟩
  rintro (_|n) k hn hk hkn
  · omega
  have hk' : k ≤ n := by omega
  have hm : (1:ℝ) ≤ ε/2 * n := by
    have h2 : 2 ≤ (n:ℝ) * ε := (div_le_iff₀ hε).mp
      (hM.le.trans (Nat.cast_le.mpr (show M ≤ n by omega)))
    linarith
  rw [sign_law K hk']
  obtain ⟨h₁, h₂⟩ := hb n k (by omega) hk hk'
  constructor
  · refine le_trans ?_ h₁
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact neg_le_neg (Nat.cast_le.mpr (Nat.le_succ _))
  · refine h₂.trans ?_
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    push_cast
    linarith

/-- The relative logarithmic formulation with an explicit error radius. -/
theorem log_ratio {p x ε : ℝ} (hx : 0 < x)
    (hl : (2:ℝ)^(-x) ≤ p) (hu : p ≤ (2:ℝ)^(-(1-ε)*x)) :
    |(-Real.log p)/(Real.log 2*x)-1| ≤ ε := by
  have hp : 0 < p := (by positivity : 0 < (2:ℝ)^(-x)).trans_le hl
  have hc := Real.log_le_log (by positivity) hl
  have hd := Real.log_le_log hp hu
  have hp' := mul_pos (Real.log_pos (by norm_num : (1:ℝ) < 2)) hx
  rw [Real.log_rpow (by norm_num)] at hc hd
  have he := hc.trans hd
  have he' : 0 ≤ ε * (Real.log 2 * x) := by linarith
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hp', div_le_iff₀ hp']
  constructor <;> linarith

end Corank
