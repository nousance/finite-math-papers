module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
namespace FiniteMath.Review.ExpansionIndex.Clearing

open Finset
open scoped Classical

/-- Each h times a coordinate vector lies in the integer span of the columns. -/
def Clears {m n : ℕ} (W : Fin m → Fin n → ℤ) (h : ℤ) : Prop :=
  ∀ i : Fin m, ∃ u : Fin n → ℤ, ∀ k : Fin m,
    (∑ j, W k j * u j) = if k = i then h else 0

/-- The integer row y is the real row combination with coefficients c. -/
def RowCombination {m n : ℕ} (W : Fin m → Fin n → ℤ)
    (y : Fin n → ℤ) (c : Fin m → ℝ) : Prop :=
  ∀ j, (∑ i, c i * (W i j : ℝ)) = (y j : ℝ)

/-- Probabilities of elementary outcomes in a finite sample space. -/
def IsLaw {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) : Prop :=
  (∀ ω, 0 ≤ μ ω) ∧ (∑ ω, μ ω) = 1

/-- Atom of a real-valued statistic f at z under a finite law μ. -/
def atom {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (f : Ω → ℝ) (z : ℝ) : ℝ :=
  ∑ ω with f ω = z, μ ω

/-- Pair a column with the normal having entries c followed by minus one. -/
def projection {m : ℕ} (c : Fin m → ℝ) (x : Fin (m + 1) → ℤ) : ℝ :=
  (∑ i, c i * (x i.castSucc : ℝ)) - (x (Fin.last m) : ℝ)

/-- Remove the indicated row, preserving the order of the others. -/
def deleted {m n : ℕ} (M : Fin (m + 1) → Fin n → ℤ) (i : Fin (m + 1)) :
    Fin m → Fin n → ℤ := fun j => M (i.succAbove j)

variable {m n : ℕ} {W : Fin m → Fin n → ℤ} {h : ℤ} {y : Fin n → ℤ}
  {c : Fin m → ℝ} {Ω : Type*} [Fintype Ω]

/-- Clearing the columns also clears all coefficients of an integral row combination. -/
theorem clears_coefficients (hW : Clears W h) (hy : RowCombination W y c) :
    ∃ v : Fin m → ℤ, ∀ i, (v i : ℝ) = (h : ℝ) * c i := by
  choose u hu using hW
  refine ⟨fun i => ∑ j, y j * u i j, ?_⟩
  intro i
  have hu' (k : Fin m) :
      (∑ j, (W k j : ℝ) * (u i j : ℝ)) = if k = i then (h : ℝ) else 0 := by
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_zero] using
      congrArg (fun a : ℤ => (a : ℝ)) (hu i k)
  unfold RowCombination at hy
  simp only [Int.cast_sum, Int.cast_mul, ← hy, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, hu']
  simp [mul_ite, mul_comm]

private theorem loaded_interval (μ : Ω → ℝ) (hμ : IsLaw μ)
    (g : Ω → ℤ) (R : ℤ) (hR : 0 ≤ R) (hg : ∀ ω, |g ω| ≤ R) :
    ∃ k : ℤ, 1 / (2 * (R : ℝ) + 1) ≤ ∑ ω with g ω = k, μ ω := by
  let s := Icc (-R) R
  have hmem : ∀ ω ∈ (univ : Finset Ω), g ω ∈ s :=
    fun ω _ => mem_Icc.mpr (abs_le.mp (hg ω))
  have hs : s.Nonempty := ⟨0, mem_Icc.mpr ⟨neg_nonpos.mpr hR, hR⟩⟩
  have hcard : (s.card : ℝ) = 2 * (R : ℝ) + 1 := by
    have H := congrArg (fun a : ℤ => (a : ℝ))
      (Int.card_Icc_of_le (-R) R (by omega))
    simp only [Int.cast_natCast, Int.cast_sub, Int.cast_add, Int.cast_one,
      Int.cast_neg] at H
    exact H.trans (by ring)
  have hpos : 0 < 2 * (R : ℝ) + 1 := by positivity
  have havg : (∑ _k ∈ s, 1 / (2 * (R : ℝ) + 1)) ≤
      ∑ k ∈ s, ∑ ω with g ω = k, μ ω := by
    rw [sum_fiberwise_of_maps_to hmem, hμ.2, sum_const, nsmul_eq_mul, hcard,
      mul_one_div_cancel hpos.ne']
  obtain ⟨k, _, hk⟩ := exists_le_of_sum_le hs havg
  exact ⟨k, hk⟩

private theorem score_bound (v : Fin m → ℤ) (hh : 0 < h)
    (hv : ∀ i, |v i| ≤ h) (x : Fin (m + 1) → ℤ) (hx : ∀ i, |x i| ≤ 1) :
    |(∑ i, v i * x i.castSucc) - h * x (Fin.last m)| ≤ ((m : ℤ) + 1) * h := by
  have term (a b : ℤ) (ha : |a| ≤ h) (hb : |b| ≤ 1) : |a * b| ≤ h := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans ha
  refine (abs_sub _ _).trans ?_
  calc
    _ ≤ (∑ _i : Fin m, h) + h :=
      add_le_add ((abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun i _ => term _ _ (hv i) (hx _)))
        (term h _ (abs_of_pos hh).le (hx _))
    _ = _ := by simp [add_mul]

/-- Every rescaling of the normal has a large atom under any finite ternary column law. -/
theorem exists_large_atom (hh : 0 < h) (hW : Clears W h) (hy : RowCombination W y c)
    (hc : ∀ i, |c i| ≤ 1) (μ : Ω → ℝ) (hμ : IsLaw μ)
    (X : Ω → Fin (m + 1) → ℤ) (hX : ∀ ω i, |X ω i| ≤ 1) (a : ℝ) :
    ∃ z : ℝ, 1 / (2 * ((m : ℝ) + 1) * (h : ℝ) + 1) ≤
      atom μ (fun ω => a * projection c (X ω)) z := by
  obtain ⟨v, hv⟩ := clears_coefficients hW hy
  have hhr : 0 < (h : ℝ) := Int.cast_pos.mpr hh
  have hv' (i : Fin m) : |v i| ≤ h := by
    apply (Int.cast_le (R := ℝ)).mp
    rw [Int.cast_abs, hv, abs_mul, abs_of_pos hhr]
    exact mul_le_of_le_one_right hhr.le (hc i)
  let g (ω : Ω) := (∑ i, v i * X ω i.castSucc) - h * X ω (Fin.last m)
  have hg (ω : Ω) : (g ω : ℝ) = (h : ℝ) * projection c (X ω) := by
    simp only [g, projection, Int.cast_sub, Int.cast_sum, Int.cast_mul, hv,
      mul_sub, mul_sum, mul_assoc]
  obtain ⟨k, hk⟩ := loaded_interval μ hμ g (((m : ℤ) + 1) * h) (by positivity)
    (fun ω => score_bound v hh hv' (X ω) (hX ω))
  simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one, ← mul_assoc] at hk
  refine ⟨a * ((k : ℝ) / h), hk.trans ?_⟩
  apply sum_le_sum_of_subset_of_nonneg _ (fun ω _ _ => hμ.1 ω)
  intro ω hω
  have heq := (mem_filter.mp hω).2
  refine mem_filter.mpr ⟨mem_univ _, congrArg (fun x : ℝ => a * x) ?_⟩
  exact (eq_div_iff hhr.ne').mpr (by rw [mul_comm, ← hg, heq])

/-- A largest left-normal coordinate can serve as the deleted-row pivot.
The atom bound applies to the original column order and the original normal. -/
theorem maximal_deletion_atom {M : Fin (m + 1) → Fin n → ℤ}
    {u : Fin (m + 1) → ℝ} {i : Fin (m + 1)}
    (hker : ∀ j, (∑ k, u k * (M k j : ℝ)) = 0)
    (hi : u i ≠ 0) (hmax : ∀ k, |u k| ≤ |u i|) (hh : 0 < h)
    (hM : Clears (deleted M i) h)
    (μ : Ω → ℝ) (hμ : IsLaw μ) (X : Ω → Fin (m + 1) → ℤ)
    (hX : ∀ ω k, |X ω k| ≤ 1) :
    ∃ z : ℝ, 1 / (2 * ((m : ℝ) + 1) * (h : ℝ) + 1) ≤
      atom μ (fun ω => ∑ k, u k * (X ω k : ℝ)) z := by
  let c (k : Fin m) := u (i.succAbove k) / (-u i)
  have hc (k : Fin m) : |c k| ≤ 1 := by
    dsimp only [c]
    rw [abs_div, abs_neg]
    exact (div_le_one (abs_pos.mpr hi)).mpr (hmax _)
  have hscale (k : Fin m) : -u i * c k = u (i.succAbove k) := by
    exact mul_div_cancel₀ _ (neg_ne_zero.mpr hi)
  have hsplit (x : Fin (m + 1) → ℤ) :
      (∑ k, u k * (x k : ℝ)) =
        -u i * ((∑ j : Fin m, c j * (x (i.succAbove j) : ℝ)) - (x i : ℝ)) := by
    rw [Fin.sum_univ_succAbove _ i, mul_sub, mul_sum]
    simp_rw [← mul_assoc, hscale]
    ring
  have hcomb : RowCombination (deleted M i) (M i) c := by
    intro j
    have heq := hsplit (fun k => M k j)
    rw [hker] at heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq.symm).resolve_left (neg_ne_zero.mpr hi))
  let Y (ω : Ω) : Fin (m + 1) → ℤ :=
    Fin.snoc (fun j : Fin m => X ω (i.succAbove j)) (X ω i)
  have hY (ω : Ω) (k : Fin (m + 1)) : |Y ω k| ≤ 1 := by
    cases k using Fin.lastCases <;> simp only [Y, Fin.snoc_castSucc, Fin.snoc_last] <;> exact hX _ _
  have heq : (fun ω => -u i * projection c (Y ω)) =
      (fun ω => ∑ k, u k * (X ω k : ℝ)) := by
    funext ω
    simpa only [Y, projection, Fin.snoc_castSucc, Fin.snoc_last] using (hsplit (X ω)).symm
  have H := exists_large_atom hh hM hcomb hc μ hμ Y hY (-u i)
  rw [heq] at H
  exact H

/-- Against a simultaneous upper atom bound p, some maximal deletion forces
every positive integer that clears the remaining columns to be large. -/
theorem exists_deletion_height {M : Fin (m + 1) → Fin n → ℤ}
    {u : Fin (m + 1) → ℝ} (hu : u ≠ 0)
    (hker : ∀ j, (∑ k, u k * (M k j : ℝ)) = 0)
    (μ : Ω → ℝ) (hμ : IsLaw μ) (X : Ω → Fin (m + 1) → ℤ)
    (hX : ∀ ω k, |X ω k| ≤ 1) {p : ℝ}
    (hp : ∀ z : ℝ, atom μ (fun ω => ∑ k, u k * (X ω k : ℝ)) z ≤ p) :
    ∃ i : Fin (m + 1), u i ≠ 0 ∧ (∀ k, |u k| ≤ |u i|) ∧
      ∀ h : ℤ, 0 < h → Clears (deleted M i) h →
        1 ≤ p * (2 * ((m : ℝ) + 1) * (h : ℝ) + 1) := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun k => |u k|) univ_nonempty
  have hmax (k) : |u k| ≤ |u i| := hi k (mem_univ k)
  have hne : u i ≠ 0 := by
    intro hz
    apply hu
    funext k
    have hk := hmax k
    rw [hz, abs_zero] at hk
    exact abs_eq_zero.mp (le_antisymm hk (abs_nonneg _))
  refine ⟨i, hne, hmax, ?_⟩
  intro h hh hM
  obtain ⟨z, hz⟩ := maximal_deletion_atom hker hne hmax hh hM μ hμ X hX
  exact (div_le_iff₀ (by positivity)).mp (hz.trans (hp z))

#print axioms clears_coefficients
#print axioms exists_large_atom
#print axioms maximal_deletion_atom
#print axioms exists_deletion_height

end FiniteMath.Review.ExpansionIndex.Clearing
end
