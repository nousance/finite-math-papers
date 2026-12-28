module

public import Review.ExpansionProof.ExpansionWitness
public import Review.ExpansionProof.Support

@[expose] public section

/-! # Uniform bounds for the incidence recursion -/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Finset
open scoped Classical

variable {m k S : ℕ} {D : Bool} {B : ℝ}

def predecessors (j : Witness D B m k) : Finset (Witness D B m k) :=
  univ.filter (fun i => i < j)

theorem mem_predecessors {i j : Witness D B m k} :
    i ∈ predecessors j ↔ i < j := by simp [predecessors]

theorem predecessors_strict {i j : Witness D B m k} (hij : i < j) :
    (predecessors i).card < (predecessors j).card := by
  refine card_lt_card ⟨fun _ hi => mem_predecessors.mpr ((mem_predecessors.mp hi).trans hij), ?_⟩
  intro h
  exact lt_irrefl i (mem_predecessors.mp (h (mem_predecessors.mpr hij)))

/-- The recursion determines every coefficient, including zero coefficients. -/
theorem w_unique (v : Witness D B m k → ℝ)
    (hv : ∀ j, v j = 1 - ∑ i ∈ predecessors j, v i) : v = w := by
  funext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [hv, w_rec]
    exact congrArg (fun r : ℝ => 1 - r) (sum_congr rfl fun i hi => ih i (mem_predecessors.mp hi))

/-- Predecessors impose no constraints outside the given active set. -/
theorem predecessors_count (j : Witness D B m k) :
    (predecessors j).card ≤ 2^(3^(active (space j)).card) := by
  rw [← card_image_of_injective _ space_injective]
  refine card_of_supported_in D (active (space j)) _ ?_
  intro V hV
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hV
  exact ⟨(space_listed i).1, active_anti (witness_le_iff.mp (mem_predecessors.mp hi).le)⟩

/-- A bound depending only on the number of predecessors. This remains
valid for the empty list. -/
theorem abs_w_le (N : ℕ) (j : Witness D B m k) (hj : (predecessors j).card ≤ N) :
    |w j| ≤ ((N:ℝ)+1)^N := by
  suffices ∀ d : ℕ, d ≤ N → ∀ i : Witness D B m k, (predecessors i).card ≤ d →
      |w i| ≤ ((N:ℝ)+1)^d from this N le_rfl j hj
  intro d
  induction d with
  | zero =>
    intro _ i hi
    have he : predecessors i = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hi)
    rw [w_rec, show (univ.filter fun t => t < i) = ∅ from he]
    simp
  | succ d ih =>
    intro hd i hi
    have hsum := sum_le_card_nsmul (predecessors i) (fun t => |w t|) (((N:ℝ)+1)^d)
      (fun t ht => ih (by omega) t (Nat.le_of_lt_succ
        ((predecessors_strict (mem_predecessors.mp ht)).trans_le hi)))
    rw [nsmul_eq_mul] at hsum
    have hcard : ((predecessors i).card : ℝ) ≤ N := by exact_mod_cast hi.trans hd
    have h₁ : 1 ≤ ((N:ℝ)+1)^d := one_le_pow₀ (by simp)
    rw [w_rec]
    refine (abs_sub _ _).trans ?_
    rw [abs_one]
    calc
      _ ≤ 1 + ((predecessors i).card : ℝ) * ((N:ℝ)+1)^d :=
        add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans hsum)
      _ ≤ ((N:ℝ)+1)^d + (N:ℝ) * ((N:ℝ)+1)^d :=
        add_le_add h₁ (mul_le_mul_of_nonneg_right hcard (by positivity))
      _ = ((N:ℝ)+1)^(d+1) := by rw [pow_succ]; ring

/-- The constant is independent of the grid, the ambient dimension
and the required defect. -/
theorem exists_weight_bound (h : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Bool} {m k : ℕ} (i : Witness D ((1/2)^h) m k), |w i| ≤ C := by
  obtain ⟨S, hS⟩ := exists_active_bound h
  let N : ℕ := 2^(3^S)
  refine ⟨((N:ℝ)+1)^N, by positivity, fun i => abs_w_le N i ?_⟩
  exact (predecessors_count i).trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (hS _ _ (space_listed i).2.2)))

theorem witness_card_le_supported (D : Bool) (m k : ℕ)
    (hS : ∀ n (V : Core.Space n), B ≤ fair V → (active V).card ≤ S) :
    Fintype.card (Witness D B m k) ≤ Fintype.card (Supported D m S) := by
  let f : Witness D B m k → Supported D m S :=
    fun i => ⟨space i, (space_listed i).1, hS m _ (space_listed i).2.2⟩
  exact Fintype.card_le_of_injective f fun _ _ he =>
    space_injective (congrArg (fun u : Supported D m S => u.val) he)

theorem witness_count (h : ℕ) :
    ∃ S : ℕ, ∀ (D : Bool) (m k : ℕ),
      Fintype.card (Witness D ((1/2)^h) m k) ≤ 2^(3^S) * (m+1)^S := by
  obtain ⟨S, hS⟩ := exists_active_bound h
  exact ⟨S, fun D m k => (witness_card_le_supported D m k hS).trans (supported_count_nat _ _ _)⟩

end FiniteMath.Boundary.Expansion
end
