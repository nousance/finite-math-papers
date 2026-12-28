module

public import Review.ExpansionProof.Chart

@[expose] public section

/-!
# Free inputs of a reduced sign section

A reduced allowed space is fully active and no two of its coordinate
functions are signed copies. If a subsystem reaches the required half
of the input cube, it must use every free input. Otherwise flipping a
missing input preserves success everywhere, forcing a copy.
-/

noncomputable section
namespace FiniteMath.Boundary.Core

open Module Finset Function
open scoped Classical

variable {m k : ℕ} {V : Space m}

/-- At half the pivot bound, sign spanning needs four or more free inputs. -/
theorem four_le (P : Chart V k) (hs : signSpan V = V)
    (hc : 2 * (accepted V).card = 2 ^ k) : 4 ≤ k := by
  have hk : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega, pow_zero] at hc
    omega
  have hp := antipodal_bound V (P.idx ⟨0, hk⟩)
  rw [hs, P.dim] at hp
  by_contra! h
  interval_cases k <;> norm_num at hc <;> omega

namespace Chart

variable (P : Chart V k) (hr : Reduced V) (hs : signSpan V = V)
  (hc : 2 * (accepted V).card = 2 ^ k) (hk : 5 ≤ k)

include hr hk in
theorem pivots_nonempty : P.pivots.Nonempty := by
  obtain ⟨p, hp, -⟩ := P.exists_pivot (j := ⟨0, by omega⟩) (hr.1 _)
  exact ⟨p, hp⟩

include hc in
theorem inputs_nonempty : P.inputs.Nonempty := by
  rw [← card_pos, P.card_inputs]
  have : 0 < 2 ^ k := by positivity
  omega

include hr hs hc in
theorem essential (j : Fin k) : ∃ x ∈ P.inputs, flipAt j x ∉ P.inputs := by
  by_contra! h
  obtain ⟨p, hp, hn⟩ := P.exists_pivot (j := j) (hr.1 _)
  have hcopy := P.copy_of_switch hs hn (P.inputs_nonempty hc) h
  exact P.mem_pivots.mp hp j (hr.2 _ _ hcopy).symm

/-- Inputs accepted by the indicated output equations alone. -/
def subsystem (A : Finset (Fin m)) : Finset (Fin k → Bool) :=
  univ.filter fun x => ∀ i ∈ A, x ∈ valid (P.form i)

@[simp] theorem mem_subsystem {A : Finset (Fin m)} {x : Fin k → Bool} :
    x ∈ P.subsystem A ↔ ∀ i ∈ A, x ∈ valid (P.form i) := by simp [subsystem]

theorem inputs_subset_subsystem (A : Finset (Fin m)) : P.inputs ⊆ P.subsystem A :=
  fun _ hx => P.mem_subsystem.mpr fun i _ => P.subset_valid i hx

@[simp] theorem subsystem_pivots : P.subsystem P.pivots = P.inputs := by
  refine Subset.antisymm ?_ (P.inputs_subset_subsystem _)
  intro x hx
  apply P.mem_project.mpr
  intro i
  by_cases hi : i ∈ P.pivots
  · exact mem_valid.mp (P.mem_subsystem.mp hx i hi)
  rw [P.mem_pivots] at hi
  push Not at hi
  obtain ⟨j, rfl⟩ := hi
  exact ⟨x j, P.form_idx j _⟩

@[simp] theorem subsystem_singleton (p : Fin m) :
    P.subsystem {p} = valid (P.form p) := by ext; simp

@[simp] theorem subsystem_pair (p q : Fin m) :
    P.subsystem {p, q} = valid (P.form p) ∩ valid (P.form q) := by ext; simp

include hc in
theorem inputs_eq_of_half {A : Finset (Fin k → Bool)} (h : P.inputs ⊆ A)
    (hh : 2 * A.card = 2 ^ k) : P.inputs = A := by
  apply eq_of_subset_of_card_le h
  rw [P.card_inputs]
  omega

include hr hs hc in
theorem covers {A : Finset (Fin m)} (hh : 2 * (P.subsystem A).card = 2 ^ k) :
    A.biUnion (fun p => support (P.form p)) = univ := by
  have he := P.inputs_eq_of_half hc (P.inputs_subset_subsystem A) hh
  apply eq_univ_of_forall
  intro j
  obtain ⟨x, hx, hx'⟩ := P.essential hr hs hc j
  by_contra h
  apply hx'
  rw [he, P.mem_subsystem]
  intro p hp
  have hz : coeff (P.form p) j = 0 := by
    by_contra hn
    exact h (mem_biUnion.mpr ⟨p, hp, mem_support.mpr hn⟩)
  simpa only [mem_valid, form_flip, hz, mul_zero, sub_zero] using P.subset_valid p hx

include hr hs hc in
theorem covers_pair (p q : Fin m)
    (hh : 2 * (valid (P.form p) ∩ valid (P.form q)).card = 2 ^ k) :
    support (P.form p) ∪ support (P.form q) = univ := by
  rw [← P.subsystem_pair] at hh
  simpa using P.covers hr hs hc hh

include hr hs hc hk in
/-- Every pivot support determines its coordinate. This also excludes a
one-input pivot, whose support would coincide with a free coordinate. -/
theorem eq_of_support {p q : Fin m} (hp : p ∈ P.pivots)
    (he : support (P.form p) = support (P.form q)) : p = q := by
  obtain ⟨b, hb⟩ := P.aligned hp q (fun Q => Q.ternary_of_reduced hc.ge hs hr hk)
  have h (j : Fin k) : coeff (P.form q) j = sign b * coeff (P.form p) j := by
    by_cases hj : j ∈ support (P.form p)
    · exact hb j (mem_support.mp hj) (mem_support.mp (he ▸ hj))
    have hj' : j ∉ support (P.form q) := he ▸ hj
    simp only [mem_support, not_not] at hj hj'
    rw [hj, hj', mul_zero]
  have hf (x : Fin k → ℝ) : P.form q x = sign b * P.form p x := by
    rw [form_sum, form_sum (P.form p), mul_sum]
    apply sum_congr rfl
    intro j _
    change x j * coeff (P.form q) j = sign b * (x j * coeff (P.form p) j)
    rw [h, mul_left_comm]
  symm
  apply hr.2 q p
  refine ⟨b, fun x hx => ?_⟩
  simpa only [P.form_apply, LinearEquiv.symm_apply_apply] using hf (P.read ⟨x, hx⟩)

include hr hs hc hk in
theorem support_injective :
    Set.InjOn (fun i => support (P.form i)) ↑P.pivots :=
  fun _ hp _ _ he => P.eq_of_support hr hs hc hk hp he

include hr hs hc hk in
theorem support_ne_one {p : Fin m} (hp : p ∈ P.pivots) :
    (support (P.form p)).card ≠ 1 := by
  intro h
  obtain ⟨j, hj⟩ := card_eq_one.mp h
  apply P.mem_pivots.mp hp j
  symm
  apply P.eq_of_support hr hs hc hk hp
  ext i
  simp [hj, P.coeff_idx, eq_comm]

end Chart
end FiniteMath.Boundary.Core
end
