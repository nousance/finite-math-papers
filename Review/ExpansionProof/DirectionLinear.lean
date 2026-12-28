module

public import Review.ExpansionProof.DirectionDefs

@[expose] public section

/-! # Block offsets and the common multiplier of a ternary direction -/

noncomputable section
namespace FiniteMath.Boundary.Core.SignedCopy

open Module Finset
open scoped Classical

variable {m k : ℕ} (C : SignedCopy m k)

theorem active_copy_iff {i : Fin m} :
    i ∈ Expansion.active C.space ↔ ∃ j, C.block j = C.block i ∧ j ≠ i := by
  rw [Expansion.mem_active]
  constructor
  · intro hi
    by_contra! h
    apply hi
    refine ⟨Pi.single (C.block i) (sign (C.orient i)), ?_⟩
    funext j
    by_cases hj : C.block j = C.block i
    · rw [h j hj]
      simp
    · have hn : j ≠ i := fun h => hj (h ▸ rfl)
      simp [hj, hn]
  · rintro ⟨j, hj, hn⟩ ⟨v, hv⟩
    have hi := congrFun hv i
    have hz := congrFun hv j
    simp [hj, hn] at hz
    simp [hz] at hi

theorem orient_twice (i : Fin m) (x : ℝ) :
    sign (C.orient i) * (sign (C.orient i) * x) = x := by
  rw [← mul_assoc, sign_mul_self, one_mul]

theorem orient_direction (a : Word m) (i : Fin m) :
    sign (C.orient i) * C.direction a i = ((a i).val : ℝ) - 1 :=
  C.orient_twice _ _

theorem mem_space_iff_offsets {x : Fin m → ℝ} :
    x ∈ C.space ↔ ∃ v : Fin k → ℝ, ∀ i, sign (C.orient i) * x i = v (C.block i) := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, fun i => C.orient_twice _ _⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, funext fun i => by rw [lift_apply, ← hv, C.orient_twice]⟩

/-- Coordinate form of a one-dimensional extension. The offsets are independent
across blocks, while the scalar must be the same for all blocks. -/
theorem mem_extend_direction {a : Word m} {x : Fin m → ℝ} :
    x ∈ C.extend (C.direction a) ↔
      ∃ (t : ℝ) (v : Fin k → ℝ),
        ∀ i, sign (C.orient i) * x i = v (C.block i) + t * ((a i).val : ℝ) := by
  constructor
  · intro h
    obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
    obtain ⟨v, hv⟩ := C.mem_space_iff_offsets.mp hu
    refine ⟨t, fun j => v j - t, fun i => ?_⟩
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, hv, mul_left_comm, C.orient_direction]
    ring
  · rintro ⟨t, v, hv⟩
    refine Submodule.mem_sup.mpr ⟨C.lift (fun j => v j + t), ⟨_, rfl⟩, t • C.direction a,
      Submodule.mem_span_singleton.mpr ⟨t, rfl⟩, ?_⟩
    funext i
    apply mul_left_cancel₀ (sign_ne_zero (C.orient i))
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, lift_apply, C.orient_twice,
      mul_left_comm, C.orient_direction, hv]
    ring

theorem oriented_ternary {x : Fin m → ℝ} (hx : ∀ i, x i = 0 ∨ x i = 1 ∨ x i = -1)
    (i : Fin m) : sign (C.orient i) * x i = 0 ∨ sign (C.orient i) * x i = 1 ∨
      sign (C.orient i) * x i = -1 := by
  rcases sign_cases (C.orient i) with h | h <;>
    rcases hx i with he | he | he <;> norm_num [h, he]

/-- Each ternary realization is constant on every block or has multiplier ±1.
The difference of one forces integrality and the difference of two bounds it. -/
theorem multiplier {a : Word m} (ha : C.nonbinary a) {x : Fin m → ℝ}
    (hx : ∀ i, x i = 0 ∨ x i = 1 ∨ x i = -1) {t : ℝ} {v : Fin k → ℝ}
    (hv : ∀ i, sign (C.orient i) * x i = v (C.block i) + t * ((a i).val : ℝ)) :
    t = 0 ∨ t = 1 ∨ t = -1 := by
  have hi (i) := C.oriented_ternary hx i
  have hz (j : Fin k) : v j = 0 ∨ v j = 1 ∨ v j = -1 := by
    obtain ⟨i, hij, h0⟩ := ha.1 j
    simpa only [hv i, hij, h0, Fin.val_zero, Nat.cast_zero, mul_zero, add_zero] using hi i
  obtain ⟨p, hp⟩ := ha.2.1
  obtain ⟨q, hq⟩ := ha.2.2
  have h1 := hi p
  have h2 := hi q
  rw [hv, hp] at h1
  rw [hv, hq] at h2
  norm_num at h1 h2
  have hv₁ := hz (C.block p)
  have hv₂ := hz (C.block q)
  have ht : -1 ≤ t ∧ t ≤ 1 := by
    rcases h2 with h | h | h <;> rcases hv₂ with h' | h' | h' <;>
      constructor <;> linarith only [h, h']
  rcases h1 with h | h | h <;> rcases hv₁ with h' | h' | h' <;>
    first | left; linarith only [h, h', ht] | right; left; linarith only [h, h', ht]
          | right; right; linarith only [h, h', ht]

theorem direction_not_mem {a : Word m} (ha : C.nonbinary a) :
    C.direction a ∉ C.space := by
  intro h
  obtain ⟨v, hv⟩ := C.mem_space_iff_offsets.mp h
  obtain ⟨i, hi⟩ := ha.2.1
  obtain ⟨j, hj, hz⟩ := ha.1 (C.block i)
  have h1 := hv i
  have h0 := hv j
  rw [C.orient_direction, hi] at h1
  rw [C.orient_direction, hj, hz] at h0
  norm_num at h1 h0
  linarith

theorem direction_accepted {a : Word m} (ha : C.nonbinary a) :
    accepted (C.extend (C.direction a)) = accepted C.space := by
  refine Subset.antisymm ?_ (accepted_mono (C.le_extend _))
  intro y hy
  obtain ⟨t, v, hv⟩ := C.mem_extend_direction.mp (mem_accepted.mp hy)
  have hs (i) : signs y i = 1 ∨ signs y i = -1 := sign_cases (y i)
  have hi (i) : v (C.block i) + t * ((a i).val : ℝ) = 1 ∨
      v (C.block i) + t * ((a i).val : ℝ) = -1 := by
    rw [← hv]
    rcases hs i with he | he <;> rcases sign_cases (C.orient i) with h | h <;> norm_num [h, he]
  obtain ⟨p, hp⟩ := ha.2.1
  obtain ⟨q, hq, h0⟩ := ha.1 (C.block p)
  have h1 := hi p
  have h2 := hi q
  rw [hp] at h1
  rw [hq, h0] at h2
  norm_num at h1 h2
  have ht : t = 0 := by
    have h := C.multiplier ha (fun i => Or.inr (hs i)) hv
    grind
  exact mem_accepted.mpr (C.mem_space_iff_offsets.mpr ⟨v, fun i => by simp [hv i, ht]⟩)

end FiniteMath.Boundary.Core.SignedCopy
end
