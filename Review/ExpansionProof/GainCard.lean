module

public import Review.ExpansionProof.GainCoordinates

@[expose] public section

/-! # Exact one-zero counts and the gain formula -/

noncomputable section
namespace FiniteMath.Boundary.Core.SignedCopy

open Function Finset Expansion
open scoped Classical

variable {m k : ℕ} {C : SignedCopy m k} {a : Word m} {i : Fin m}

namespace Encodes

variable {p q : C.ZeroChoices a} {y z : Fin m → Bool}

theorem mem_forced (h : C.Encodes a i p y) :
    y ∈ forcedZero (C.extend (C.direction a)) i :=
  mem_forcedZero.mpr (C.mem_extend_direction.mpr ⟨_, _, h.2⟩)

theorem word_eq (hy : C.Encodes a i p y) (hz : C.Encodes a i p z) : y = z := by
  funext j
  by_cases hj : j = i
  · exact hj.symm ▸ hy.1.trans hz.1.symm
  have he := mul_left_cancel₀ (sign_ne_zero _) ((hy.2 j).trans (hz.2 j).symm)
  rw [update_of_ne hj, update_of_ne hj] at he
  exact FiniteMath.Review.ExpansionGeometry.sign_injective he

theorem choices_eq (ha : C.nonbinary a) (hp : C.Encodes a i p y)
    (hq : C.Encodes a i q y) : p = q := by
  have he (j) := (hp.2 j).symm.trans (hq.2 j)
  have hv (b) : C.zeroOffset a i p b = C.zeroOffset a i q b := by
    obtain ⟨j, hj, hz⟩ := ha.1 b
    simpa only [hj, hz, Fin.val_zero, Nat.cast_zero, mul_zero, add_zero] using he j
  refine Prod.ext (hp.1.symm.trans hq.1) (Prod.ext ?_ ?_)
  · obtain ⟨j, hj⟩ := ha.2.1
    apply FiniteMath.Review.ExpansionGeometry.sign_injective
    simpa only [hv, hj, Fin.val_one, Nat.cast_one, mul_one, add_right_inj] using he j
  · funext b
    have hb := hv b.val
    unfold zeroOffset at hb
    rw [dite_eq_left b.property, dite_eq_left b.property] at hb
    exact FiniteMath.Review.ExpansionGeometry.sign_injective hb

end Encodes

variable (C)

theorem card_forced_eligible (ha : C.nonbinary a) (hi : i ∈ C.eligible a) :
    (forcedZero (C.extend (C.direction a)) i).card = 4 * 2^(C.freeBlocks a).card := by
  choose f hf using C.encode_exists ha hi
  have hc : (univ : Finset (C.ZeroChoices a)).card = 4 * 2^(C.freeBlocks a).card := by
    rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe]
    ring
  rw [← hc, eq_comm]
  refine card_bij (fun p _ => f p) (fun p _ => (hf p).mem_forced) ?_ ?_
  · intro p _ q _ he
    exact Encodes.choices_eq ha (hf p) (he.symm ▸ hf q)
  · intro y hy
    obtain ⟨p, hp⟩ := C.encode_of_forced ha (C.eligible_subset ha hi) hy
    exact ⟨p, mem_univ _, (hf p).word_eq hp⟩

theorem card_forced_direction (ha : C.nonbinary a) (hi : i ∈ active C.space) :
    (forcedZero (C.extend (C.direction a)) i).card =
      if i ∈ C.eligible a then 4 * 2^(C.freeBlocks a).card else 0 := by
  split
  · exact C.card_forced_eligible ha ‹_›
  · by_contra hn
    obtain ⟨y, hy⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
    obtain ⟨_, _, hr, _⟩ := C.forced_realization ha hi hy
    exact ‹i ∉ C.eligible a› (hr.eligible ha)

/-- Each eligible label contributes 2^(2-t) to the gain, where t is
the number of varying blocks, including the block with the zero. -/
theorem direction_ratio (ha : C.nonbinary a) (hi : i ∈ active C.space) :
    ((forcedZero (C.extend (C.direction a)) i).card : ℝ) /
      (accepted (C.extend (C.direction a))).card =
      if i ∈ C.eligible a then 4 / (2:ℝ)^(C.varying a).card else 0 := by
  rw [C.card_forced_direction ha hi, C.direction_accepted ha, C.card,
    ← congrArg (fun t => (2:ℕ)^t) (C.block_counts a), pow_add]
  split
  · push_cast
    field_simp
  · simp

theorem direction_gain (ha : C.nonbinary a) :
    gain (C.extend (C.direction a)) = ((C.eligible a).card : ℝ) * (4 / 2^(C.varying a).card) := by
  rw [gain_eq_card, C.direction_active ha, sum_congr rfl (fun _ hi => C.direction_ratio ha hi),
    ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (C.eligible_subset ha),
    sum_const, nsmul_eq_mul]

/-- Copy systems themselves allow no active zero. -/
theorem copy_gain : gain C.space = 0 := by
  apply gain_eq_zero
  intro i hi
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨v, hv⟩ := C.mem_space_iff_offsets.mp (mem_forcedZero.mp hy)
  obtain ⟨j, hj, hn⟩ := C.active_copy_iff.mp hi
  have he := (hv j).trans (hj ▸ (hv i).symm)
  rw [update_of_ne hn, update_self, mul_zero] at he
  exact (mul_ne_zero (sign_ne_zero _) (sign_ne_zero _)) he

end FiniteMath.Boundary.Core.SignedCopy
end
