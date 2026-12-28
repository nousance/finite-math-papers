module

public import Review.ExpansionProof.ExpansionWitness
public import Review.ExpansionProof.Partition
public import Review.ExpansionProof.Support

@[expose] public section

/-! # Exact incidence at maximal sign mass -/

noncomputable section
namespace FiniteMath.Boundary.Links

open Finset Module Expansion
open scoped Classical

variable {D : Bool} {m k : ℕ} {V : Core.Space m}

/-- A signed copy system of defect k has exactly the maximal sign mass. -/
theorem fair_family (hV : V ∈ Partition.family m k) : fair V = (1/2 : ℝ)^k := by
  obtain ⟨_, hd, hc⟩ := mem_filter.mp hV
  rw [fair, one_div_pow, div_eq_div_iff (by positivity) (by positivity), one_mul]
  norm_cast
  rw [hc, ← pow_add, hd]

/-- At the maximal cutoff both grids list precisely the signed copy systems.
The pivot inequality must be an equality in both dimension and sign count. -/
theorem listed_iff_family : listed D ((1/2 : ℝ)^k) k V ↔ V ∈ Partition.family m k := by
  constructor
  · rintro ⟨-, hd, hf⟩
    have hdim : finrank ℝ V + k = m := by
      have := codim_le_of_le_fair hf
      omega
    have hc : (Core.accepted V).card = 2 ^ finrank ℝ V := by
      refine le_antisymm (Core.card_le V) ?_
      apply (mul_le_mul_iff_left₀ (by positivity : 0 < (2 : ℕ)^k)).mp
      rw [← pow_add, hdim]
      exact le_fair_iff.mp hf
    obtain ⟨C, hC⟩ := (Core.maximal_iff V).mp hc
    exact Partition.mem_family.mpr ⟨_, C, hdim, hC⟩
  · intro hV
    obtain ⟨hp, hd, -⟩ := mem_filter.mp hV
    have hs := Correction.mem_sign_pool.mp hp
    exact ⟨le_antisymm (gridSpan_le D V) (hs.ge.trans (signSpan_le_grid D V)),
      hd.le, (fair_family hV).ge⟩

/-- Every listed witness is minimal, since a strict predecessor would have
larger dimension than the defect condition permits. -/
theorem weight_one (i : Witness D ((1/2 : ℝ)^k) m k) : w i = 1 := by
  have hi := (mem_filter.mp (listed_iff_family.mp (space_listed i))).2.1
  have he : univ.filter (fun j => j < i) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro j hj
    have hlt : space i < space j := (mem_filter.mp hj).2
    have := Submodule.finrank_lt_finrank_of_lt hlt
    have := (space_listed j).2.1
    omega
  rw [w_rec, he, sum_empty, sub_zero]

/-- Reindex any weighted sum over the maximal-mass witness list. -/
theorem Z_family_sum (D : Bool) (m k : ℕ) (F : Core.Space m → ℝ) :
    (∑ i : Witness D ((1/2 : ℝ)^k) m k, w i * F (space i)) =
      ∑ V ∈ Partition.family m k, F V := by
  refine sum_bij (fun i _ => space i) (fun i _ => listed_iff_family.mp (space_listed i))
    (fun _ _ _ _ h => space_injective h) ?_ ?_
  · intro V hV
    exact ⟨OrderDual.toDual ⟨V, listed_iff_family.mpr hV⟩, mem_univ _, rfl⟩
  · intro i _
    rw [weight_one, one_mul]

/-- With arbitrary entry masses, each distinct labelled signed system
contributes one power of its actual column mass. -/
theorem Z_family (D : Bool) (m k l : ℕ) (r p b : ℝ) :
    Z D ((1/2 : ℝ)^k) m k l r p b =
      ∑ V ∈ Partition.family m k, actual r p b V ^ l :=
  Z_family_sum D m k fun V => actual r p b V ^ l

/-- Fair-law specialization, including impossible indices via the zero
convention in the signed Stirling number. -/
theorem fair_Z_all (D : Bool) (m k l : ℕ) :
    Z D ((1/2 : ℝ)^k) m k l 0 (1/2) (1/2) =
      (Partition.A k m : ℝ) * (1/2 : ℝ)^(k*l) := by
  rw [Z_family, ← Partition.card_family, pow_mul, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun V hV => ?_
  exact congrArg (· ^ l) ((Core.column_fair V).trans (fair_family hV))

/-- The leading fair-law coefficient on either grid is a signed Stirling number. -/
theorem fair_Z_grid (D : Bool) (m k l : ℕ) (hk : k ≤ m) :
    Z D ((1/2 : ℝ)^k) m k l 0 (1/2) (1/2) =
      (2 : ℝ)^k * (Nat.stirlingSecond m (m-k) : ℝ) * (1/2 : ℝ)^(k*l) := by
  rw [fair_Z_all, Partition.A, ite_eq_left hk, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- The sign-grid formula for fair sign arrays. -/
theorem fair_Z (m k l : ℕ) (hk : k ≤ m) :
    Z false ((1/2 : ℝ)^k) m k l 0 (1/2) (1/2) =
      (2 : ℝ)^k * (Nat.stirlingSecond m (m-k) : ℝ) * (1/2 : ℝ)^(k*l) :=
  fair_Z_grid false m k l hk

end FiniteMath.Boundary.Links
end
