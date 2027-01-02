module

public import Review.ExpansionProof.OneShapes
public import Review.ExpansionProof.OneSharp
public import Review.ExpansionProof.LinkMass

@[expose] public section

/-!
# Library facts for the concrete rectangle

The spaces with fair mass above 1/8 are separated from 1/8 by a fixed gap.
Lists of a single codimension have weight one. Signed copies exist in
every positive number of classes.
-/

noncomputable section
namespace FiniteMath.Boundary.RectExample

open Filter Module Finset Expansion
open scoped Classical

variable {m n k d : ℕ} {D : Bool} {θ : ℝ}

/-- Fair masses above a dyadic number stay a fixed distance away from it. -/
theorem fair_gap (h : ℕ) : ∃ S : ℕ, ∀ (m : ℕ) (V : Core.Space m),
    (1/2:ℝ)^h < fair V → (1/2:ℝ)^h + (1/2:ℝ)^S ≤ fair V := by
  obtain ⟨S, hS⟩ := exists_active_bound h
  refine ⟨S+h, fun m V hV => ?_⟩
  have hs := hS m V hV.le
  let U := Place.shrink (rfl : (active V).card = _) V
  have hU : fair U = fair V := Place.fair_shrink rfl V (Subset.refl _)
  rw [← hU] at hV ⊢
  have h2 : (0:ℝ) < 2^(active V).card := by positivity
  have hh : (0:ℝ) < 2^h := by positivity
  have hN : 2^(active V).card + 1 ≤ (Core.accepted U).card * 2^h := by
    rw [fair, one_div_pow, div_lt_div_iff₀ hh h2, one_mul] at hV
    exact_mod_cast hV
  have hN' : (2:ℝ)^(active V).card + 1 ≤ (Core.accepted U).card * 2^h := by exact_mod_cast hN
  have hle : (1/2:ℝ)^(S+h) ≤ (1/2)^((active V).card+h) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  refine (add_le_add_right hle _).trans ?_
  rw [fair, one_div_pow, one_div_pow, pow_add, le_div_iff₀ h2]
  calc _ = ((2:ℝ)^(active V).card + 1) / 2^h := by field_simp
    _ ≤ _ := by rwa [div_le_iff₀ hh]

theorem fair_le (V : Core.Space m) (hV : finrank ℝ V + k ≤ m) : fair V ≤ (1/2:ℝ)^k := by
  by_contra! h
  have hd := codim_le_of_le_fair h.le
  have hc := Core.card_le V
  rw [fair, one_div_pow, div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at h
  have h' : 2^m < (Core.accepted V).card * 2^k := by exact_mod_cast h
  have := h'.trans_le (Nat.mul_le_mul_right _ hc)
  rw [← pow_add, Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at this
  omega

/-- A codimension-d space with fair mass above half the pivot bound is
spanned by its sign vectors, so it is closed on both grids. -/
theorem closed_of_half {V : Core.Space m} (hd : finrank ℝ V + d = m)
    (hV : (1/2:ℝ)^(d+1) < fair V) (D : Bool) : closed D V := by
  have hs : Core.signSpan V = V := by
    apply Core.span_eq_of_strict
    rw [fair, one_div_pow, div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hV
    have h : 2^m < (Core.accepted V).card * 2^(d+1) := by exact_mod_cast hV
    have he : 2^m = 2^finrank ℝ V * 2^d := by rw [← pow_add, hd]
    rw [he, pow_succ, mul_comm (2^d), ← mul_assoc] at h
    have := Nat.lt_of_mul_lt_mul_right h
    omega
  exact le_antisymm (gridSpan_le D V) (hs.ge.trans (signSpan_le_grid D V))

/-- Above half the pivot bound the list has only exact codimension and
each space has weight one. -/
theorem Z_exact (hθ : (1/2:ℝ)^(d+1) < θ) (hθ' : ∀ V : Core.Space m, (1/2:ℝ)^(d+1) < fair V → θ ≤ fair V)
    (D : Bool) : ∃ L : Finset (Core.Space m),
      (∀ V, V ∈ L ↔ finrank ℝ V + d = m ∧ (1/2:ℝ)^(d+1) < fair V) ∧
      ∀ (l : ℕ) (r p b : ℝ), Z D θ m d l r p b = ∑ V ∈ L, actual r p b V ^ l := by
  have hdim (i : Witness D θ m d) : finrank ℝ (space i) + d = m := by
    obtain ⟨_, h, _⟩ := OneSide.strict_cutoff_support hθ i
    have := (space_listed i).2.1
    omega
  have hw (i : Witness D θ m d) : w i = 1 := by
    have he : univ.filter (fun j => j < i) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun j hj => ?_
      have hlt : space i < space j := (mem_filter.mp hj).2
      have := Submodule.finrank_lt_finrank_of_lt hlt
      have := hdim i
      have := hdim j
      omega
    rw [w_rec, he, sum_empty, sub_zero]
  refine ⟨(univ : Finset (Witness D θ m d)).image space, fun V => ?_, fun l r p b => ?_⟩
  · rw [mem_image]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact ⟨hdim i, hθ.trans_le (space_listed i).2.2⟩
    · rintro ⟨hd, hf⟩
      exact ⟨OrderDual.toDual ⟨V, closed_of_half hd hf D, hd.le, hθ' V hf⟩, mem_univ _, rfl⟩
  · rw [sum_image space_injective.injOn, Z]
    exact sum_congr rfl fun i _ => by rw [hw, one_mul]

/-- Collect the last labels in one class. -/
theorem family_nonempty (h : d < n) : ∃ V, V ∈ Partition.family n d := by
  let C : Core.SignedCopy n (n-d) :=
    { block := fun i => ⟨min i (n-d-1), by omega⟩
      rep := Fin.castLE (Nat.sub_le n d)
      orient := fun _ => true
      block_rep := fun j => Fin.ext (by
        have := j.isLt
        simp only [Fin.val_castLE]
        omega)
      orient_rep := fun _ => rfl }
  exact ⟨C.space, Partition.mem_family.mpr ⟨_, C, by omega, rfl⟩⟩

theorem not_listed (hθ : (1/2:ℝ)^k < θ) (V : Core.Space m) : ¬ listed D θ k V := by
  intro h
  exact absurd (h.2.2.trans (fair_le V h.2.1)) (not_le.mpr hθ)

theorem listed_of_family {V : Core.Space n} (hV : V ∈ Partition.family n d) (hk : k ≤ d)
    (hθ : θ ≤ (1/2:ℝ)^d) (D : Bool) : listed D θ k V := by
  obtain ⟨hc, hd, hf⟩ := Links.listed_iff_family (D := D).mpr hV
  exact ⟨hc, by omega, hθ.trans hf⟩

end FiniteMath.Boundary.RectExample
end
