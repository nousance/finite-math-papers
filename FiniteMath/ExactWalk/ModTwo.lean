module

public import FiniteMath.ExactWalk.Partition

@[expose] public section

/-!
# Lifting parity independence and counting visible masks

Any integral relation on a parity-independent family has even coefficients.
Dividing by two gives another relation, forcing each coefficient to vanish.

Two hits have equal normalized bit sums. On taking their difference modulo
two, the visible mask gives an element of the residual parity span.
Its middle block and that element determine the entire visible mask.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {I N J : Type} [Fintype I] [Fintype J] {k r n : ℕ}
variable {A : Matrix N I ℚ} {b : N → ℚ} {a : I → Fin k → ℤ}
variable {e : Split I k r n} {μ : (Visible k r → Bit) → ℝ}

private lemma reduce_relation {v : J → Fin k → ℤ} {c : J → ℤ}
    (h : ∑ j, c j • v j = 0) :
    ∑ j, (c j : Bit) • (residue 2 ∘ v) j = 0 := by
  have hr := congrArg (residue 2) h
  simpa only [map_sum, map_zsmul, map_zero, Function.comp_apply,
    Int.cast_smul_eq_zsmul] using hr

private lemma halve_relation {v : J → Fin k → ℤ} {c : J → ℤ}
    (h : ∑ j, (2 * c j) • v j = 0) : ∑ j, c j • v j = 0 := by
  simp_rw [mul_smul, ← Finset.smul_sum] at h
  exact (smul_eq_zero.mp h).resolve_left (by decide)

/-- Linear independence after reduction modulo two excludes all nonzero
integer relations. The descent uses just one coefficient at a time. -/
theorem integral_independent {v : J → Fin k → ℤ}
    (hv : LinearIndependent Bit (residue 2 ∘ v)) : LinearIndependent ℤ v := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc i
  induction h : (c i).natAbs using Nat.strong_induction_on generalizing c with
  | ind m ih =>
    by_cases hz : c i = 0
    · exact hz
    have hd (j : J) : (2 : ℤ) ∣ c j := by
      have h0 := Fintype.linearIndependent_iff.mp hv _ (reduce_relation hc) j
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
    choose d hd using hd
    have hd0 : ∑ j, d j • v j = 0 := by
      apply halve_relation
      simpa only [← hd] using hc
    have hlt : (d i).natAbs < m := by
      have := hd i
      omega
    rw [hd i, ih _ hlt d hd0 rfl, mul_zero]

/-- Independence of any list of distinct parity columns transfers to the
corresponding columns of the original rational matrix. -/
theorem independent_of_parity
    (hrel : ∀ c : I → ℤ, (∑ i, c i • a i) = 0 ↔ A.mulVec (fun i => (c i : ℚ)) = 0)
    (u : J → I) (hu : Function.Injective u)
    (h : LinearIndependent Bit (residue 2 ∘ a ∘ u)) :
    LinearIndependent ℚ (fun j => A.col (u j)) := by
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc
  let C := Function.extend u c 0
  have compress {V : Type} [AddCommGroup V] (v : I → V) :
      ∑ j, c j • v (u j) = ∑ i, C i • v i := by
    exact Fintype.sum_of_injective u hu _ _
      (by simp +contextual [C]) (by simp [C, hu.extend_apply])
  have hC : (∑ i, C i • a i) = 0 := by
    apply (hrel C).mpr
    rw [Matrix.mulVec_eq_sum]
    simp only [op_smul_eq_smul, Int.cast_smul_eq_zsmul]
    exact (compress A.col).symm.trans hc
  exact Fintype.linearIndependent_iff.mp (integral_independent (v := a ∘ u) h) c
    ((compress a).trans hC)

/-- Both visible blocks are independent over the original rational field. -/
theorem independent_blocks
    (hrel : ∀ c : I → ℤ, (∑ i, c i • a i) = 0 ↔ A.mulVec (fun i => (c i : ℚ)) = 0)
    (hE : LinearIndependent Bit (left e (residue 2 ∘ a)))
    (hF : LinearIndependent Bit (middle e (residue 2 ∘ a))) :
    LinearIndependent ℚ (fun i : Fin k => A.col (index e (.inl i))) ∧
    LinearIndependent ℚ (fun i : Fin r => A.col (index e (.inr i))) :=
  ⟨independent_of_parity hrel (index e ∘ Sum.inl) ((index_inj e).comp Sum.inl_injective) hE,
    independent_of_parity hrel (index e ∘ Sum.inr) ((index_inj e).comp Sum.inr_injective) hF⟩

/-- A parity basis of the residual columns lifts to an independent
family in the rational residual matrix. -/
theorem parityRank_le_residual_rank
    (hrel : ∀ c : I → ℤ, (∑ i, c i • a i) = 0 ↔ A.mulVec (fun i => (c i : ℚ)) = 0)
    (e : Split I k r n) : parityRank a e ≤ (residual A e).rank := by
  obtain ⟨L, u, hu, hspan, hind⟩ :=
    exists_linearIndependent' Bit (right e (residue 2 ∘ a))
  let := Fintype.ofInjective u hu
  have hr : Function.Injective (rest e) :=
    e.injective.comp (Sum.inr_injective.comp Sum.inr_injective)
  have hq : LinearIndependent ℚ ((residual A e).col ∘ u) :=
    independent_of_parity hrel (rest e ∘ u) (hr.comp hu) hind
  rw [parityRank, ← hspan, finrank_span_eq_card hind, ← finrank_span_eq_card hq,
    ← Matrix.finrank_span_range_col]
  have := Module.Finite.span_of_finite ℚ (Set.finite_range (residual A e).col)
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  exact Set.range_comp_subset_range _ _

private lemma hits_mask_zero
    (hrel : ∀ c : I → ℤ, (∑ i, c i • a i) = 0 ↔ A.mulVec (fun i => (c i : ℚ)) = 0)
    {x y : I → Bit} (hx : hits A b x) (hy : hits A b y) :
    bitSum (residue 2 ∘ a) (x + y) = 0 := by
  have hs : (∑ i, (sign (x i) - sign (y i)) • a i) = 0 := by
    apply (hrel _).mpr
    unfold hits at hx hy
    have hd := sub_eq_zero.mpr (hx.trans hy.symm)
    rw [← Matrix.mulVec_sub] at hd
    simpa only [Int.cast_sub, Pi.sub_def] using hd
  have hz : (∑ i, ((x i).val - (y i).val : ℤ) • a i) = 0 := by
    apply halve_relation
    simpa only [sign, sub_sub_sub_cancel_right, ← mul_sub] using hs
  rw [bitSum_linear, Fintype.linearCombination_apply]
  simpa only [Int.cast_add, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_add_neg,
    ZMod.neg_eq_self_mod_two, Pi.add_apply] using reduce_relation hz

private def visibleSum (e : Split I k r n) (v : I → Fin k → Bit)
    (x : Visible k r → Bit) :=
  bitSum (left e v) (x ∘ Sum.inl) + bitSum (middle e v) (x ∘ Sum.inr)

private lemma visibleSum_mem (e : Split I k r n) (v : I → Fin k → Bit)
    {x : I → Bit} (hx : bitSum v x = 0) :
    visibleSum e v (x ∘ index e) ∈ Submodule.span Bit (Set.range (right e v)) := by
  have hs := split_bitSum e v (left e x) (middle e x) (right e x)
  have he : assemble e (left e x, middle e x, right e x) = x :=
    (assemble e).apply_symm_apply x
  rw [he, hx, ← add_assoc] at hs
  change bitSum (left e v) (left e x) + bitSum (middle e v) (middle e x) ∈ _
  rw [eq_neg_of_add_eq_zero_left hs.symm]
  apply Submodule.neg_mem
  rw [bitSum_linear, ← Fintype.range_linearCombination]
  exact LinearMap.mem_range_self _ _

private lemma mask_mem
    (hrel : ∀ c : I → ℤ, (∑ i, c i • a i) = 0 ↔ A.mulVec (fun i => (c i : ℚ)) = 0)
    (hsupp : supported A b e μ) {z : Visible k r → Bit} (hz : z ∈ masks μ) :
    visibleSum e (residue 2 ∘ a) z ∈
      Submodule.span Bit (Set.range (right e (residue 2 ∘ a))) := by
  simp only [masks, mem_image, Prod.exists, mem_product, mem_filter, mem_univ, true_and] at hz
  obtain ⟨u, v, ⟨hu, hv⟩, rfl⟩ := hz
  obtain ⟨x, hx, hxu⟩ := hsupp u hu
  obtain ⟨y, hy, hyv⟩ := hsupp v hv
  rw [← hxu, ← hyv]
  exact visibleSum_mem e (residue 2 ∘ a) (x := x + y) (hits_mask_zero hrel hx hy)

/-- The middle block takes at most 2^r values. For each such value the
first block is determined by a vector of the residual parity span. -/
theorem card_masks_le
    (hrel : ∀ c : I → ℤ, (∑ i, c i • a i) = 0 ↔ A.mulVec (fun i => (c i : ℚ)) = 0)
    (hE : LinearIndependent Bit (left e (residue 2 ∘ a)))
    (hsupp : supported A b e μ) :
    (masks μ).card ≤ 2 ^ (r + parityRank a e) := by
  let v := residue 2 ∘ a
  let S := Submodule.span Bit (Set.range (right e v))
  let encode : ↥(masks μ) → (Fin r → Bit) × S :=
    fun z => (z.val ∘ Sum.inr, ⟨visibleSum e v z, mask_mem hrel hsupp z.property⟩)
  have hinj : Function.Injective encode := by
    intro x y heq
    have hF : x.val ∘ Sum.inr = y.val ∘ Sum.inr := congrArg Prod.fst heq
    have hS : visibleSum e v x = visibleSum e v y :=
      congrArg (fun z => z.2.val) heq
    unfold visibleSum at hS
    rw [hF] at hS
    have hL := bitSum_injective hE (add_right_cancel hS)
    apply Subtype.ext
    funext j
    cases j with
    | inl i => exact congrFun hL i
    | inr i => exact congrFun hF i
  have hcard : Fintype.card S = 2 ^ parityRank a e := by
    rw [Fintype.card_congr (Module.finBasis Bit S).equivFun.toEquiv,
      Fintype.card_fun, Fintype.card_fin, show Fintype.card Bit = 2 from ZMod.card 2]
    rfl
  have h := Fintype.card_le_of_injective encode hinj
  rw [Fintype.card_coe, Fintype.card_prod, hcard, Fintype.card_fun,
    Fintype.card_fin, show Fintype.card Bit = 2 from ZMod.card 2, ← pow_add] at h
  exact h

end LazyWalk.Exact
