module

public import Review.BinaryProductProof.SpanningAnswer
public import Review.BinaryProductProof.SpanningGaps
public import Review.BinaryProductProof.SpanningRankFiveSquares
public import Review.BinaryProductProof.SpanningRankFiveWeight
public import Review.BinaryProductProof.SpanningRankRestWeight
public import Review.BinaryProductProof.SpanningRankSixSquares
public import Review.BinaryProductProof.SpanningRankSixWeight
public import Review.BinaryProductProof.SpanningRankSixOne
public import Review.BinaryProductProof.SpanningRankSixOneWeight
public import Review.BinaryProductProof.SpanningRankSixZeroTwo

@[expose] public section

/-! # What square counts determine -/

noncomputable section
namespace SignProjection.Spanning.Tables

open Finset
open scoped Nat

/-- The occupied cells of a listed table. -/
def occupied (T : List (ℕ × ℕ × ℕ)) : Set (ℕ × ℕ) := {c | entry T c.1 c.2 ≠ 0}

/-- The symmetric rational tables that vanish outside `E`. -/
def onCells (E : Set (ℕ × ℕ)) : Submodule ℚ (ℕ → ℕ → ℚ) where
  carrier := {f | (∀ i j, f i j = f j i) ∧ ∀ i j, (i, j) ∉ E → f i j = 0}
  add_mem' h k := ⟨fun i j => by simp only [Pi.add_apply]; rw [h.1, k.1],
    fun i j z => by simp only [Pi.add_apply]; rw [h.2 i j z, k.2 i j z, add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  smul_mem' c f h := ⟨fun i j => by simp only [Pi.smul_apply]; rw [h.1],
    fun i j z => by simp only [Pi.smul_apply]; rw [h.2 i j z, smul_zero]⟩

theorem onCells_eq (T : List (ℕ × ℕ × ℕ)) : onCells (occupied T) = tables T := by
  ext f
  change (_ ∧ _) ↔ (_ ∧ _)
  simp only [occupied, Set.mem_ofPred_eq, not_not]

/-- The cells whose smaller index is `d + s` and whose larger index is at most `W[s]`. -/
def stairs (d : ℕ) (W : List ℕ) : Set (ℕ × ℕ) :=
  {c | ∃ s < W.length, min c.1 c.2 = d+s ∧ max c.1 c.2 ≤ W.getD s 0}

theorem stairs_eq {d : ℕ} {T : List (ℕ × ℕ × ℕ)} {W : List ℕ} {B : List (ℕ × ℕ)}
    (h : covers d T W B = true)
    (h' : (T.all fun t => Nat.ble d t.1 && Nat.blt (t.1-d) W.length && Nat.ble t.2.1 (W.getD (t.1-d) 0)) = true) :
    stairs d W = occupied T := by
  ext ⟨i, j⟩
  constructor
  · rintro ⟨s, hs, e1, e2⟩
    simp only at e1 e2
    rw [covers, Bool.and_eq_true, List.all_eq_true] at h
    have h := h.1 s (List.mem_range.mpr hs)
    rw [Bool.and_eq_true, List.all_eq_true] at h
    have h := h.2 (max i j) (List.mem_range.mpr (by omega))
    rw [Bool.or_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
    have ne : entry T (min i j) (max i j) ≠ 0 := by
      rcases h with h | h
      · omega
      · exact fun e => by rw [← e1, e] at h; exact absurd h (by decide)
    change entry T i j ≠ 0
    rcases le_total i j with l | l
    · rwa [min_eq_left l, max_eq_right l] at ne
    · rwa [min_eq_right l, max_eq_left l, entry_symm] at ne
  · intro ne
    obtain ⟨t, ht, e1, e2⟩ := entry_mem ne
    have h := List.all_eq_true.mp h' t ht
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.ble_eq] at h
    exact ⟨t.1-d, h.1.2, by simp only; omega, by simp only; omega⟩

theorem stairs5 : stairs 5 [31, 23, 19, 17, 16, 13, 12] = occupied table5 :=
  stairs_eq covers5 (by decide +kernel)

theorem stairs6 : stairs 6 [63, 47, 39, 35, 33, 32, 25, 24, 21, 20, 19, 19] = occupied table6 :=
  stairs_eq covers6 (by decide +kernel)

theorem positions (i j : ℕ) :
    (entry table5 i j ≠ 0 ↔ (i, j) ∈ stairs 5 [31, 23, 19, 17, 16, 13, 12]) ∧
    (entry table6 i j ≠ 0 ↔ (i, j) ∈ stairs 6 [63, 47, 39, 35, 33, 32, 25, 24, 21, 20, 19, 19]) := by
  rw [stairs5, stairs6]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem entry_filter (T : List (ℕ × ℕ × ℕ)) (k i j : ℕ) :
    entry (T.filter fun t => Nat.blt k t.1) i j = if k < min i j then entry T i j else 0 := by
  induction T with
  | nil => simp [entry]
  | cons t T ih =>
    by_cases h : k < t.1
    · rw [List.filter_cons_of_pos (by exact Nat.blt_eq.mpr h), entry, entry, ih]
      by_cases e : t.1 = min i j ∧ t.2.1 = max i j
      · rw [ite_eq_left e, ite_eq_left e, ite_eq_left (by omega)]
      · rw [ite_eq_right e, ite_eq_right e]
    · rw [List.filter_cons_of_neg (by rw [Nat.blt_eq]; exact h), ih, entry]
      by_cases e : k < min i j
      · rw [ite_eq_left e, ite_eq_left e, ite_eq_right (by omega)]
      · rw [ite_eq_right e, ite_eq_right e]

/-! ## The observations of the actual table -/

theorem gap_counts (d g n : ℕ) : gapMap g (fun i j => (basics d i j : ℚ)) n =
    ({M : Matrix (Fin n) (Fin (n+g)) ℝ | Binary M ∧ M.rank = d}.ncard : ℚ) := by
  rw [labels]; push_cast; rfl

theorem sum_shift {A : Type*} [AddCommMonoid A] (N : ℕ) (x : ℕ → A) :
    ∑ a ∈ Icc 1 N, x a = ∑ i ∈ range N, x (i+1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

theorem weight_counts {n : ℕ} (d : ℕ) {μ : Submodule ℝ (Fin n → ℝ) → ℤ} (hμ : Mobius μ) :
    weightMap d (fun i j => (basics d i j : ℚ)) n =
      ((∑ᶠ V ∈ {V | Flat V ∧ Module.finrank ℝ V = d}, |μ V| : ℤ) : ℚ) := by
  rw [first_total d hμ, sum_shift]
  change ∑ i ∈ range (n+1), ∑ j ∈ range (2^n), _ = _
  refine sum_congr rfl fun i hi => ?_
  rw [sum_shift]
  refine sum_congr rfl fun j _ => ?_
  have hi := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have total : (basics d i j : ℚ) = ∑ q ∈ Icc 1 (2^n), (J d (i+1) (j+1) q : ℚ) := by
    rw [(refinement d i j).1, Nat.cast_sum]
    refine sum_subset (Icc_subset_Icc (by omega) (Nat.pow_le_pow_right (by norm_num) hi)) fun q _ hq => ?_
    by_contra no
    exact hq (mem_Icc.mpr ((refinement d i j).2 q fun z => no (by rw [z, Nat.cast_zero])))
  change _ * ((-1)^(j+d) * (basics d i j : ℚ) / (j ! : ℚ)) = _
  rw [total, mul_sum, div_eq_mul_inv, sum_mul, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  have sign : (-1 : ℚ)^(j+1+(d+1)) = (-1)^(j+d) := by
    rw [show j+1+(d+1) = (j+d)+2 by omega, pow_add]; norm_num
  rw [Nat.add_sub_cancel, sign, div_eq_mul_inv]

/-! ## Maps with the same kernel -/

section kernels
variable {U V W : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]

theorem image_kernel (f : U →ₗ[ℚ] V) (S : Submodule ℚ U) [FiniteDimensional ℚ S] :
    Module.finrank ℚ (S.map f) + Module.finrank ℚ (S ⊓ LinearMap.ker f : Submodule ℚ U) = Module.finrank ℚ S := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  have e : LinearMap.ker (f.domRestrict S) = (LinearMap.ker f).comap S.subtype := rfl
  rw [LinearMap.range_domRestrict, e, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h
  exact h

theorem same_rank {f : U →ₗ[ℚ] V} {g : U →ₗ[ℚ] W} (h : LinearMap.ker f = LinearMap.ker g) (S : Submodule ℚ U)
    [FiniteDimensional ℚ S] : Module.finrank ℚ (S.map f) = Module.finrank ℚ (S.map g) := by
  have h1 := image_kernel f S
  have h2 := image_kernel g S
  rw [h] at h1
  omega

end kernels

theorem mem_observe {d : ℕ} {O : List Obs} {f : ℕ → ℕ → ℚ} :
    f ∈ LinearMap.ker (observe d O) ↔ ∀ o ∈ O, o.map d f = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h o ho
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ho
    exact congrFun h ⟨k, hk⟩
  · intro h
    funext i
    exact h _ (List.getElem_mem _)

theorem one_kernel (d : ℕ) (o : Obs) : LinearMap.ker (observe d [o]) = LinearMap.ker (o.map d) := by
  ext f
  rw [mem_observe, LinearMap.mem_ker]
  simp

theorem two_kernel (d : ℕ) (o o' : Obs) :
    LinearMap.ker (observe d [o, o']) = LinearMap.ker ((o.map d).prod (o'.map d)) := by
  ext f
  rw [mem_observe, LinearMap.mem_ker, LinearMap.prod_apply, Function.prod, Prod.mk_eq_zero]
  simp

theorem three_kernel (d : ℕ) (o o' o'' : Obs) :
    LinearMap.ker (observe d [o, o', o'']) = LinearMap.ker ((o.map d).prod ((o'.map d).prod (o''.map d))) := by
  ext f
  rw [mem_observe, LinearMap.mem_ker, LinearMap.prod_apply, Function.prod, LinearMap.prod_apply, Function.prod,
    Prod.mk_eq_zero, Prod.mk_eq_zero]
  simp

/-! ## Theorem C -/

theorem ranks_five :
    Module.finrank ℚ (onCells (stairs 5 [31, 23, 19, 17, 16, 13, 12])) = 82 ∧
    Module.finrank ℚ ((onCells (stairs 5 [31, 23, 19, 17, 16, 13, 12])).map (gapMap 0)) = 65 ∧
    Module.finrank ℚ ((onCells (stairs 5 [31, 23, 19, 17, 16, 13, 12])).map ((gapMap 0).prod (weightMap 5))) = 76 ∧
    Module.finrank ℚ ((onCells (stairs 5 [31, 23, 19, 17, 16, 13, 12])).map ((gapMap 0).prod (gapMap 1))) = 82 := by
  rw [stairs5, onCells_eq]
  refine ⟨rankFiveOne.1, ?_, ?_, ?_⟩
  · exact (same_rank (one_kernel 5 (.gap 0)) _).symm.trans rankFiveSquares.2
  · exact (same_rank (two_kernel 5 (.gap 0) .weight) _).symm.trans rankFiveWeight.2
  · exact (same_rank (two_kernel 5 (.gap 0) (.gap 1)) _).symm.trans rankFiveOne.2

theorem ranks_six :
    Module.finrank ℚ (onCells (stairs 6 [63, 47, 39, 35, 33, 32, 25, 24, 21, 20, 19, 19])) = 251 ∧
    Module.finrank ℚ ((onCells (stairs 6 [63, 47, 39, 35, 33, 32, 25, 24, 21, 20, 19, 19])).map (gapMap 0)) = 169 ∧
    Module.finrank ℚ ((onCells (stairs 6 [63, 47, 39, 35, 33, 32, 25, 24, 21, 20, 19, 19])).map ((gapMap 0).prod (weightMap 6))) = 196 ∧
    Module.finrank ℚ ((onCells (stairs 6 [63, 47, 39, 35, 33, 32, 25, 24, 21, 20, 19, 19])).map ((gapMap 0).prod (gapMap 1))) = 247 ∧
    Module.finrank ℚ ((onCells (stairs 6 [63, 47, 39, 35, 33, 32, 25, 24, 21, 20, 19, 19])).map
      ((gapMap 0).prod ((gapMap 1).prod (weightMap 6)))) = 250 ∧
    Module.finrank ℚ ((onCells (stairs 6 [63, 47, 39, 35, 33, 32, 25, 24, 21, 20, 19, 19])).map ((gapMap 1).prod (gapMap 2))) = 251 ∧
    Module.finrank ℚ ((onCells (stairs 6 [63, 47, 39, 35, 33, 32, 25, 24, 21, 20, 19, 19])).map ((gapMap 0).prod (gapMap 2))) = 249 := by
  rw [stairs6, onCells_eq]
  refine ⟨rankSixTwo.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (same_rank (one_kernel 6 (.gap 0)) _).symm.trans rankSixSquares.2
  · exact (same_rank (two_kernel 6 (.gap 0) .weight) _).symm.trans rankSixWeight.2
  · exact (same_rank (two_kernel 6 (.gap 0) (.gap 1)) _).symm.trans rankSixOne.2
  · exact (same_rank (three_kernel 6 (.gap 0) (.gap 1) .weight) _).symm.trans rankSixOneWeight.2
  · exact (same_rank (two_kernel 6 (.gap 1) (.gap 2)) _).symm.trans rankSixTwo.2
  · exact (same_rank (two_kernel 6 (.gap 0) (.gap 2)) _).symm.trans rankSixZeroTwo.2

theorem weight_sign (f : ℕ → ℕ → ℚ) : weightMap 6 f = -weightMap 5 f := by
  funext n
  change ∑ i ∈ range (n+1), ∑ j ∈ range (2^n), _ = -∑ i ∈ range (n+1), ∑ j ∈ range (2^n), _
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by rw [show j+6 = (j+5)+1 by omega, pow_succ]; ring

/-- Fixing the cells with an index five leaves two degrees of freedom. -/
theorem fixed_five :
    Module.finrank ℚ (onCells {c ∈ stairs 5 [31, 23, 19, 17, 16, 13, 12] | c.1 ≠ 5 ∧ c.2 ≠ 5} ⊓
      LinearMap.ker ((gapMap 0).prod (weightMap 5)) : Submodule ℚ (ℕ → ℕ → ℚ)) = 2 := by
  rw [stairs5]
  have low : ∀ i j, entry table5 i j ≠ 0 → 5 ≤ min i j := by
    have all : (table5.all fun t => Nat.ble 5 t.1) = true := by decide +kernel
    intro i j h
    obtain ⟨t, ht, e, -⟩ := entry_mem h
    rw [← e]
    exact Nat.ble_eq.mp (List.all_eq_true.mp all t ht)
  have cells : {c ∈ occupied table5 | c.1 ≠ 5 ∧ c.2 ≠ 5} = occupied tableRest := by
    ext ⟨i, j⟩
    simp only [occupied, tableRest, Set.mem_ofPred_eq, entry_filter]
    constructor
    · rintro ⟨h, a, b⟩
      have := low i j h
      rwa [ite_eq_left (by omega)]
    · intro h
      split at h
      · exact ⟨h, by omega, by omega⟩
      · exact absurd rfl h
  have ker : LinearMap.ker ((gapMap 0).prod (weightMap 5)) = LinearMap.ker (observe 6 [.gap 0, .weight]) := by
    rw [two_kernel]
    ext f
    simp only [LinearMap.mem_ker, LinearMap.prod_apply, Function.prod, Prod.mk_eq_zero, Obs.map, weight_sign, neg_eq_zero]
  rw [cells, onCells_eq, ker]
  have h := image_kernel (observe 6 [.gap 0, .weight]) (tables tableRest)
  rw [rankRestWeight.1, rankRestWeight.2] at h
  omega

end SignProjection.Spanning.Tables
