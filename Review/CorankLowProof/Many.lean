module

public import Review.CorankLowProof.Forms
public import Review.CorankLowProof.Rank

@[expose] public section

/-! # Tables with many rows -/

noncomputable section
namespace CorankLow

open Finset Matrix
open scoped Classical

variable {a b r : ℕ}

/-- A vector with four entries `±1` and zeros elsewhere is a relation. -/
theorem exists_rel {w : Fin b → ℝ} {S : Finset (Fin b)} (hS : #S = 4) (h : ∀ x ∈ S, Sign (w x))
    (h0 : ∀ x ∉ S, w x = 0) : ∃ τ ∈ rels b, rv τ = w := by
  refine ⟨(S, fun x => if x ∈ S then bitOf (w x) else false), mem_filter.2 ⟨mem_univ _, hS,
    fun x hx => by simp [hx]⟩, funext fun x => ?_⟩
  by_cases hx : x ∈ S
  · simp [rv, hx, sg_bitOf (h x hx)]
  · simp [rv, hx, h0 x hx]

/-- With more than `5/8` of the possible rows there is one column more than the rank, and a
relation between four columns. -/
theorem many {T : Fin a → Fin b → Bool} (rows : Distinct T) (cols : Distinct (tr T))
    (rk : (mat T).rank = r) (hb : r < b) (ha : 5 * 2^r < 16 * a) :
    b = r + 1 ∧ ∃ τ ∈ rels b, ∀ i, T i ∈ Wr τ := by
  -- independent columns
  obtain ⟨B, hB, hs, hc⟩ := exists_basis (univ.image (tr T))
  have sp : spanOf (univ.image (tr T)) = Submodule.span ℝ (Set.range fun j => vec (tr T j)) := by
    unfold spanOf; congr 1; ext z; simp
  have hr : #B = r := by rw [hc, sp, ← rank_rows, rank_tr, rk]
  let e := (B.equivFinOfCardEq hr).symm
  have pick (k : Fin r) : ∃ j, tr T j = (e k).1 := by
    obtain ⟨j, -, hj⟩ := mem_image.1 (hB (e k).2)
    exact ⟨j, hj⟩
  choose ι hι using pick
  have ιinj : Function.Injective ι := fun k l h => by
    refine e.injective (Subtype.ext ?_)
    rw [← hι, ← hι, h]
  have comb (j : Fin b) : ∃ c : Fin r → ℝ, ∀ i, c ⬝ᵥ vec (fun k => T i (ι k)) = sg (T i j) := by
    have m : vec (tr T j) ∈ Submodule.span ℝ (Set.range fun k => vec (tr T (ι k))) := by
      have : vec (tr T j) ∈ spanOf B := hs ▸ mem_spanOf (mem_image_of_mem _ (mem_univ j))
      refine (Submodule.span_mono ?_ : spanOf B ≤ _) this
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨k, hk⟩ := e.surjective ⟨v, hv⟩
      exact ⟨k, by simp only [hι, hk]⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 m
    refine ⟨c, fun i => ?_⟩
    have := congrFun hc i
    rw [Finset.sum_apply] at this
    exact this
  choose c hc' using comb
  let f : Bool × Fin a → Col r := fun z k => xor z.1 (T z.2 (ι k))
  have fdot (z) (j) : c j ⬝ᵥ vec (f z) = sg z.1 * sg (T z.2 j) := by
    change c j ⬝ᵥ vec (fun k => xor z.1 (T z.2 (ι k))) = _
    rw [sg_smul, dotProduct_smul, hc', smul_eq_mul]
  have b0 : 0 < b := by omega
  have finj : Function.Injective f := by
    rintro ⟨t, i⟩ ⟨t', i'⟩ h
    have h1 (j) : xor t (T i j) = xor t' (T i' j) := sg_inj <| by
      rw [sg_xor, sg_xor]
      have := (fdot (t, i) j).symm.trans ((congrArg (fun v => c j ⬝ᵥ vec v) h).trans (fdot (t', i') j))
      exact this
    have ii : i = i' := rows _ _ (same_iff.2 ⟨xor t t', fun j => by
      have := h1 j
      revert this
      cases t <;> cases t' <;> cases T i j <;> cases T i' j <;> decide⟩)
    subst ii
    have := h1 ⟨0, b0⟩
    have : t = t' := by simpa using this
    rw [this]
  let A : Finset (Col r) := univ.image f
  have cA : #A = 2 * a := by
    rw [card_image_of_injective _ finj]; simp
  have hA : 5 * 2^r < 8 * #A := by omega
  have sA (j) : ∀ v ∈ A, Sign (c j ⬝ᵥ vec v) := fun v hv => by
    obtain ⟨z, -, rfl⟩ := mem_image.1 hv
    rw [fdot, ← sg_xor]
    exact sg_or _
  have out {j : Fin b} (hj : ∀ k, ι k ≠ j) : ∃ S : Finset (Fin r), #S = 3 ∧
      ∃ s : Col r, c j = fun k => if k ∈ S then sg (s k) else 0 := by
    refine form hA (sA j) fun k t ht => hj k (cols _ _ (same_iff.2 ⟨t, fun i => sg_inj ?_⟩))
    have := hc' j i
    rw [ht, smul_dotProduct, single_one_dotProduct, smul_eq_mul] at this
    change sg (T i (ι k)) = sg (xor t (T i j))
    rw [sg_xor, ← this]
    change sg (T i (ι k)) = sg t * (sg t * sg (T i (ι k)))
    linear_combination -sg (T i (ι k)) * sg_sq t
  let O := univ.filter fun j => ∀ k, ι k ≠ j
  have one : #O ≤ 1 := by
    refine card_le_one.2 fun j hj j' hj' => ?_
    obtain ⟨S, hS, s, hs⟩ := out (mem_filter.1 hj).2
    obtain ⟨S', hS', s', hs'⟩ := out (mem_filter.1 hj').2
    obtain ⟨rfl, t, ht⟩ := two_forms hS hS' (e := s) (e' := s') hA
      (fun v hv => hs ▸ sA j v hv) (fun v hv => hs' ▸ sA j' v hv)
    have cc : c j = sg t • c j' := by
      rw [hs, hs']
      funext k
      by_cases hk : k ∈ S
      · simp [hk, ht k hk]
      · simp [hk]
    refine cols _ _ (same_iff.2 ⟨t, fun i => sg_inj ?_⟩)
    change sg (T i j) = sg (xor t (T i j'))
    rw [sg_xor, ← hc' j, ← hc' j', cc, smul_dotProduct, smul_eq_mul]
  have tot : b ≤ r + #O := by
    have : (univ : Finset (Fin b)) ⊆ univ.image ι ∪ O := fun j _ => by
      by_cases h : ∃ k, ι k = j
      · obtain ⟨k, rfl⟩ := h
        exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
      · push Not at h
        exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
    have := (card_le_card this).trans (card_union_le _ _)
    rw [card_image_of_injective _ ιinj] at this
    simpa using this
  refine ⟨by omega, ?_⟩
  obtain ⟨j, hj⟩ : O.Nonempty := card_pos.1 (by omega)
  have hj := (mem_filter.1 hj).2
  obtain ⟨S, hS, s, hs⟩ := out hj
  let w : Fin b → ℝ := Pi.single j 1 - ∑ k ∈ S, sg (s k) • Pi.single (ι k) 1
  have wι (k : Fin r) : w (ι k) = -(if k ∈ S then sg (s k) else 0) := by
    simp only [w, Pi.sub_apply, Pi.single_eq_of_ne (hj k), Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, zero_sub, neg_inj]
    split_ifs with hk
    · rw [sum_eq_single k]
      · simp
      · intro l _ hl
        rw [Pi.single_eq_of_ne (fun h => hl (ιinj h).symm), mul_zero]
      · exact fun h => absurd hk h
    · refine sum_eq_zero fun l hl => ?_
      rw [Pi.single_eq_of_ne (fun h => hk (by rw [ιinj h]; exact hl)), mul_zero]
  have wj : w j = 1 := by
    simp only [w, Pi.sub_apply, Pi.single_eq_same, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_eq_zero fun l _ => ?_, sub_zero]
    rw [Pi.single_eq_of_ne (hj l).symm, mul_zero]
  obtain ⟨τ, hτ, e⟩ := exists_rel (w := w) (S := insert j (S.image ι)) (by
      rw [card_insert_of_notMem, card_image_of_injective _ ιinj, hS]
      intro h
      obtain ⟨k, -, hk⟩ := mem_image.1 h
      exact hj k hk) (fun x hx => by
      rcases mem_insert.1 hx with rfl | hx
      · rw [wj]; exact Or.inl rfl
      · obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
        rw [wι, ite_eq_left hk]
        exact Sign.neg (sg_or _)) (fun x hx => by
      rw [mem_insert, not_or] at hx
      by_cases h : ∃ k, ι k = x
      · obtain ⟨k, rfl⟩ := h
        rw [wι, ite_eq_right fun hk => hx.2 (mem_image_of_mem _ hk), neg_zero]
      · push Not at h
        have : x ∈ O := mem_filter.2 ⟨mem_univ _, h⟩
        exact absurd (card_le_one.1 one x this j (mem_filter.2 ⟨mem_univ _, hj⟩)) hx.1)
  refine ⟨τ, hτ, fun i => mem_Wr.2 ?_⟩
  rw [e]
  have h1 := hc' j i
  rw [hs, dotProduct] at h1
  simp only [w, sub_dotProduct, single_one_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  change sg (T i j) - ∑ k ∈ S, sg (s k) * sg (T i (ι k)) = 0
  rw [← h1]
  simp only [ite_mul, zero_mul]
  rw [sum_ite_mem, univ_inter]
  exact sub_self _

end CorankLow
