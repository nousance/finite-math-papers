module

public import Review.SymmNamingProof.Minor
public import Review.SymmNamingProof.Index
public import Mathlib.RingTheory.Localization.Module

@[expose] public section

/-! # Coordinates in the difference lattice and the peeling step

A linear isomorphism `e : ℤ^d ≃ L_Y` gives a basis `vecs e` of the difference lattice.
`index_step` and `minor_step` replace the covolume computation of Lemma 7.2 by the largest
maximal minor. -/

noncomputable section
namespace FiniteMath.SymmNaming
open Finset Module
open scoped Classical Pointwise

variable {s d : ℕ}

/-- A sublattice of `ℤ^s` has integer coordinates. -/
theorem exists_frame (L : Submodule ℤ (Fin s → ℤ)) :
    ∃ d : ℕ, Nonempty ((Fin d → ℤ) ≃ₗ[ℤ] L) := by
  let b := Module.finBasis ℤ L
  exact ⟨_, ⟨b.equivFun.symm⟩⟩

/-- The basis vectors belonging to the coordinates `e`. -/
def vecs {L : Submodule ℤ (Fin s → ℤ)} (e : (Fin d → ℤ) ≃ₗ[ℤ] L) : Fin d → Fin s → ℤ :=
  fun k => (e (Pi.single k 1)).1

theorem frame_apply {L : Submodule ℤ (Fin s → ℤ)} (e : (Fin d → ℤ) ≃ₗ[ℤ] L) (v : Fin d → ℤ) :
    (e v).1 = ∑ k, v k • vecs e k := by
  have : v = ∑ k, v k • (Pi.single k (1:ℤ) : Fin d → ℤ) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [this]
  rw [map_sum, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]; rfl

theorem frame_coord {L : Submodule ℤ (Fin s → ℤ)} (e : (Fin d → ℤ) ≃ₗ[ℤ] L) (v : Fin d → ℤ)
    (i : Fin s) : (e v).1 i = ∑ k, v k * vecs e k i := by
  rw [frame_apply, Finset.sum_apply]; rfl

/-- Integer independence gives rational independence of the casts. -/
theorem cast_li {n : ℕ} (A : Fin d → Fin n → ℤ) (h : LinearIndependent ℤ A) :
    LinearIndependent ℚ fun k i => (A k i : ℚ) := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
  let φ : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℚ) :=
    { toFun := fun v i => (v i : ℚ)
      map_add' := fun v w => by funext i; simp
      map_smul' := fun c v => by funext i; simp }
  exact h.map' φ (LinearMap.ker_eq_bot.mpr fun v w e => by
    funext i; have : ((v i : ℤ) : ℚ) = w i := congrFun e i; exact_mod_cast this)

theorem vecs_li {L : Submodule ℤ (Fin s → ℤ)} (e : (Fin d → ℤ) ≃ₗ[ℤ] L) :
    LinearIndependent ℤ (vecs e) := by
  have h1 : LinearIndependent ℤ fun k : Fin d => (Pi.single k (1:ℤ) : Fin d → ℤ) := by
    have := (Pi.basisFun ℤ (Fin d)).linearIndependent
    convert this using 1
    funext k; simp
  have h2 := h1.map' e.toLinearMap (LinearEquiv.ker e)
  exact h2.map' L.subtype (Submodule.ker_subtype _)

theorem vecs_liQ {L : Submodule ℤ (Fin s → ℤ)} (e : (Fin d → ℤ) ≃ₗ[ℤ] L) :
    LinearIndependent ℚ fun k i => (vecs e k i : ℚ) := cast_li _ (vecs_li e)

/-- Adding one element of exponent `p` divides the index by at most `p`. -/
theorem index_add_one {G : Type} [AddCommGroup G] (p : ℕ) (hp : 0 < p) (H : AddSubgroup G)
    (hH : ∀ x, p • x ∈ H) (b : G) :
    H.index ≤ p * (H ⊔ AddSubgroup.zmultiples b).index := by
  rw [← AddSubgroup.relIndex_mul_index (le_sup_left : H ≤ H ⊔ AddSubgroup.zmultiples b),
    sup_comm, AddSubgroup.relIndex_sup_right]
  refine Nat.mul_le_mul_right _ ?_
  unfold AddSubgroup.relIndex
  rw [AddSubgroup.index_eq_card]
  have hf : Function.Surjective (fun i : Fin p =>
      (QuotientAddGroup.mk ((i:ℕ) • (⟨b, AddSubgroup.mem_zmultiples b⟩ : AddSubgroup.zmultiples b)) :
        AddSubgroup.zmultiples b ⧸ H.addSubgroupOf (AddSubgroup.zmultiples b))) := by
    intro q
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    have hp' : (0:ℤ) < p := by exact_mod_cast hp
    have h1 := Int.emod_nonneg n hp'.ne'
    have h2 := Int.emod_lt_of_pos n hp'
    refine ⟨⟨(n % p).toNat, by omega⟩, ?_⟩
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    have e : (((-(((n % p).toNat) • (⟨b, AddSubgroup.mem_zmultiples b⟩ : AddSubgroup.zmultiples b)) +
        ⟨n • b, hx⟩ : AddSubgroup.zmultiples b)) : G) = p • ((n / p) • b) := by
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, AddSubgroup.coe_nsmul]
      rw [← natCast_zsmul, ← natCast_zsmul, Int.toNat_of_nonneg h1, ← neg_smul, ← add_smul,
        ← mul_smul]
      congr 1
      have := Int.emod_add_mul_ediv n p
      linarith
    exact e ▸ hH _
  simpa using Nat.card_le_card_of_surjective _ hf

theorem index_add_many {G : Type} [AddCommGroup G] (p : ℕ) (hp : 0 < p) (h : ℕ)
    (H : AddSubgroup G) (hH : ∀ x, p • x ∈ H) (b : Fin h → G) :
    H.index ≤ p ^ h * (H ⊔ AddSubgroup.closure (Set.range b)).index := by
  induction h with
  | zero => simp [Set.range_eq_empty]
  | succ h ih =>
    have e1 := ih (fun k => b k.castSucc)
    have e2 := index_add_one p hp (H ⊔ AddSubgroup.closure (Set.range fun k : Fin h => b k.castSucc))
      (fun x => (le_sup_left : H ≤ _) (hH x)) (b (Fin.last h))
    have e3 : H ⊔ AddSubgroup.closure (Set.range fun k : Fin h => b k.castSucc) ⊔
        AddSubgroup.zmultiples (b (Fin.last h)) = H ⊔ AddSubgroup.closure (Set.range b) := by
      rw [sup_assoc, AddSubgroup.zmultiples_eq_closure, ← AddSubgroup.closure_union]
      congr 2
      ext x
      constructor
      · rintro (⟨k, rfl⟩ | h)
        · exact ⟨_, rfl⟩
        · exact ⟨_, h.symm⟩
      · rintro ⟨k, rfl⟩
        exact Fin.lastCases (Or.inr rfl) (fun j => Or.inl ⟨j, rfl⟩) k
    rw [e3] at e2
    calc _ ≤ _ := e1
      _ ≤ p^h * (p * _) := Nat.mul_le_mul_left _ e2
      _ = _ := by ring

theorem span_rat_of_int (W : Set (Fin d → ℤ)) (h : Submodule.span ℤ W = ⊤) :
    Submodule.span ℚ ((fun v k => (v k : ℚ)) '' W) = ⊤ := by
  have key : ∀ v ∈ Submodule.span ℤ W, (fun k => (v k : ℚ)) ∈
      Submodule.span ℚ ((fun (v : Fin d → ℤ) k => (v k : ℚ)) '' W) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => convert Submodule.zero_mem _ using 1
    | add x y _ _ hx hy =>
      convert Submodule.add_mem _ hx hy using 1; funext k; simp
    | smul c x _ hx =>
      convert Submodule.smul_mem _ (c:ℚ) hx using 1; funext k; simp
  rw [eq_top_iff]
  intro v _
  have : v = ∑ k, v k • (fun i => (((Pi.single k (1:ℤ) : Fin d → ℤ) i : ℤ) : ℚ)) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [this]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (key _ (h ▸ trivial))

/-- Independent vectors `c` in a subgroup `H` of exponent `p` are completed by `h` members of `W`
to an independent family; `[ℤ^n:H]` is at most `p^h` times the determinant of the family. -/
theorem complete_index {d' h : ℕ} (W : Set (Fin (d'+h) → ℤ))
    (hW : Submodule.span ℚ ((fun v k => (v k : ℚ)) '' W) = ⊤)
    (H : AddSubgroup (Fin (d'+h) → ℤ)) (p : ℕ) (hp : 0 < p) (hH : ∀ x, p • x ∈ H)
    (c : Fin d' → Fin (d'+h) → ℤ) (hc : LinearIndependent ℚ fun k i => (c k i : ℚ))
    (hcH : ∀ k, c k ∈ H) :
    ∃ C : Fin (d'+h) → Fin (d'+h) → ℤ, (LinearIndependent ℚ fun k i => (C k i : ℚ)) ∧
      (∀ k, C (Fin.castAdd h k) = c k) ∧ (∀ k, C (Fin.natAdd d' k) ∈ W) ∧
      ∃ M : Matrix (Fin (d'+h)) (Fin (d'+h)) ℤ, (∀ k, M k = C k) ∧ M.det ≠ 0 ∧
        H.index ≤ p ^ h * M.det.natAbs := by
  obtain ⟨E, hE, hE1, hE2⟩ := extend_fin _ hW _ hc h (by simp)
  choose w hw hw' using hE2
  let C : Fin (d'+h) → Fin (d'+h) → ℤ := Fin.append c w
  have hC1 : ∀ k, C (Fin.castAdd h k) = c k := fun k => Fin.append_left _ _ k
  have hC2 : ∀ k, C (Fin.natAdd d' k) = w k := fun k => Fin.append_right _ _ k
  have hCE : (fun k i => (C k i : ℚ)) = E := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · rw [hE1]; funext i; rw [hC1]
    · rw [← hw' j]; funext i; rw [hC2]
  let M : Matrix (Fin (d'+h)) (Fin (d'+h)) ℤ := Matrix.of C
  have hM : M.det ≠ 0 := det_ne_of_li M (by rw [← hCE] at hE; exact hE)
  refine ⟨C, by rw [hCE]; exact hE, hC1, fun k => by rw [hC2]; exact hw k, M, fun k => rfl, hM, ?_⟩
  refine (index_add_many p hp h H hH w).trans (Nat.mul_le_mul_left _ ?_)
  rw [← index_rows M hM]
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero (by rw [index_rows M hM]; exact Int.natAbs_ne_zero.mpr hM))
  apply AddSubgroup.index_dvd_of_le
  intro x hx
  have hx' : x ∈ Submodule.span ℤ (Set.range fun k => M k) := hx
  have hle : Submodule.span ℤ (Set.range fun k => M k) ≤
      AddSubgroup.toIntSubmodule (H ⊔ AddSubgroup.closure (Set.range w)) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · exact (le_sup_left : H ≤ _) (by change C _ ∈ H; rw [hC1]; exact hcH j)
    · refine (le_sup_right : AddSubgroup.closure (Set.range w) ≤ H ⊔ _) ?_
      change C _ ∈ _
      rw [hC2]; exact AddSubgroup.subset_closure ⟨j, rfl⟩
  exact hle hx'

/-- One peeling step: `H` a subgroup of `ℤ^d` of exponent `p`, `A'` independent vectors of the
lattice with coordinates in `H`; the lattice is generated over `ℚ` by vectors with entries in
`{-1,0,1}`. Then `[ℤ^d:H] a(A) ≤ (p n)^(d-d') a(A')` for `n ≥ d`. -/
theorem minor_step {L : Submodule ℤ (Fin s → ℤ)} (e : (Fin d → ℤ) ≃ₗ[ℤ] L) (p : ℕ) (hp : 0 < p)
    (W : Set (Fin d → ℤ)) (hW : Submodule.span ℚ ((fun v k => (v k : ℚ)) '' W) = ⊤)
    (hW1 : ∀ w ∈ W, ∀ i, |(e w).1 i| ≤ 1) (H : AddSubgroup (Fin d → ℤ)) (hH : ∀ x, p • x ∈ H)
    {d' : ℕ} (c : Fin d' → Fin d → ℤ) (hc : LinearIndependent ℚ fun k i => (c k i : ℚ))
    (hcH : ∀ k, c k ∈ H) (n : ℕ) (hn : d ≤ n) :
    d' ≤ d ∧ H.index * topMinor (vecs e) ≤
      (p * n) ^ (d - d') * topMinor (fun k => (e (c k)).1) := by
  have hle : d' ≤ d := card_le_of_li c hc
  refine ⟨hle, ?_⟩
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_sub_cancel_left]
  obtain ⟨C, -, hC1, hC2, M, hMC, hM, hidx⟩ := complete_index W hW H p hp hH c hc hcH
  -- minor part
  have hmin : M.det.natAbs * topMinor (vecs e) ≤ n ^ h * topMinor (fun k => (e (c k)).1) := by
    obtain ⟨f, hf⟩ := topMinor_attained _ (topMinor_pos _ (vecs_liQ e))
    have h1 := topMinor_append n h hn (fun k => (e (C k)).1) (fun k i => hW1 _ (hC2 k) i)
    have h2 := (le_topMinor (fun k => (e (C k)).1) f).trans h1
    have h3 : sub (fun k => (e (C k)).1) f = sub (vecs e) f * M.transpose := by
      ext i k
      rw [Matrix.mul_apply]
      change (e (C k)).1 (f i) = _
      rw [frame_coord]
      exact Finset.sum_congr rfl fun j _ => by rw [Matrix.transpose_apply, hMC]; exact mul_comm _ _
    rw [h3, Matrix.det_mul, Matrix.det_transpose, Int.natAbs_mul, hf] at h2
    simp only [hC1] at h2
    rw [mul_comm]; exact h2
  calc H.index * topMinor (vecs e) ≤ p^h * M.det.natAbs * topMinor (vecs e) :=
        Nat.mul_le_mul_right _ hidx
    _ = p^h * (M.det.natAbs * topMinor (vecs e)) := by ring
    _ ≤ p^h * (n^h * topMinor (fun k => (e (c k)).1)) := Nat.mul_le_mul_left _ hmin
    _ = _ := by rw [mul_pow]; ring

end FiniteMath.SymmNaming
