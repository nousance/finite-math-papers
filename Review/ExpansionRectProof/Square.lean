module

public import Review.ExpansionRectProof.Rows

@[expose] public section

/-! # The common square of two spanning selections -/

noncomputable section
namespace FiniteMath.Verification.ExpansionRectLocal

open Module Finset
open scoped Classical Matrix

variable {m n k l s : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}

/-- Extend a coefficient vector by zero. -/
def pad (r : Fin k → Fin m) (u : Fin k → ℝ) : Fin m → ℝ := Function.extend r u 0

theorem pad_apply {r : Fin k → Fin m} (hr : Function.Injective r) (u : Fin k → ℝ) (i : Fin k) :
    pad r u (r i) = u i := hr.extend_apply u 0 i

theorem pad_other {r : Fin k → Fin m} (u : Fin k → ℝ) {i : Fin m} (h : ¬ ∃ j, r j = i) :
    pad r u i = 0 := Function.extend_apply' u (0 : Fin m → ℝ) i h

theorem support_pad {r : Fin k → Fin m} (hr : Function.Injective r) (u : Fin k → ℝ) :
    support (pad r u) = (support u).image r := by
  ext i
  rw [mem_support, mem_image]
  constructor
  · intro h
    by_contra hn
    by_cases he : ∃ j, r j = i
    · obtain ⟨j, rfl⟩ := he
      exact hn ⟨j, mem_support.mpr (by rwa [pad_apply hr] at h), rfl⟩
    · exact h (pad_other u he)
  · rintro ⟨j, hj, rfl⟩
    rw [pad_apply hr]
    exact mem_support.mp hj

theorem pad_vecMul {r : Fin k → Fin m} (hr : Function.Injective r) (u : Fin k → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : pad r u ᵥ* A = u ᵥ* A.submatrix r id := by
  ext j
  change ∑ i, pad r u i * A i j = ∑ i, u i * A (r i) j
  rw [← sum_subset (subset_univ (univ.image r)), sum_image hr.injOn]
  · exact sum_congr rfl fun i _ => by rw [pad_apply hr]
  · intro i _ hi
    rw [pad_other u (by simpa using hi), zero_mul]

/-- Relations persist on every column when the selected columns span. -/
theorem strip {r : Fin k → Fin m} {c : Fin l → Fin n} {J : Finset (Fin n)}
    (hJ : ∀ j ∈ J, ∃ i, c i = j) (hspan : rowSpan Aᵀ J = rowSpan Aᵀ univ)
    {u : Fin k → ℝ} (hu : u ᵥ* A.submatrix r c = 0) : u ᵥ* A.submatrix r id = 0 := by
  let f : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y => ∑ i, u i * y (r i)
      map_add' := fun x y => by simp only [Pi.add_apply, mul_add, sum_add_distrib]
      map_smul' := fun a y => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]
        exact sum_congr rfl fun _ _ => by ring }
  have hle : rowSpan Aᵀ J ≤ LinearMap.ker f := by
    refine rowSpan_le fun j hj => ?_
    obtain ⟨i, rfl⟩ := hJ j hj
    exact congrFun hu i
  ext j
  have hj : Aᵀ.row j ∈ LinearMap.ker f := hle (hspan ▸ row_mem (mem_univ j))
  exact hj

theorem long_of_noShort {r : Fin k → Fin m} (hr : Function.Injective r) {I : Finset (Fin m)}
    (hI : ∀ i, r i ∈ I) (h : NoShort s A I) {u : Fin k → ℝ}
    (hu : u ᵥ* A.submatrix r id = 0) (hne : u ≠ 0) : s < (support u).card := by
  have h₁ := h (pad r u) (by
    rw [support_pad hr]
    exact image_subset_iff.mpr fun i _ => hI i) (by rw [pad_vecMul hr, hu]) (by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact Function.ne_iff.mpr ⟨r i, by rw [pad_apply hr]; exact hi⟩)
  rwa [support_pad hr, card_image_of_injective _ hr] at h₁

/-- Lines without short relations are nonzero, distinct and not opposite. -/
theorem lines {Q : Matrix (Fin k) (Fin n) ℝ} (hs : 2 ≤ s)
    (h : ∀ u : Fin k → ℝ, u ᵥ* Q = 0 → u ≠ 0 → s < (support u).card) :
    (∀ i, Q i ≠ 0) ∧ ∀ i j, i ≠ j → Q i ≠ Q j ∧ Q i ≠ -Q j := by
  have hsub (i j : Fin k) (a : ℝ) :
      support (Pi.single i (1:ℝ) + Pi.single j a) ⊆ {i, j} := by
    intro l hl
    by_contra hn
    simp only [mem_insert, mem_singleton, not_or] at hn
    exact mem_support.mp hl (by simp [hn.1, hn.2])
  have hcase (i j : Fin k) (a : ℝ) (hij : i ≠ j) (hq : Q i + a • Q j = 0) : False := by
    have hrel : (Pi.single i (1:ℝ) + Pi.single j a) ᵥ* Q = 0 := by
      rw [Matrix.add_vecMul, Matrix.single_vecMul, Matrix.single_vecMul, one_smul]
      exact hq
    have hne : (Pi.single i (1:ℝ) + Pi.single j a : Fin k → ℝ) ≠ 0 :=
      Function.ne_iff.mpr ⟨i, by simp [hij]⟩
    have := (h _ hrel hne).trans_le ((card_le_card (hsub i j a)).trans (card_le_two))
    omega
  refine ⟨fun i hi => ?_, fun i j hij => ⟨fun he => ?_, fun he => ?_⟩⟩
  · have hrel : (Pi.single i (1:ℝ)) ᵥ* Q = 0 := by
      rw [Matrix.single_vecMul, one_smul]
      exact hi
    have hne : (Pi.single i (1:ℝ) : Fin k → ℝ) ≠ 0 := Function.ne_iff.mpr ⟨i, by simp⟩
    have hc := (card_le_card (hsub i i 0)).trans card_le_two
    rw [Pi.single_zero, add_zero] at hc
    have := (h _ hrel hne).trans_le hc
    omega
  · exact hcase i j (-1) hij (by rw [he, neg_one_smul, add_neg_cancel])
  · exact hcase i j 1 hij (by rw [he, one_smul, neg_add_cancel])

theorem select_strip {t a : ℕ} (A : Matrix (Fin (t+a)) (Fin n) ℝ)
    (hr : A.rank ≤ t) (hl : ¬ LocalWitness a s A) :
    ∃ r : Fin (t+1) ↪o Fin (t+a),
      rowSpan A (univ.map r.toEmbedding) = rowSpan A univ ∧
        NoShort s A (univ.map r.toEmbedding) := by
  obtain ⟨K, _, hK, hspan, hno⟩ := retained_rows A s t a univ (by simp)
    (fun ⟨I, _, h⟩ => hl ⟨I, h⟩)
  have hrank : finrank ℝ (rowSpan A K) ≤ t+1 := by
    rw [hspan, finrank_univ]
    omega
  obtain ⟨I, hIK, hI, hspan'⟩ := select hrank hK
  refine ⟨I.orderEmbOfFin hI, ?_⟩
  have he : univ.map (I.orderEmbOfFin hI).toEmbedding = I := by
    ext i
    simp only [mem_map, mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    rw [← Set.mem_range, range_orderEmbOfFin, mem_coe]
  rw [he]
  exact ⟨hspan'.trans hspan, fun u hu => hno u (hu.trans hIK)⟩

theorem long_relation {t a : ℕ} (A : Matrix (Fin (t+a)) (Fin n) ℝ)
    (hr : A.rank ≤ t) (hl : ¬ LocalWitness a s A) : LongRelation t s A := by
  obtain ⟨K, _, hK, hspan, hno⟩ := retained_rows A s t a univ (by simp)
    (fun ⟨I, _, h⟩ => hl ⟨I, h⟩)
  obtain ⟨u, hs, hu, hne⟩ := exists_relation (A := A) (K := K) (by
    rw [hspan, finrank_univ]
    omega)
  exact ⟨hr, u, hu, hno u hs hu hne⟩

theorem common_square {t a b : ℕ} (hs : 2 ≤ s)
    (A : Matrix (Fin (t+a)) (Fin (t+b)) ℝ) (hr : A.rank ≤ t)
    (hl : ¬ LocalWitness a s A) (hl' : ¬ LocalWitness b s Aᵀ) :
    ∃ (r : Fin (t+1) ↪o Fin (t+a)) (c : Fin (t+1) ↪o Fin (t+b)),
      (rowSpan A (univ.map r.toEmbedding) = rowSpan A univ ∧
        NoShort s A (univ.map r.toEmbedding)) ∧
      (rowSpan Aᵀ (univ.map c.toEmbedding) = rowSpan Aᵀ univ ∧
        NoShort s Aᵀ (univ.map c.toEmbedding)) ∧
      let Q := A.submatrix r c
      Q.det = 0 ∧
      (∀ u, u ᵥ* Q = 0 → u ᵥ* A.submatrix r id = 0) ∧
      (∀ v, Q *ᵥ v = 0 → A.submatrix id c *ᵥ v = 0) ∧
      (∀ u, u ᵥ* Q = 0 → u ≠ 0 → s < (support u).card) ∧
      (∀ v, Q *ᵥ v = 0 → v ≠ 0 → s < (support v).card) ∧
      (∀ i, Q i ≠ 0 ∧ Qᵀ i ≠ 0) ∧
      (∀ i j, i ≠ j → Q i ≠ Q j ∧ Q i ≠ -Q j ∧ Qᵀ i ≠ Qᵀ j ∧ Qᵀ i ≠ -Qᵀ j) := by
  obtain ⟨r, hrs, hrn⟩ := select_strip A hr hl
  obtain ⟨c, hcs, hcn⟩ := select_strip Aᵀ (by rwa [Matrix.rank_transpose]) hl'
  have hmem (k : ℕ) (f : Fin (t+1) ↪o Fin k) (i) : f i ∈ univ.map f.toEmbedding :=
    mem_map_of_mem _ (mem_univ i)
  have hmem' (k : ℕ) (f : Fin (t+1) ↪o Fin k) : ∀ j ∈ univ.map f.toEmbedding, ∃ i, f i = j := by
    intro j hj
    obtain ⟨i, _, h⟩ := mem_map.mp hj
    exact ⟨i, h⟩
  have h₁ (u : Fin (t+1) → ℝ) (hu : u ᵥ* A.submatrix r c = 0) : u ᵥ* A.submatrix r id = 0 :=
    strip (hmem' _ c) hcs hu
  have h₂ (v : Fin (t+1) → ℝ) (hv : v ᵥ* Aᵀ.submatrix c r = 0) : v ᵥ* Aᵀ.submatrix c id = 0 :=
    strip (A := Aᵀ) (hmem' _ r) (by rwa [Matrix.transpose_transpose]) hv
  have ht (v : Fin (t+1) → ℝ) : A.submatrix r c *ᵥ v = v ᵥ* Aᵀ.submatrix c r :=
    (Matrix.vecMul_transpose _ _).symm
  have ht' (v : Fin (t+1) → ℝ) : A.submatrix id c *ᵥ v = v ᵥ* Aᵀ.submatrix c id :=
    (Matrix.vecMul_transpose _ _).symm
  have h₃ (u : Fin (t+1) → ℝ) (hu : u ᵥ* A.submatrix r c = 0) (hne : u ≠ 0) :
      s < (support u).card := long_of_noShort r.injective (hmem _ r) hrn (h₁ u hu) hne
  have h₄ (v : Fin (t+1) → ℝ) (hv : v ᵥ* Aᵀ.submatrix c r = 0) (hne : v ≠ 0) :
      s < (support v).card := long_of_noShort c.injective (hmem _ c) hcn (h₂ v hv) hne
  obtain ⟨hz, hp⟩ := lines hs h₃
  obtain ⟨hz', hp'⟩ := lines hs h₄
  refine ⟨r, c, ⟨hrs, hrn⟩, ⟨hcs, hcn⟩, ?_, h₁, ?_, h₃, ?_, fun i => ⟨hz i, hz' i⟩,
    fun i j hij => ⟨(hp i j hij).1, (hp i j hij).2, (hp' i j hij).1, (hp' i j hij).2⟩⟩
  · by_contra hd
    have hfull := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
    have := (A.rank_submatrix_le r c).trans hr
    rw [hfull, Fintype.card_fin] at this
    omega
  · intro v hv
    rw [ht']
    exact h₂ v (by rwa [← ht])
  · intro v hv
    exact h₄ v (by rwa [← ht])

end FiniteMath.Verification.ExpansionRectLocal
end
