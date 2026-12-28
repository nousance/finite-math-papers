module

public import Review.LostStableProof.Variation
public import Review.LostStableProof.RealRoots
public import FiniteMath.LostLabels.Upper
public import Review.LostTypesProof.Sizes

@[expose] public section

/-!
# The distance of types, and the invariant coordinates
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace LostTypes

variable {ι : Type*} [Fintype ι]

/-- The least maximal difference of the slot probabilities over all vectors of the two types. -/
def typeDist (G : Subgroup (Equiv.Perm ι)) (s t : Types G) : ℝ :=
  sInf {r | ∃ p q : Simplex ι, typeOf G p = s ∧ typeOf G q = t ∧ r = dist p.1 q.1}

variable {G : Subgroup (Equiv.Perm ι)}

theorem typeDist_bdd (s t : Types G) :
    BddBelow {r | ∃ p q : Simplex ι, typeOf G p = s ∧ typeOf G q = t ∧ r = dist p.1 q.1} :=
  ⟨0, by rintro _ ⟨p, q, _, _, rfl⟩; exact dist_nonneg⟩

theorem typeDist_le (p q : Simplex ι) : typeDist G (typeOf G p) (typeOf G q) ≤ dist p.1 q.1 :=
  csInf_le (typeDist_bdd _ _) ⟨p, q, rfl, rfl, rfl⟩

theorem dist_comp (σ : Equiv.Perm ι) (p q : ι → ℝ) :
    dist (fun i => p (σ i)) (fun i => q (σ i)) = dist p q := by
  refine le_antisymm ?_ ?_
  · exact (dist_pi_le_iff dist_nonneg).mpr fun i => dist_le_pi_dist p q (σ i)
  · refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
    simpa using dist_le_pi_dist (fun i => p (σ i)) (fun i => q (σ i)) (σ⁻¹ i)

/-- The vector with renamed slots. -/
def Simplex.rename (σ : Equiv.Perm ι) (q : Simplex ι) : Simplex ι :=
  ⟨fun i => q.1 (σ i), fun i => q.2.1 _, by rw [Equiv.sum_comp σ q.1]; exact q.2.2⟩

theorem typeOf_rename {σ : Equiv.Perm ι} (hσ : σ ∈ G) (q : Simplex ι) :
    typeOf G (q.rename σ) = typeOf G q :=
  (Quotient.sound (⟨σ, hσ, fun _ => rfl⟩ : (renamed G).r q (q.rename σ))).symm

/-- The distance is attained next to any given vector. -/
theorem typeDist_attained (p : Simplex ι) (t : Types G) :
    ∃ q, typeOf G q = t ∧ typeDist G (typeOf G p) t = dist p.1 q.1 := by
  obtain ⟨q, rfl⟩ := typeOf_surjective G t
  obtain ⟨σ, _, hσ⟩ := Finset.exists_min_image (univ : Finset G)
    (fun σ => dist p.1 (q.rename σ.1).1) ⟨1, Finset.mem_univ _⟩
  refine ⟨q.rename σ.1, typeOf_rename σ.2 q, le_antisymm ?_ ?_⟩
  · have := typeDist_le (G := G) p (q.rename σ.1)
    rwa [typeOf_rename σ.2] at this
  · refine le_csInf ⟨_, p, q, rfl, rfl, rfl⟩ ?_
    rintro _ ⟨p', q', hp, hq, rfl⟩
    obtain ⟨τ, hτ, h⟩ := Quotient.exact hp
    obtain ⟨υ, hυ, k⟩ := Quotient.exact hq.symm
    have e1 : p.1 = fun i => p'.1 (τ i) := funext fun i => (h i).symm
    have e2 : (q.rename (υ * τ)).1 = fun i => q'.1 (τ i) := funext fun i => k (τ i)
    have := hσ ⟨υ * τ, G.mul_mem hυ hτ⟩ (Finset.mem_univ _)
    refine this.trans (le_of_eq ?_)
    change dist p.1 (q.rename (υ * τ)).1 = _
    rw [e1, e2, dist_comp]

theorem typeDist_nonneg (s t : Types G) : 0 ≤ typeDist G s t := by
  obtain ⟨p, rfl⟩ := typeOf_surjective G s
  obtain ⟨q, _, h⟩ := typeDist_attained p t
  rw [h]; exact dist_nonneg

theorem typeDist_self (s : Types G) : typeDist G s s = 0 := by
  obtain ⟨p, rfl⟩ := typeOf_surjective G s
  exact le_antisymm ((typeDist_le p p).trans (dist_self _).le) (typeDist_nonneg _ _)

theorem typeDist_comm (s t : Types G) : typeDist G s t = typeDist G t s := by
  have h (s t : Types G) : typeDist G s t ≤ typeDist G t s := by
    obtain ⟨q, rfl⟩ := typeOf_surjective G t
    obtain ⟨p, rfl, h⟩ := typeDist_attained q s
    rw [h, dist_comm]
    exact typeDist_le p q
  exact le_antisymm (h s t) (h t s)

theorem typeDist_triangle (s t u : Types G) : typeDist G s u ≤ typeDist G s t + typeDist G t u := by
  obtain ⟨p, rfl⟩ := typeOf_surjective G s
  obtain ⟨q, rfl, h⟩ := typeDist_attained p t
  obtain ⟨r, rfl, k⟩ := typeDist_attained q u
  rw [h, k]
  exact (typeDist_le p r).trans (dist_triangle _ _ _)

theorem simplex_le_one (p : Simplex ι) (i : ι) : p.1 i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨p.2.1 i, (Finset.single_le_sum (fun j _ => p.2.1 j) (Finset.mem_univ i)).trans p.2.2.le⟩

theorem typeDist_le_one (s t : Types G) : typeDist G s t ≤ 1 := by
  obtain ⟨p, rfl⟩ := typeOf_surjective G s
  obtain ⟨q, rfl⟩ := typeOf_surjective G t
  refine (typeDist_le p q).trans ((dist_pi_le_iff zero_le_one).mpr fun i => ?_)
  have h1 := simplex_le_one p i
  have h2 := simplex_le_one q i
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ## Elementary symmetric polynomials of blocks -/

open LostStable

omit [Fintype ι] in
theorem esymm_bound (B : Finset ι) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (j : ℕ) :
    0 ≤ esymm B j p ∧ esymm B j p ≤ (∑ i ∈ B, p i)^j := by
  refine ⟨Finset.sum_nonneg fun t _ => Finset.prod_nonneg fun i _ => hp i, ?_⟩
  induction B using Finset.induction_on generalizing j with
  | empty =>
    rcases j with _ | j
    · simp [esymm]
    · have : (∅ : Finset ι).powersetCard (j+1) = ∅ := Finset.powersetCard_eq_empty.mpr (by simp)
      simp [esymm, this]
  | insert a B ha ih =>
    rcases j with _ | j
    · simp [esymm]
    have e : esymm (insert a B) (j+1) p = esymm B (j+1) p + p a * esymm B j p := by
      unfold esymm
      rw [Finset.powersetCard_succ_insert ha, Finset.sum_union, Finset.sum_image, Finset.mul_sum]
      · congr 1
        refine Finset.sum_congr rfl fun t ht => Finset.prod_insert fun h => ha ?_
        exact (Finset.mem_powersetCard.mp ht).1 h
      · intro t ht u hu h
        have at' : a ∉ t := fun h => ha ((Finset.mem_powersetCard.mp ht).1 h)
        have au : a ∉ u := fun h => ha ((Finset.mem_powersetCard.mp hu).1 h)
        rw [← Finset.erase_insert at', ← Finset.erase_insert au, h]
      · rw [Finset.disjoint_left]
        intro t ht hu
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hu
        exact ha ((Finset.mem_powersetCard.mp ht).1 (Finset.mem_insert_self _ _))
    have S0 : 0 ≤ ∑ i ∈ B, p i := Finset.sum_nonneg fun i _ => hp i
    rw [e, Finset.sum_insert ha]
    set S := ∑ i ∈ B, p i
    have h1 := ih (j+1)
    have h2 := mul_le_mul_of_nonneg_left (ih j) (hp a)
    have h3 : S^j ≤ (p a + S)^j := pow_le_pow_left₀ S0 (le_add_of_nonneg_left (hp a)) j
    calc _ ≤ S^(j+1) + p a * S^j := add_le_add h1 h2
      _ = (p a + S) * S^j := by ring
      _ ≤ (p a + S) * (p a + S)^j := mul_le_mul_of_nonneg_left h3 (add_nonneg (hp a) S0)
      _ = _ := by ring

variable {κ : Type*} {c : ι → κ}
open LostLabels in
/-- The polynomial eⱼ of the block of slot i. -/
def blockPoly (c : ι → κ) (i : ι) (j : ℕ) : MvPolynomial ι ℝ :=
  ∑ t ∈ (LostLabels.block c i).powersetCard j, ∏ i ∈ t, MvPolynomial.X i

theorem blockPoly_eval (i : ι) (j : ℕ) (p : ι → ℝ) :
    MvPolynomial.eval p (blockPoly c i j) = esymm (LostLabels.block c i) j p := by
  simp [blockPoly, esymm]

theorem blockPoly_inv (i : ι) (j : ℕ) (σ : Equiv.Perm ι) (hσ : σ ∈ LostLabels.renamings c) :
    MvPolynomial.rename σ (blockPoly c i j) = blockPoly c i j := by
  simp only [blockPoly, map_sum, map_prod, MvPolynomial.rename_X]
  have hσ : ∀ i, c (σ i) = c i := hσ
  have hσ' : ∀ i, c (σ⁻¹ i) = c i := fun i => by
    have := hσ (σ⁻¹ i)
    simpa using this.symm
  refine Finset.sum_nbij' (fun t => t.map σ.toEmbedding) (fun t => t.map (σ⁻¹).toEmbedding) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.mp ht
    refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, by rw [Finset.card_map, h2]⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    have := (Finset.mem_filter.mp (h1 hy)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hσ y).trans this⟩
  · intro t ht
    obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.mp ht
    refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, by rw [Finset.card_map, h2]⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    have := (Finset.mem_filter.mp (h1 hy)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hσ' y).trans this⟩
  · intro t _
    ext x
    simp
  · intro t _
    ext x
    simp
  · intro t _
    rw [Finset.prod_map]
    rfl

theorem blockPoly_degree (i : ι) (j : ℕ) : (blockPoly c i j).totalDegree ≤ j := by
  refine MvPolynomial.totalDegree_finsetSum_le fun t ht => ?_
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  simp [(Finset.mem_powersetCard.mp ht).2]

/-- The coordinates eⱼ of all blocks, 1 ≤ j ≤ b. -/
def coordinate (c : ι → κ) (x : ι × Fin (LostLabels.largest c)) :
    C(Types (LostLabels.renamings c), ℝ) :=
  (poly_shown (LostLabels.renamings c) (blockPoly c x.1 (x.2+1)) (blockPoly_inv _ _)).choose

theorem coordinate_apply (x : ι × Fin (LostLabels.largest c)) (p : Simplex ι) :
    coordinate c x (typeOf _ p) = esymm (LostLabels.block c x.1) (x.2+1) p.1 := by
  rw [← blockPoly_eval]
  exact (poly_shown (LostLabels.renamings c) (blockPoly c x.1 (x.2+1)) (blockPoly_inv _ _)).choose_spec.2 p

theorem coordinate_shown (x : ι × Fin (LostLabels.largest c)) :
    coordinate c x ∈ shown (LostLabels.renamings c) (LostLabels.largest c) :=
  (shown_report _).mono ((blockPoly_degree _ _).trans x.2.2)
    (poly_shown (LostLabels.renamings c) (blockPoly c x.1 (x.2+1)) (blockPoly_inv _ _)).choose_spec.1

theorem coordinate_box (x : ι × Fin (LostLabels.largest c)) (t : Types (LostLabels.renamings c)) :
    |coordinate c x t| ≤ 1 := by
  obtain ⟨p, rfl⟩ := typeOf_surjective _ t
  obtain ⟨h0, h1⟩ := esymm_bound (LostLabels.block c x.1) p.1 p.2.1 (x.2+1)
  rw [coordinate_apply, abs_of_nonneg h0]
  refine h1.trans (pow_le_one₀ (Finset.sum_nonneg fun i _ => p.2.1 i) ?_)
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => p.2.1 i).trans
    p.2.2.le

/-- Lemma on roots: types with close coordinates are close. -/
theorem roots_bound (hb : 0 < LostLabels.largest c) (p q : Simplex ι) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ i j, 1 ≤ j → j ≤ (LostLabels.block c i).card →
      |esymm (LostLabels.block c i) j p.1 - esymm (LostLabels.block c i) j q.1| ≤ η) :
    typeDist (LostLabels.renamings c) (typeOf _ p) (typeOf _ q) ≤
      4 * LostLabels.largest c * η^(1/(LostLabels.largest c:ℝ)) := by
  have key (k : κ) : ∃ τ : Equiv.Perm {x // c x = k}, ∀ x : {x // c x = k}, |p.1 x.1 - q.1 (τ x).1| ≤
      4 * LostLabels.largest c * η^(1/(LostLabels.largest c:ℝ)) := by
    let B : Finset ι := univ.filter fun x => c x = k
    have hB : B = ∅ ∨ ∃ i, B = LostLabels.block c i := by
      rcases B.eq_empty_or_nonempty with h | ⟨i, hi⟩
      · exact .inl h
      · refine .inr ⟨i, ?_⟩
        rw [LostLabels.block, (Finset.mem_filter.mp hi).2]
    obtain ⟨σ, hσ⟩ := block_close B hb (by
        rcases hB with h | ⟨i, h⟩
        · simp [h]
        · rw [h]; exact LostLabels.block_le c i)
      (fun i _ => simplex_le_one p i) (fun i _ => simplex_le_one q i) hη fun j h1 h2 => by
        rcases hB with h' | ⟨i, h'⟩
        · rw [h', Finset.card_empty] at h2
          omega
        · rw [h'] at h2 ⊢
          exact h i j h1 h2
    let e : B ≃ {x // c x = k} := Equiv.subtypeEquivRight fun x => by simp [B]
    exact ⟨(e.symm.trans σ).trans e, fun x => hσ (e.symm x)⟩
  choose τ hτ using key
  let σ : Equiv.Perm ι := ((Equiv.sigmaFiberEquiv c).symm.trans (Equiv.sigmaCongrRight τ)).trans
    (Equiv.sigmaFiberEquiv c)
  have hσ (x : ι) : σ x = (τ (c x) ⟨x, rfl⟩).1 := rfl
  have mem : σ ∈ LostLabels.renamings c := fun x => by rw [hσ]; exact (τ (c x) ⟨x, rfl⟩).2
  have := typeDist_le (G := LostLabels.renamings c) p (q.rename σ)
  rw [typeOf_rename mem] at this
  refine this.trans ((dist_pi_le_iff (by positivity)).mpr fun x => ?_)
  rw [Real.dist_eq]
  change |p.1 x - q.1 (σ x)| ≤ _
  rw [hσ]
  exact hτ (c x) ⟨x, rfl⟩

end LostTypes
