module

public import Review.ProductQuotaProof.PolytopeTables

@[expose] public section

/-! # Affine classes of sequentially Hanner polytopes -/

noncomputable section
namespace SignProjection.Quota

open Set Module SignProjection.Front SignProjection.Polytope
open scoped Classical

variable {V : Type} {n m : ℕ} {G H : SimpleGraph V} {S T : Finset V} {Q R : Set (Space n)}

theorem affine_refl (K : Set (Space n)) : AffineEquivalent K K :=
  ⟨AffineEquiv.refl ℝ _, by simp⟩

theorem affine_symm {K L : Set (Space n)} (h : AffineEquivalent K L) : AffineEquivalent L K := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e.symm, by rw [← image_comp]; simp⟩

theorem affine_trans {K L M : Set (Space n)} (h : AffineEquivalent K L)
    (h' : AffineEquivalent L M) : AffineEquivalent K M := by
  obtain ⟨e, rfl⟩ := h
  obtain ⟨e', rfl⟩ := h'
  exact ⟨e.trans e', by rw [← image_comp]; rfl⟩

/-- Polytopes with the same table are equivalent. -/
theorem Shape.equivalent (s : Shape G S Q) (s' : Shape G S R) : AffineEquivalent Q R := by
  obtain ⟨P, L, value, points, forms, rep⟩ := s.factor
  obtain ⟨P', L', value', points', forms', rep'⟩ := s'.factor
  let A := {K : Finset V // K ⊆ S ∧ G.IsClique (K : Set V)}
  let B := {K : Finset V // K ⊆ S ∧ G.IsIndepSet (K : Set V)}
  obtain ⟨T, hT⟩ := transfer (fun K : A => P K.val) (fun I : B => L I.val) (fun K => P' K.val)
    (fun I => L' I.val)
    (span_top fun z hz => points z fun K a b => by
      rw [dotProduct_comm]; exact hz _ ⟨⟨K, a, b⟩, rfl⟩)
    (span_top fun z hz => forms z fun K a b => hz _ ⟨⟨K, a, b⟩, rfl⟩)
    (span_top fun z hz => points' z fun K a b => by
      rw [dotProduct_comm]; exact hz _ ⟨⟨K, a, b⟩, rfl⟩)
    (span_top fun z hz => forms' z fun K a b => hz _ ⟨⟨K, a, b⟩, rfl⟩)
    (fun K I => by
      rw [value _ _ K.property.1 I.property.1 K.property.2 I.property.2,
        value' _ _ K.property.1 I.property.1 K.property.2 I.property.2])
  have mem (z : Space n) : z ∈ Q ↔ T z ∈ R := by
    rw [rep, rep']
    refine forall_congr' fun I => forall_congr' fun a => forall_congr' fun b => ?_
    rw [hT ⟨I, a, b⟩ z]
  refine ⟨T.toAffineEquiv, ?_⟩
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (mem x).1 hx
  · intro hz
    exact ⟨T.symm z, (mem _).2 (by rwa [T.apply_symm_apply]), T.apply_symm_apply z⟩

/-- An affine equivalence of symmetric two-level polytopes is linear. -/
theorem linear_of_affine (pos : 1 ≤ n) (hQ : TwoLevel Q) (hR : TwoLevel R)
    (sQ : ∀ x ∈ Q, -x ∈ Q) (sR : ∀ x ∈ R, -x ∈ R) (h : AffineEquivalent Q R) :
    ∃ T : Space n ≃ₗ[ℝ] Space n, T '' Q = R := by
  obtain ⟨e, eq⟩ := h
  obtain ⟨-, p, -, rep⟩ := symmetric_pairing hR pos sR
  have split (x : Space n) : e x = e 0 + e.linear x := by
    have := e.map_vadd 0 x
    simpa [add_comm] using this
  have side : ∀ y ∈ normals R 0, 0 ≤ y ⬝ᵥ e 0 := by
    intro y hy
    obtain ⟨r, hr, one⟩ : ∃ r ∈ vertices R, y ⬝ᵥ r = 1 := by
      obtain ⟨r, hr⟩ := p.nonempty pos
      rcases p.sign r hr y hy with a | a
      · exact ⟨r, hr, a⟩
      · exact ⟨-r, p.neg r hr, by rw [dotProduct_neg, a, neg_neg]⟩
    have rR : r ∈ R := hr.1
    rw [← eq] at rR
    obtain ⟨z, hz, rfl⟩ := rR
    have low : e (-z) ∈ R := by rw [← eq]; exact ⟨_, sQ z hz, rfl⟩
    rw [rep] at low
    have := low _ (p.neg' y hy)
    rw [split] at one
    rw [split, map_neg, neg_dotProduct] at this
    simp only [dotProduct_add, dotProduct_neg] at one this
    linarith
  have zero : e 0 = 0 := zero_of_span p.span' fun y hy => by
    have a := side y hy
    have b := side _ (p.neg' y hy)
    rw [neg_dotProduct] at b
    linarith
  refine ⟨e.linear, ?_⟩
  rw [← eq]
  refine image_congr fun x _ => ?_
  rw [split x, zero, zero_add]

/-- The adjoint map. -/
theorem adjoint (T : Space n ≃ₗ[ℝ] Space n) :
    ∃ A : Space n ≃ₗ[ℝ] Space n, ∀ y x, A y ⬝ᵥ x = y ⬝ᵥ T x := by
  let M := LinearMap.toMatrix' T.toLinearMap
  have key : ∀ y x, Matrix.toLin' M.transpose y ⬝ᵥ x = y ⬝ᵥ T x := by
    intro y x
    rw [Matrix.toLin'_apply, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
      ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    rfl
  refine ⟨LinearEquiv.ofInjectiveEndo (Matrix.toLin' M.transpose) ?_, key⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  refine dotProduct_eq_zero y fun w => ?_
  have := key y (T.symm w)
  rw [hy, zero_dotProduct, T.apply_symm_apply] at this
  exact this.symm

theorem linear_vertices (T : Space n ≃ₗ[ℝ] Space n) (Q : Set (Space n)) :
    vertices (T '' Q) = T '' vertices Q := (image_extremePoints (𝕜 := ℝ) T Q).symm

/-- Equivalent polytopes have the same clique numbers. -/
theorem Shape.same_poly {G : SimpleGraph V} {H : SimpleGraph V} (s : Shape G S Q)
    (s' : Shape H T R) (h : AffineEquivalent Q R) : cliquePoly G S = cliquePoly H T := by
  obtain ⟨pos, hQ, sQ⟩ := s.hanner.twoLevel
  obtain ⟨-, hR, sR⟩ := s'.hanner.twoLevel
  have counts := h.counts
  obtain ⟨A, hA⟩ := linear_of_affine pos hQ hR sQ sR h
  obtain ⟨B, hB⟩ := adjoint A
  obtain ⟨P, L, r, vQ, nQ⟩ := s.rows
  obtain ⟨P', L', r', vR, nR⟩ := s'.rows
  have vert : vertices R = A '' vertices Q := by rw [← hA, linear_vertices]
  have norm : normals Q 0 = B '' normals R 0 := by
    have : dual Q 0 = B '' dual R 0 := by
      ext y
      constructor
      · intro hy
        refine ⟨B.symm y, ?_, B.apply_symm_apply y⟩
        rw [← hA]
        rintro _ ⟨x, hx, rfl⟩
        have := hy x hx
        rw [sub_zero] at this ⊢
        rwa [← hB, B.apply_symm_apply]
      · rintro ⟨y, hy, rfl⟩ x hx
        have := hy (A x) (by rw [← hA]; exact ⟨x, hx, rfl⟩)
        rw [sub_zero] at this ⊢
        rwa [hB]
    rw [normals, this, ← image_extremePoints (𝕜 := ℝ) B]; rfl
  -- the cliques
  have some : ∀ K : {C // C ∈ cliqueSets G S}, ∃ K' : {C // C ∈ cliqueSets H T}, ∃ t : ℝ,
      (t = 1 ∨ t = -1) ∧ A (P K.val) = t • P' K'.val := by
    intro K
    have : A (P K.val) ∈ vertices R := by
      rw [vert, vQ]; exact ⟨_, ⟨K.val, K.property, .inl rfl⟩, rfl⟩
    rw [vR] at this
    obtain ⟨K', hK', e | e⟩ := this
    · exact ⟨⟨K', hK'⟩, 1, .inl rfl, by rw [e, one_smul]⟩
    · exact ⟨⟨K', hK'⟩, -1, .inr rfl, by rw [e, neg_one_smul]⟩
  have some' : ∀ K : {C // C ∈ cliqueSets Hᶜ T}, ∃ K' : {C // C ∈ cliqueSets Gᶜ S}, ∃ t : ℝ,
      (t = 1 ∨ t = -1) ∧ B (L' K.val) = t • L K'.val := by
    intro K
    have : B (L' K.val) ∈ normals Q 0 := by
      rw [norm, nR]; exact ⟨_, ⟨K.val, K.property, .inl rfl⟩, rfl⟩
    rw [nQ] at this
    obtain ⟨K', hK', e | e⟩ := this
    · exact ⟨⟨K', hK'⟩, 1, .inl rfl, by rw [e, one_smul]⟩
    · exact ⟨⟨K', hK'⟩, -1, .inr rfl, by rw [e, neg_one_smul]⟩
  choose e t ht he using some
  choose f u hu hf using some'
  have sq {x : ℝ} (h : x = 1 ∨ x = -1) : x * x = 1 := by rcases h with rfl | rfl <;> norm_num
  have ie : Function.Injective e := by
    intro K K' h
    apply Subtype.ext
    refine r.clique_inj K.property K'.property (s := t K * t K') (A.injective ?_)
    rw [map_smul, he, he, h, smul_smul, mul_assoc, sq (ht K'), mul_one]
  have if' : Function.Injective f := by
    intro K K' h
    apply Subtype.ext
    refine r'.stable_inj K.property K'.property (s := u K * u K') (B.injective ?_)
    rw [map_smul, hf, hf, h, smul_smul, mul_assoc, sq (hu K'), mul_one]
  have ce : (cliqueSets G S).card = (cliqueSets H T).card := by
    have := counts.1
    rw [s.vert, s'.vert] at this
    change cl G S = cl H T
    omega
  have cf : (cliqueSets Hᶜ T).card = (cliqueSets Gᶜ S).card := by
    have := counts.2
    rw [s.face, s'.face] at this
    change cl Hᶜ T = cl Gᶜ S
    omega
  let e' := Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).2
    ⟨ie, by rw [Fintype.card_coe, Fintype.card_coe, ce]⟩)
  let f' := (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨if', by rw [Fintype.card_coe, Fintype.card_coe, cf]⟩)).symm
  refine signed_same e' f' (r := t) (c := fun D => u (f' D)) ht (fun D => hu _) fun C D => ?_
  have back : f (f' D) = D := (Equiv.ofBijective f _).apply_symm_apply D
  have a := hB (L' (f' D).val) (P C.val)
  rw [hf, back, he, smul_dotProduct, dotProduct_smul, r.value _ C.property _ D.property,
    r'.value _ (e C).property _ (f' D).property, smul_eq_mul, smul_eq_mul] at a
  change _ = t C * u (f' D) * (1 - 2 * ((((e C).val ∩ (f' D).val).card : ℕ) : ℝ))
  calc _ = (u (f' D) * u (f' D)) * (1 - 2 * ((C.val ∩ D.val).card : ℝ)) := by
        rw [sq (hu _), one_mul]
    _ = _ := by rw [mul_assoc, a]; ring

/-- The counts of a word. -/
theorem run_numbers (U : Set ℕ) (m : ℕ) : run (wordOf U m) (1,1) =
    (cl (numbers U) (Finset.range m), cl (numbers U)ᶜ (Finset.range m)) := by
  rw [run_wordOf]
  have key (G : SimpleGraph ℕ) : cl G (Finset.range m) = 
      cl (G.comap (Fin.valEmbedding (n := m))) (Finset.univ : Finset (Fin m)) := by
    rw [← cl_map]; congr 1
    ext i; simp [Fin.exists_iff]
  rw [key, key]
  have e : placed U m = (numbers U).comap Fin.valEmbedding := by
    ext v w; exact placed_numbers U m v w
  have e' : (placed U m)ᶜ = (numbers U)ᶜ.comap Fin.valEmbedding := by
    rw [e]; ext v w
    simp only [SimpleGraph.compl_adj, SimpleGraph.comap_adj, Fin.valEmbedding_apply, ne_eq,
      Fin.ext_iff]
  rw [e', e]

/-- The number of affine classes of two-level polytopes with a maximal pair. -/
theorem polytope_count {m a b : ℕ} (hp : (a, b) ∈ front m) :
    ((fun K : Set (Space (m+1)) => {L : Set (Space (m+1)) | AffineEquivalent K L}) ''
      {K | TwoLevel K ∧ (vertices K).ncard = 2*a ∧ (facets K).ncard = 2*b}).ncard =
      wordCount m (a, b) := by
  let W := {w ∈ Normal m | run w (1,1) = (a, b)}
  choose Q hQ using fun w => exists_shape (places w) m
  let Φ : List Bool → Set (Set (Space (m+1))) := fun w => {L | AffineEquivalent (Q w) L}
  have pair {w : List Bool} (h : w ∈ Normal m) : run w (1,1) =
      (cl (numbers (places w)) (Finset.range m), cl (numbers (places w))ᶜ (Finset.range m)) := by
    rw [← run_numbers]; conv_lhs => rw [← wordOf_places w, h.1]
  have eq : (fun K : Set (Space (m+1)) => {L : Set (Space (m+1)) | AffineEquivalent K L}) ''
      {K | TwoLevel K ∧ (vertices K).ncard = 2*a ∧ (facets K).ncard = 2*b} = Φ '' W := by
    ext c
    constructor
    · rintro ⟨K, ⟨two, hv, hf⟩, rfl⟩
      obtain ⟨R, hR, eKR⟩ := extremal (by omega) two (d := m+1) hp hv hf
      obtain ⟨U, sU⟩ := hanner_shape hR
      let w := wordOf (U \ {0}) m
      have hw : w ∈ Normal m := wordOf_normal U m
      have sw : Shape (numbers (places w)) (Finset.range m) R :=
        sU.congr (numbers_congr fun i pos hi => by
          have hi : i < m := hi
          rw [mem_places_wordOf hi]
          exact ⟨fun h => ⟨h, by simp; omega⟩, fun h => h.1⟩)
      have eq := affine_trans eKR (sw.equivalent (hQ w))
      refine ⟨w, ⟨hw, ?_⟩, ?_⟩
      · obtain ⟨cv, cf⟩ := eKR.counts
        rw [sw.vert, hv] at cv
        rw [sw.face, hf] at cf
        rw [pair hw]
        exact Prod.ext (by simp only; omega) (by simp only; omega)
      · ext L
        exact ⟨fun h => affine_trans eq h, fun h => affine_trans (affine_symm eq) h⟩
    · rintro ⟨w, ⟨hw, h⟩, rfl⟩
      rw [pair hw] at h
      refine ⟨Q w, ⟨(hQ w).hanner.twoLevel.2.1, ?_, ?_⟩, rfl⟩
      · rw [(hQ w).vert]; exact congrArg (2 * ·) (Prod.ext_iff.1 h).1
      · rw [(hQ w).face]; exact congrArg (2 * ·) (Prod.ext_iff.1 h).2
  rw [eq, wordCount]
  refine InjOn.ncard_image fun w hw w' hw' h => ?_
  have : Q w' ∈ Φ w := by
    rw [show Φ w = Φ w' from h]; exact affine_refl _
  exact normal_eq hw.1 hw'.1 (word_eq ((hQ w).same_poly (hQ w') this))

end SignProjection.Quota
