module

public import Review.BinaryProductProof.FrontTable

@[expose] public section

/-! # The sign table of a pair of sets of vectors with a chain

A chain gives a triangle at its last point. So both sets span, and the table of the functions
`x ⬝ y` and `1 - x ⬝ y` gives the table of the pair. -/

noncomputable section
namespace SignProjection.Front

open Set Module
open scoped Classical

variable {m : ℕ} {A B : Set (Fin m → ℝ)}

/-- A chain of sets, each one cut out of the one before by one of the functions, gives a
triangle at a point of the last set. -/
theorem chain_flag (bin : ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1)
    {S : Fin (m+1) → Set (Fin m → ℝ)} (first : S 0 = A) (ne : ∀ i, (S i).Nonempty)
    (inj : Function.Injective S) (step : ∀ i : Fin m, ∃ y ∈ B,
      S i.succ = {x ∈ S i.castSucc | x ⬝ᵥ y = 0} ∨ S i.succ = {x ∈ S i.castSucc | 1 - x ⬝ᵥ y = 0}) :
    ∃ φ : Fin m → A → ℝ, Flag (ofPair A B) φ := by
  have cut : ∀ i : Fin m, ∃ φ ∈ ofPair A B, ∀ x : A,
      x.val ∈ S i.succ ↔ x.val ∈ S i.castSucc ∧ φ x = 0 := by
    intro i
    obtain ⟨y, hy, e | e⟩ := step i
    · exact ⟨_, ⟨y, hy, .inl rfl⟩, fun x => by rw [e]; rfl⟩
    · exact ⟨_, ⟨y, hy, .inr rfl⟩, fun x => by rw [e]; rfl⟩
  choose φ mem cut using cut
  have sub : ∀ i : Fin m, S i.succ ⊆ S i.castSucc := by
    intro i
    obtain ⟨y, -, e | e⟩ := step i <;> rw [e] <;> exact sep_subset _ _
  have anti : Antitone S := Fin.antitone_iff_succ_le.2 sub
  have inA : ∀ i, S i ⊆ A := fun i => first ▸ anti (Fin.zero_le i)
  obtain ⟨p, hp⟩ := ne (Fin.last m)
  have pick : ∀ i : Fin m, ∃ x ∈ S i.castSucc, x ∉ S i.succ := by
    intro i
    by_contra no
    push Not at no
    exact i.castSucc_lt_succ.ne (inj (Subset.antisymm no (sub i)))
  choose q hq hq' using pick
  refine ⟨φ, mem, ⟨p, inA _ hp⟩, fun i => ⟨q i, inA _ (hq i)⟩, fun i => ?_, fun i j lt => ?_,
    fun i => ?_⟩
  · exact ((cut i ⟨p, inA _ hp⟩).1 (anti (Fin.le_last _) hp)).2
  · exact ((cut j ⟨q i, inA _ (hq i)⟩).1
      (anti (Fin.succ_le_castSucc_iff.2 lt) (hq i))).2
  · have h : φ i ⟨q i, inA _ (hq i)⟩ ≠ 0 := fun h => hq' i ((cut i _).2 ⟨hq i, h⟩)
    obtain ⟨y, hy, e | e⟩ := mem i <;> rw [e] at h ⊢
    · exact (bin _ (inA _ (hq i)) y hy).resolve_left h
    · rcases bin _ (inA _ (hq i)) y hy with e | e
      · simp [e]
      · simp [e] at h

/-- With a triangle at any point both sets span. -/
theorem flag_span {φ : Fin m → A → ℝ} (f : Flag (ofPair A B) φ) :
    Submodule.span ℝ A = ⊤ ∧ Submodule.span ℝ B = ⊤ := by
  obtain ⟨mem, p, q, hp, low, diag⟩ := f
  have form : ∀ i, ∃ y ∈ Submodule.span ℝ B, ∃ c : ℝ, ∀ x : A, φ i x = c + x.val ⬝ᵥ y := by
    intro i
    obtain ⟨y, hy, e | e⟩ := mem i
    · exact ⟨y, Submodule.subset_span hy, 0, fun x => by rw [e, zero_add]⟩
    · exact ⟨-y, Submodule.neg_mem _ (Submodule.subset_span hy), 1, fun x => by
        rw [e, dotProduct_neg]; ring⟩
  choose y hy c form using form
  have value : ∀ i j, (q i - p : Fin m → ℝ) ⬝ᵥ y j = φ j (q i) := fun i j => by
    have a := form j (q i)
    have b := form j p
    rw [hp] at b
    rw [sub_dotProduct]; linarith
  obtain ⟨-, spanA, spanB⟩ := pair_flag (A := insert 0 (range fun i => (q i - p : Fin m → ℝ)))
    (B := range y) (mem_insert 0 _) (fun i => .inr ⟨i, rfl⟩) (fun j => ⟨j, rfl⟩)
    (fun i j h => by rw [value]; exact low i j h) (fun i => by rw [value]; exact diag i)
  constructor
  · rw [eq_top_iff, ← spanA, Submodule.span_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact zero_mem _
    · exact Submodule.sub_mem _ (Submodule.subset_span (q i).property)
        (Submodule.subset_span p.property)
  · rw [eq_top_iff, ← spanB, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hy i

/-- The table of a pair of sets with a triangle at some point and with sizes in `F_m`. The
cliques and stable sets are sets of vertices as in the statement files. -/
theorem pair_table (fA : A.Finite) (fB : B.Finite) (zA : 0 ∈ A) (zB : 0 ∈ B)
    (bin : ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = 1) {φ : Fin m → A → ℝ}
    (f : Flag (ofPair A B) φ) (sizes : (A.ncard, B.ncard) ∈ front m) :
    ∃ G : SimpleGraph (Fin m), Threshold G ∧
      ∃ (e : A ≃ {C : Set (Fin m) | G.IsClique C}) (g : B ≃ {S : Set (Fin m) | G.IsIndepSet S})
        (r : A → ℝ) (c : B → ℝ), (∀ x, r x = 1 ∨ r x = -1) ∧ (∀ y, c y = 1 ∨ c y = -1) ∧
        ∀ x y, 1 - 2 * (x.val ⬝ᵥ y.val) =
          r x * c y * (1 - 2 * ((e x).val ∩ (g y).val).ncard) := by
  obtain ⟨spanA, spanB⟩ := flag_span f
  let _ : Fintype A := fA.fintype
  have config := pair_config zA zB bin spanB
  obtain ⟨G, th, e, r, hr, iff⟩ := config.table f (pair_ncard zA fB bin spanA)
    (by rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
  refine ⟨G, th, ?_⟩
  have some := fun y : B => (iff fun x => x.val ⬝ᵥ y.val).1 ⟨y.val, y.property, .inl rfl⟩
  choose I c stable hc eq using some
  have unique : ∀ (I J : Finset (Fin m)) (s t : ℝ), (s = 1 ∨ s = -1) → (∀ x : A,
      s * r x * (1 - 2 * (((e x).val ∩ I).card : ℝ)) =
        t * r x * (1 - 2 * (((e x).val ∩ J).card : ℝ))) → I = J ∧ s = t := by
    intro I J s t hs h
    refine sign_unique (H := G) hs fun K hK => ?_
    have a := h (e.symm ⟨K, hK⟩)
    rw [e.apply_symm_apply] at a
    have ne : r (e.symm ⟨K, hK⟩) ≠ 0 := by
      rcases hr (e.symm ⟨K, hK⟩) with h | h <;> rw [h] <;> norm_num
    refine mul_left_cancel₀ ne ?_
    linarith
  have inj : Function.Injective I := by
    intro y y' h
    have a := eq y ⟨0, zA⟩
    have b := eq y' ⟨0, zA⟩
    simp only [zero_dotProduct, mul_zero, sub_zero, ← h] at a b
    have cc : c y = c y' := by
      have ne : r ⟨0, zA⟩ * (1 - 2 * (((e ⟨0, zA⟩).val ∩ I y).card : ℝ)) ≠ 0 := by
        intro h0
        rw [mul_assoc, h0, mul_zero] at a
        exact one_ne_zero a
      have := a.symm.trans b
      rw [mul_assoc, mul_assoc] at this
      exact mul_right_cancel₀ ne this
    refine Subtype.ext (dot_ext spanA fun x hx => ?_)
    have a := eq y ⟨x, hx⟩
    have b := eq y' ⟨x, hx⟩
    rw [← h, ← cc, ← a] at b
    simp only at b
    rw [dotProduct_comm y.val, dotProduct_comm y'.val]
    linarith
  have surj : ∀ J : Finset (Fin m), G.IsIndepSet (J : Set (Fin m)) → ∃ y, I y = J := by
    intro J hJ
    let g : A → ℝ := fun x => (1 - r x * (1 - 2 * (((e x).val ∩ J).card : ℝ))) / 2
    have mem : g ∈ ofPair A B := (iff g).2 ⟨J, 1, hJ, .inl rfl, fun x => by simp only [g]; ring⟩
    obtain ⟨y, hy, h | h⟩ := mem
    · refine ⟨⟨y, hy⟩, (unique _ J (c ⟨y, hy⟩) 1 (hc _) fun x => ?_).1⟩
      rw [← eq]
      have := congrFun h x
      simp only [g] at this
      simp only
      linarith
    · refine ⟨⟨y, hy⟩, (unique _ J (c ⟨y, hy⟩) (-1) (hc _) fun x => ?_).1⟩
      rw [← eq]
      have := congrFun h x
      simp only [g] at this
      simp only
      linarith
  let g : B ≃ {S : Set (Fin m) | G.IsIndepSet S} :=
    Equiv.ofBijective (fun y => ⟨I y, stable y⟩)
      ⟨fun y y' h => inj (Finset.coe_injective (congrArg Subtype.val h)), fun S => by
        obtain ⟨y, hy⟩ := surj S.val.toFinset (by rw [coe_toFinset]; exact S.property)
        exact ⟨y, Subtype.ext (by change ((I y : Finset (Fin m)) : Set (Fin m)) = _; rw [hy, coe_toFinset])⟩⟩
  let e' : A ≃ {C : Set (Fin m) | G.IsClique C} :=
    Equiv.ofBijective (fun x => ⟨((e x).val : Set (Fin m)), (e x).property⟩)
      ⟨fun x x' h => e.injective (Subtype.ext (Finset.coe_injective (congrArg Subtype.val h))),
        fun S => ⟨e.symm ⟨S.val.toFinset, by rw [coe_toFinset]; exact S.property⟩,
          Subtype.ext (by
            change (((e _).val : Finset (Fin m)) : Set (Fin m)) = _
            rw [e.apply_symm_apply, coe_toFinset])⟩⟩
  refine ⟨e', g, r, c, hr, hc, fun x y => ?_⟩
  have : (e' x).val ∩ (g y).val = (((e x).val ∩ I y : Finset (Fin m)) : Set (Fin m)) := by
    rw [Finset.coe_inter]; rfl
  rw [this, ncard_coe_finset, eq y x, mul_comm (c y)]

end SignProjection.Front
