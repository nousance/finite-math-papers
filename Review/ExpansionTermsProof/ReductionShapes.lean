module

public import Review.ExpansionTermsProof.ReductionWords
public import Review.ExpansionTermsProof.ReductionSum
public import Review.ExpansionGeometry.Solution

@[expose] public section

/-! # Normalized equations of the listed spaces -/

noncomputable section
namespace FiniteMath.Verification.ExpansionTermsReduction

open Finset Filter Module Topology FiniteMath.Boundary
open scoped Classical

variable {m n d N s : ℕ} {ρ δ θ : ℝ}

theorem Pivot.apply {H : Relations m} {p : Fin d ↪ Fin m} {E : Matrix (Fin d) (Fin m) ℝ}
    (h : Pivot H p E) (i k : Fin d) : E i (p k) = if i = k then 1 else 0 := by
  have := congrFun (congrFun h.one i) k
  rwa [Matrix.one_apply] at this

theorem Pivot.mem {H : Relations m} {p : Fin d ↪ Fin m} {E : Matrix (Fin d) (Fin m) ℝ}
    (h : Pivot H p E) (i : Fin d) : E i ∈ H := by
  rw [← h.span]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem pivot_exists (H : Relations m) (hd : finrank ℝ H = d) :
    ∃ (p : Fin d ↪ Fin m) (E : Matrix (Fin d) (Fin m) ℝ), Pivot H p E := by
  subst hd
  obtain ⟨C⟩ := Core.exists_chart H
  refine ⟨C.idx, fun i => (C.read.symm (Pi.single i 1)).val, ?_, ?_⟩
  · refine le_antisymm (Submodule.span_le.mpr ?_) fun u hu => ?_
    · rintro _ ⟨i, rfl⟩
      exact (C.read.symm (Pi.single i 1)).2
    · have h1 : (⟨u, hu⟩ : H) = ∑ i, C.read ⟨u, hu⟩ i • C.read.symm (Pi.single i 1) := by
        apply C.read.injective
        rw [map_sum]
        funext k
        simp [Finset.sum_apply, Pi.single_apply]
      have h2 : u = ∑ i, C.read ⟨u, hu⟩ i • (C.read.symm (Pi.single i 1)).val := by
        have := congrArg Subtype.val h1
        simpa using this
      rw [h2]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · ext i k
    change (C.read.symm (Pi.single i 1)).val (C.idx k) = _
    rw [← C.read_apply, LinearEquiv.apply_symm_apply, Matrix.one_apply, Pi.single_apply]
    exact if_congr eq_comm rfl rfl

/-- A sum of an odd number of signs is odd, and an even number of signs has an even sum. -/
theorem sum_signs {ι : Type*} (S : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ S, c i = 1 ∨ c i = -1) :
    ∃ t : ℤ, ∑ i ∈ S, c i = t ∧ Even (t - S.card) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert a S ha ih =>
    obtain ⟨t, h1, h2⟩ := ih fun i hi => hc i (mem_insert_of_mem hi)
    rw [sum_insert ha, card_insert_of_notMem ha, h1]
    rcases hc a (mem_insert_self _ _) with h | h
    · refine ⟨t + 1, by rw [h]; push_cast; ring, ?_⟩
      push_cast
      rwa [show t + 1 - ((S.card : ℤ) + 1) = t - S.card by ring]
    · refine ⟨t - 1, by rw [h]; push_cast; ring, ?_⟩
      push_cast
      rw [show t - 1 - ((S.card : ℤ) + 1) = t - S.card - 2 by ring]
      exact h2.sub even_two

/-- The free coordinates of a pivot form, in some order. -/
theorem free_order (p : Fin d ↪ Fin m) : ∃ (k : ℕ) (f : Fin k ↪ Fin m),
    d + k = m ∧ ∀ i, i ∈ Set.range f ↔ i ∉ Set.range p := by
  let S := univ.filter fun i => i ∉ Set.range p
  have hS : S.card + d = m := by
    have h1 : (univ.filter fun i => i ∈ Set.range p).card = d := by
      rw [show (univ.filter fun i => i ∈ Set.range p) = univ.map p by ext; simp, card_map]
      simp
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
      fun i => i ∈ Set.range p
    rw [h1, card_univ, Fintype.card_fin] at h2
    change (univ.filter fun i => i ∉ Set.range p).card + d = m
    omega
  refine ⟨S.card, (S.orderEmbOfFin rfl).toEmbedding, by omega, fun i => ?_⟩
  have := S.range_orderEmbOfFin rfl
  change i ∈ Set.range (S.orderEmbOfFin rfl) ↔ _
  rw [this]
  simp [S]

theorem order_equiv {k : ℕ} (p : Fin d ↪ Fin m) (f : Fin k ↪ Fin m)
    (hf : ∀ i, i ∈ Set.range f ↔ i ∉ Set.range p) :
    Function.Bijective (Sum.elim p f) := by
  constructor
  · refine Function.Injective.sumElim p.injective f.injective fun a b h => ?_
    exact (hf (f b)).mp ⟨b, rfl⟩ ⟨a, h⟩
  · intro i
    by_cases hi : i ∈ Set.range p
    · obtain ⟨a, rfl⟩ := hi
      exact ⟨.inl a, rfl⟩
    · obtain ⟨b, rfl⟩ := (hf i).mpr hi
      exact ⟨.inr b, rfl⟩

/-- Signs of the free coordinates of a satisfying sign vector give signs at every pivot. -/
theorem half_accepted (hθ : 1/2 ≤ θ) {H : Relations m} (hH : H ∈ listed θ m d)
    {p : Fin d ↪ Fin m} {E : Matrix (Fin d) (Fin m) ℝ} (h : Pivot H p E) {k : ℕ}
    (f : Fin k ↪ Fin m) (hk : d + k = m) (hf : ∀ i, i ∈ Set.range f ↔ i ∉ Set.range p) :
    2 ^ k < 2 * (FiniteMath.Review.ExpansionGeometry.accepted (E.submatrix id f) 0).card := by
  let V := Expansion.Supp.perp H
  have hbij := order_equiv p f hf
  have hsplit (g : Fin m → ℝ) : ∑ i, g i = ∑ a, g (p a) + ∑ b, g (f b) := by
    rw [← (Equiv.ofBijective _ hbij).sum_comp g, Fintype.sum_sum_type]
    rfl
  have hrow (x : Fin m → Bool) (hx : Core.signs x ∈ V) (i : Fin d) :
      Core.signs x (p i) + ∑ b, E i (f b) * Core.signs x (f b) = 0 := by
    have h1 := Expansion.Supp.mem_perp.mp hx _ (h.mem i)
    rw [hsplit, sum_eq_single i (fun a _ ha => by rw [h.apply, ite_eq_right ha.symm, zero_mul])
      (by simp), h.apply, ite_eq_left rfl, one_mul] at h1
    exact h1
  have hmap : (Core.accepted V).card ≤
      (FiniteMath.Review.ExpansionGeometry.accepted (E.submatrix id f) 0).card := by
    refine card_le_card_of_injOn (fun x => x ∘ f) ?_ ?_
    · intro x hx
      have hx' := Core.mem_accepted.mp hx
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩)
      have h1 := hrow x hx' i
      have h2 : FiniteMath.Review.ExpansionGeometry.output (E.submatrix id f) 0 (x ∘ f) i =
          ∑ b, E i (f b) * Core.signs x (f b) := by
        simp [FiniteMath.Review.ExpansionGeometry.output, Matrix.mulVec, dotProduct, Core.signs]
      rw [h2]
      have h3 : Core.signs x (p i) = 1 ∨ Core.signs x (p i) = -1 := by
        simp only [Core.signs, Function.comp, FiniteMath.Review.ExpansionGeometry.sign]
        cases x (p i) <;> simp
      rcases h3 with h3 | h3
      · right; linarith
      · left; linarith
    · intro x hx y hy hxy
      have hx' := Core.mem_accepted.mp hx
      have hy' := Core.mem_accepted.mp hy
      have hfree (b : Fin k) : x (f b) = y (f b) := congrFun hxy b
      funext i
      obtain ⟨a | b, rfl⟩ := hbij.2 i
      · have h1 := hrow x hx' a
        have h2 := hrow y hy' a
        have h3 : ∑ b, E a (f b) * Core.signs x (f b) = ∑ b, E a (f b) * Core.signs y (f b) :=
          sum_congr rfl fun b _ => by simp only [Core.signs, Function.comp, hfree b]
        exact FiniteMath.Review.ExpansionGeometry.sign_injective
          (show Core.signs x (p a) = Core.signs y (p a) by linarith)
      · exact hfree b
  have hm := hH.2
  rw [fair_eq] at hm
  have h1 : (1/2 : ℝ) ^ (d + 1) < Expansion.fair V := by
    refine lt_of_le_of_lt ?_ hm
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right hθ (by positivity)
  rw [Expansion.fair, one_div_pow, div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at h1
  have h2 : 2 ^ m < (Core.accepted V).card * 2 ^ (d + 1) := by exact_mod_cast h1
  have h3 : 2 ^ k * 2 ^ d < 2 * (Core.accepted V).card * 2 ^ d := by
    rw [← pow_add, Nat.add_comm k d, hk]
    refine h2.trans_eq ?_
    rw [pow_succ]
    ring
  exact (lt_of_mul_lt_mul_right h3 (Nat.zero_le _)).trans_le (Nat.mul_le_mul_left 2 hmap)

/-- The matrix `[I ∣ -A]` is totally unimodular, for every choice of the pivots. -/
theorem unimodular (hθ : 1/2 ≤ θ) {H : Relations m} (hH : H ∈ listed θ m d)
    {p : Fin d ↪ Fin m} {E : Matrix (Fin d) (Fin m) ℝ} (h : Pivot H p E) :
    E.IsTotallyUnimodular := by
  obtain ⟨k, f, hk, hf⟩ := free_order p
  have h1 := FiniteMath.Review.ExpansionGeometry.normalized_unimodular _
    (half_accepted hθ hH h f hk hf)
  let e := Equiv.ofBijective _ (order_equiv p f hf)
  have h2 : E = (Matrix.fromCols (1 : Matrix (Fin d) (Fin d) ℝ) (E.submatrix id f)).submatrix
      id e.symm := by
    ext i j
    obtain ⟨a, rfl⟩ := e.surjective j
    rw [Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases a with a | b
    · exact (h.apply i a).trans (Matrix.one_apply (i := i) (j := a)).symm
    · rfl
  rw [h2]
  exact h1.submatrix _ _

/-- Each row of `A` has odd support of size at most seven. -/
theorem odd_rows (hθ : 1/2 ≤ θ) {H : Relations m} (hH : H ∈ listed θ m d)
    {p : Fin d ↪ Fin m} {E : Matrix (Fin d) (Fin m) ℝ} (h : Pivot H p E) (i : Fin d) :
    Odd (univ.filter fun j => j ∉ Set.range p ∧ E i j ≠ 0).card ∧
      (univ.filter fun j => j ∉ Set.range p ∧ E i j ≠ 0).card ≤ 7 := by
  obtain ⟨k, f, hk, hf⟩ := free_order p
  have ha := half_accepted hθ hH h f hk hf
  have hcard : (univ.filter fun j => j ∉ Set.range p ∧ E i j ≠ 0).card =
      (univ.filter fun b => E.submatrix id f i b ≠ 0).card := by
    rw [← card_map f]
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, Finset.mem_map, Matrix.submatrix_apply, id]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨b, rfl⟩ := (hf j).mpr h1
      exact ⟨b, mem_filter.mpr ⟨mem_univ _, h2⟩, rfl⟩
    · rintro ⟨b, h2, rfl⟩
      exact ⟨(hf _).mp ⟨b, rfl⟩, (mem_filter.mp h2).2⟩
  rw [hcard]
  refine ⟨?_, FiniteMath.Review.ExpansionGeometry.row_support _ 0 ha i⟩
  have hpos : 0 < (FiniteMath.Review.ExpansionGeometry.accepted (E.submatrix id f) 0).card := by
    have : 0 < 2 ^ k := by positivity
    omega
  obtain ⟨x, hx⟩ := card_pos.mp hpos
  have h1 := (mem_filter.mp hx).2 i
  have hu := unimodular hθ hH h
  let c : Fin k → ℝ := fun b => E i (f b) * FiniteMath.Review.ExpansionGeometry.sign (x b)
  have h2 : FiniteMath.Review.ExpansionGeometry.output (E.submatrix id f) 0 x i =
      ∑ b with E.submatrix id f i b ≠ 0, c b := by
    rw [sum_filter]
    simp only [FiniteMath.Review.ExpansionGeometry.output, Matrix.mulVec, dotProduct, add_zero]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : E i (f b) = 0
    · simp [c, hb]
    · simp [c, hb]
  obtain ⟨t, h3, h4⟩ := sum_signs (univ.filter fun b => E.submatrix id f i b ≠ 0) c fun b hb => by
    have h5 : E i (f b) ≠ 0 := (mem_filter.mp hb).2
    have h6 : FiniteMath.Review.ExpansionGeometry.sign (x b) = 1 ∨
        FiniteMath.Review.ExpansionGeometry.sign (x b) = -1 := by
      cases x b <;> simp [FiniteMath.Review.ExpansionGeometry.sign]
    obtain ⟨a, h7⟩ := hu.apply i (f b)
    change E i (f b) * _ = 1 ∨ E i (f b) * _ = -1
    rw [← h7] at h5 ⊢
    clear h1 h2 hx hb
    cases a
    · exact absurd (by simp) h5
    · rcases h6 with h6 | h6 <;> rw [h6] <;> simp
    · rcases h6 with h6 | h6 <;> rw [h6] <;> simp
  rw [h2, h3] at h1
  have h8 : t = 1 ∨ t = -1 := by
    rcases h1 with h1 | h1
    · left; exact_mod_cast h1
    · right; exact_mod_cast h1
  rw [← Int.odd_natCast]
  obtain ⟨r, hr⟩ := h4
  rcases h8 with rfl | rfl
  · exact ⟨-r, by omega⟩
  · exact ⟨-r - 1, by omega⟩

/-- At most `8d` active coordinates. -/
theorem active_le (hθ : 1/2 ≤ θ) {H : Relations m} (hH : H ∈ listed θ m d) :
    (active H).card ≤ 8 * d := by
  obtain ⟨p, E, h⟩ := pivot_exists H hH.1
  have h1 : active H ⊆ univ.biUnion fun i => insert (p i)
      (univ.filter fun j => j ∉ Set.range p ∧ E i j ≠ 0) := by
    intro j hj
    obtain ⟨u, hu, hj⟩ := (mem_filter.mp hj).2
    by_contra hn
    refine hj ?_
    simp only [mem_biUnion, mem_univ, true_and, mem_insert, mem_filter, not_exists, not_or,
      not_and, not_not] at hn
    have h2 : ∀ v ∈ Submodule.span ℝ (Set.range E.row), v j = 0 := fun v hv => by
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨i, rfl⟩ := hv
        refine (hn i).2 ?_
        rintro ⟨a, rfl⟩
        exact (hn a).1 rfl
      | zero => rfl
      | add v w _ _ hv hw => rw [Pi.add_apply, hv, hw, add_zero]
      | smul c v _ hv => rw [Pi.smul_apply, hv, smul_zero]
    exact h2 u (h.span.symm ▸ hu)
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul _ _ 8 fun i _ => ?_).trans (by simp [mul_comm])
  exact (card_insert_le _ _).trans (Nat.succ_le_succ (odd_rows hθ hH h i).2)

theorem listed_finite (hθ : 1/2 ≤ θ) (m d : ℕ) : (listed θ m d).Finite := by
  have hinj : Set.InjOn (fun H : Relations m =>
      {y : Word m | Expansion.wordVec y ∈ Expansion.Supp.perp H}) (listed θ m d) := by
    intro H hH K hK he
    have hc (H : Relations m) (hH : H ∈ listed θ m d) :
        Expansion.closed true (Expansion.Supp.perp H) := by
      refine closed_of_half (Expansion.Supp.finrank_perp_iff.mpr hH.1) (lt_of_le_of_lt ?_
        (fair_eq H ▸ hH.2))
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right hθ (by positivity)
    have h1 := hc H hH
    have h2 := hc K hK
    unfold Expansion.closed Expansion.gridSpan at h1 h2
    have he' : {y : Word m | Expansion.wordVec y ∈ Expansion.Supp.perp H} =
      {y : Word m | Expansion.wordVec y ∈ Expansion.Supp.perp K} := he
    simp only [Expansion.grid, true_or, true_and] at h1 h2
    refine Expansion.Supp.perp_injective ?_
    rw [← h1, ← h2, he']
  exact Set.Finite.of_injOn (t := Set.univ) (fun _ _ => Set.mem_univ _) hinj Set.finite_univ

/-- Every listed space comes from one on at most `8d` labels, by a placement of the labels. -/
theorem listed_type (hθ : 1/2 ≤ θ) {H : Relations m} (hH : H ∈ listed θ m d) :
    ∃ s, s ≤ 8 * d ∧ ∃ K ∈ listed θ s d, ∃ e : Fin s ↪ Fin m,
      H = K.map (Function.ExtendByZero.linearMap ℝ ℝ e) := by
  let e : Fin (active H).card ↪ Fin m := ((active H).orderEmbOfFin rfl).toEmbedding
  have he : Set.range e = active H := (active H).range_orderEmbOfFin rfl
  let K : Relations (active H).card := H.comap (Function.ExtendByZero.linearMap ℝ ℝ e)
  have hK : H = K.map (Function.ExtendByZero.linearMap ℝ ℝ e) := by
    refine le_antisymm (fun u hu => ?_) (Submodule.map_comap_le _ _)
    have h1 : Function.ExtendByZero.linearMap ℝ ℝ e (fun k => u (e k)) = u := by
      funext i
      change Function.extend e (fun k => u (e k)) 0 i = u i
      by_cases hi : i ∈ Set.range e
      · obtain ⟨k, rfl⟩ := hi
        exact e.injective.extend_apply _ _ _
      · rw [Function.extend_apply' _ _ _ (by simpa using hi)]
        rw [he] at hi
        by_contra hn
        exact hi (mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, u, hu, fun h => hn h.symm⟩))
    refine ⟨fun k => u (e k), ?_, h1⟩
    change Function.ExtendByZero.linearMap ℝ ℝ e (fun k => u (e k)) ∈ H
    rwa [h1]
  refine ⟨_, active_le hθ hH, K, ⟨?_, ?_⟩, e, hK⟩
  · rw [← finrank_map e K, ← hK]
    exact hH.1
  · rw [← mass_map 0 0 e K, ← hK]
    exact hH.2

end FiniteMath.Verification.ExpansionTermsReduction
end
