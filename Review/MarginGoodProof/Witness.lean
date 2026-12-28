module

public import Review.MarginGoodProof.Relations

@[expose] public section

/-! # The data attached to a table of positive deficiency -/

noncomputable section
namespace MarginGood
open Finset Matrix Module
open scoped Classical

variable {m n k : ℕ}

lemma bit_ne {x : ZMod 2} : x + 1 ≠ 0 ↔ x = 0 := by revert x; decide

/-- The pivots and the set U in both ranges. -/
theorem pivot_data (l : Fin m → Dual (ZMod 2) (Fin (k + 1) → ZMod 2)) (hone : ∀ i, l i (fun _ => 1) = 1)
    (sep : ∀ z, (∀ i, l i z = 0) → z = 0) (W : ℕ) (first : Prop) (h1 : first → (k + 1) * W < m) :
    ∃ (S : Submodule (ZMod 2) (Fin (k + 1) → ZMod 2)) (U P Q : Finset (Fin m)) (i₀ : Fin m),
      P ⊆ U ∧ Disjoint Q U ∧ i₀ ∉ U ∧ i₀ ∉ Q ∧ #P + #Q = k ∧
      (∀ x, (∀ i ∈ P, l i x = 0) → l i₀ x = 0 → (∀ i ∈ Q, l i x = 0) → x = 0) ∧
      (∀ a ∈ P, ∃ x ∈ S, ∀ i ∈ P, l i x = if i = a then 1 else 0) ∧
      (first → (∀ z ∈ S, ∀ i ∉ U, l i z = 0) ∧ #U ≤ #P * W) ∧
      (¬ first → U = P ∧ ∃ s : Fin #P → (Fin (k + 1) → ZMod 2), (∀ a, #(supp l ∅ (s a)) ≤ W) ∧
        S = Submodule.span (ZMod 2) (Set.range s)) ∧
      ∀ z, z ≠ 0 → (∀ i ∈ P, l i z = 0) → l i₀ z = 0 → ∀ u : ZMod 2, W < #{i | i ∉ U ∧ l i z = u} + k := by
  have dimE : finrank (ZMod 2) (Fin (k + 1) → ZMod 2) = k + 1 := by simp
  -- the two values in terms of supports
  have both : ∀ (U : Finset (Fin m)) (z : Fin (k + 1) → ZMod 2) (B : ℕ), B < #(supp l U z) →
      B < #(supp l U (z + fun _ => 1)) → ∀ u : ZMod 2, B < #{i | i ∉ U ∧ l i z = u} := by
    intro U z B a b u
    have c01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases c01 u with rfl | rfl
    · refine b.trans_le (card_le_card fun i hi => ?_)
      obtain ⟨-, h2, h3⟩ := mem_filter.1 hi
      rw [map_add, hone, bit_ne] at h3
      exact mem_filter.2 ⟨mem_univ _, h2, h3⟩
    · refine a.trans_le (card_le_card fun i hi => ?_)
      obtain ⟨-, h2, h3⟩ := mem_filter.1 hi
      exact mem_filter.2 ⟨mem_univ _, h2, (c01 _).resolve_left h3⟩
  by_cases hf : first
  · obtain ⟨S, U, cU, van, long⟩ := short_first l W
    have oneS : (fun _ => 1) ∉ S := by
      intro h
      have all : U = univ := by
        ext i; simp only [mem_univ, iff_true]
        by_contra hi
        have := van _ h i hi
        rw [hone] at this; exact one_ne_zero this
      have h2 := Submodule.finrank_le S
      rw [dimE] at h2
      rw [all, card_univ, Fintype.card_fin] at cU
      have := h1 hf
      have := Nat.mul_le_mul_right W h2
      omega
    obtain ⟨P, Q, i₀, PU, QA, h0, -, h0Q, -, cP, cE, sepb, dual, off⟩ := frame l _ hone S oneS (U : Set (Fin m))
      ((U : Set (Fin m))ᶜ) (by
        intro x hx h
        apply sep; intro i
        by_cases hi : i ∈ U
        · exact h i hi
        · exact van x hx i hi) (by
        intro x h
        by_contra hx
        have := long x hx
        have e : supp l U x = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi
          obtain ⟨-, h2, h3⟩ := mem_filter.1 hi
          exact h3 (h i h2)
        rw [e, card_empty] at this
        omega)
    refine ⟨S, U, P, Q, i₀, by exact_mod_cast PU, ?_, h0, h0Q, by omega, sepb, dual,
      fun _ => ⟨van, by rw [cP]; exact cU⟩, fun h => absurd hf h, ?_⟩
    · rw [disjoint_left]; intro i hi; exact QA hi
    · intro z hz zP z0 u
      obtain ⟨o1, o2⟩ := off z hz zP z0
      exact (both U z W (long z o1) (long _ o2) u).trans_le (Nat.le_add_right _ _)
  · obtain ⟨d, s, sW, li, no, long⟩ := short_second l (fun _ => 1) (by
      intro h; exact one_ne_zero (congrFun h 0)) W
    set S := Submodule.span (ZMod 2) (Set.range s) with hS
    have dS : finrank (ZMod 2) S = d := by
      rw [hS, finrank_span_eq_card li, Fintype.card_fin]
    obtain ⟨P, Q, i₀, -, -, -, h0P, h0Q, PQ, cP, cE, sepb, dual, off⟩ := frame l _ hone S no Set.univ Set.univ
      (fun x _ h => sep x fun i => h i trivial) (fun x h => by rw [sep x fun i => h i trivial]; exact S.zero_mem)
    obtain rfl : #P = d := cP.trans dS
    refine ⟨S, P, P, Q, i₀, subset_rfl, PQ.symm, h0P, h0Q, by omega, sepb, dual, fun h => absurd h hf,
      fun _ => ⟨rfl, s, sW, rfl⟩, ?_⟩
    intro z hz zP z0 u
    obtain ⟨o1, o2⟩ := off z hz zP z0
    have two : ∀ x : Fin (k + 1) → ZMod 2, x + (fun _ => 1) + (fun _ => 1) = x := by
      intro x; funext b
      have : ∀ c : ZMod 2, c + 1 + 1 = c := by decide
      exact this (x b)
    have := both ∅ z W (long z o1 o2) (long _ o2 (by rw [two]; exact o1)) u
    refine this.trans_le ?_
    have : ({i | i ∉ (∅ : Finset (Fin m)) ∧ l i z = u} : Finset (Fin m)) ⊆ univ.filter (fun i => i ∉ P ∧ l i z = u) ∪ P := by
      intro i hi
      by_cases h : i ∈ P
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h, (mem_filter.1 hi).2.2⟩)
    have := (card_le_card this).trans (card_union_le _ _)
    omega

/-- Lemma 4.1 for a general weight W, with coefficients in the ring of rational numbers
with odd denominators. -/
theorem witness {c : ℕ} (hc : 0 < c) (X : Fin m → Fin (n + 1) → Bool)
    (col : ∀ j, #{i | X i j = true} = c) (hk : k ≤ m) (hr : (tab ℝ X).rank ≤ m - k) (W : ℕ) (first : Prop)
    (h1 : first → (k + 1) * W < m) :
    ∃ (k₁ r : ℕ) (U : Finset (Fin m)) (P : Fin k₁ ↪ Fin m) (i₀ : Fin m) (ι : Fin r ↪ Fin m)
      (w : Fin k₁ → Fin m → ZMod 2) (V : Fin m → Fin r → OddQ),
      k₁ + r = k ∧ (∀ a, P a ∈ U) ∧ i₀ ∉ U ∧ (∀ l, ι l ∉ U ∧ ι l ≠ i₀) ∧
      (∀ a b, w a (P b) = if a = b then 1 else 0) ∧
      (∀ a, ∃ q, ∀ j, ∑ i, (if X i j then w a i else 0) = q) ∧
      (first → (∀ a, ∀ i ∉ U, w a i = 0) ∧ #U ≤ k₁ * W) ∧
      (¬ first → U = univ.map P ∧ ∃ σ : Fin k₁ → Fin m → ZMod 2, (∀ a, #{i | σ a i ≠ 0} ≤ W) ∧
        ∀ a, w a ∈ Submodule.span (ZMod 2) (Set.range σ)) ∧
      (∀ l, (∀ a, V (P a) l = 0) ∧ V i₀ l = 0 ∧ ∀ l', V (ι l') l = if l' = l then 1 else 0) ∧
      (∀ l, ∃ q, ∀ j, ∑ i, (if X i j then V i l else 0) = q) ∧
      ∀ z : Fin r → ZMod 2, z ≠ 0 → ∀ u : ZMod 2, W < #{i | i ∉ U ∧ ∑ l, par (V i l) * z l = u} + k := by
  obtain ⟨I, A, a1, a2, a3⟩ := dyadic_matrix hc X col hk hr
  set l := reader (fun i b => par (A i b)) with hl
  have hone : ∀ i, l i (fun _ => 1) = 1 := by
    intro i
    rw [hl, reader_apply]
    simp only [mul_one, ← map_sum, a2, map_one]
  have sep : ∀ z, (∀ i, l i z = 0) → z = 0 := by
    intro z h
    funext b
    have := h (I b)
    rw [hl, reader_apply] at this
    simpa [a1, apply_ite par] using this
  have entry : ∀ (i : Fin m) (j : Fin (n + 1)) (x : OddQ), tab OddQ X i j * x = if X i j then x else 0 := by
    intro i j x; simp only [tab, Matrix.of_apply]; split_ifs <;> simp
  simp only [entry] at a3
  have const : ∀ z, ∃ q, ∀ j, ∑ i, (if X i j then l i z else 0) = q := by
    intro z
    refine ⟨∑ b, par (∑ i, if X i 0 then A i b else 0) * z b, fun j => ?_⟩
    simp only [← a3 _ j, map_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    rw [hl]
    split_ifs
    · rw [reader_apply]
    · simp
  obtain ⟨S, U, P, Q, i₀, PU, QU, h0, h0Q, cPQ, sepb, dual, f1, f2, cnt⟩ := pivot_data l hone sep W first h1
  -- the new pivots
  let eP : Fin #P ≃ P := P.equivFin.symm
  let eQ : Fin #Q ≃ Q := Q.equivFin.symm
  let κ : (Fin #P ⊕ Fin #Q) ⊕ Unit ≃ Fin (k + 1) :=
    Fintype.equivFinOfCardEq (by simp [cPQ])
  let e : Fin (k + 1) → Fin m := fun c => Sum.elim (Sum.elim (fun a => (eP a : Fin m)) fun a => (eQ a : Fin m))
    (fun _ => i₀) (κ.symm c)
  have eκ : ∀ x, e (κ x) = Sum.elim (Sum.elim (fun a => (eP a : Fin m)) fun a => (eQ a : Fin m)) (fun _ => i₀) x := by
    intro x; simp only [e, Equiv.symm_apply_apply]
  obtain ⟨A', b1, b2, b3⟩ := change_pivots A e (by
    intro z h
    apply sepb
    · intro i hi
      have := h (κ (.inl (.inl (eP.symm ⟨i, hi⟩))))
      rw [eκ] at this
      simpa using this
    · have := h (κ (.inr ()))
      rw [eκ] at this; exact this
    · intro i hi
      have := h (κ (.inl (.inr (eQ.symm ⟨i, hi⟩))))
      rw [eκ] at this
      simpa using this)
  obtain ⟨Pe, hPe⟩ : ∃ Pe : Fin #P ↪ Fin m, ∀ a, Pe a = eP a :=
    ⟨⟨fun a => eP a, fun a b h => eP.injective (Subtype.ext h)⟩, fun _ => rfl⟩
  obtain ⟨Qe, hQe⟩ : ∃ Qe : Fin #Q ↪ Fin m, ∀ a, Qe a = eQ a :=
    ⟨⟨fun a => eQ a, fun a b h => eQ.injective (Subtype.ext h)⟩, fun _ => rfl⟩
  choose x xS hx using fun a : Fin #P => dual (eP a) (eP a).2
  refine ⟨#P, #Q, U, Pe, i₀, Qe, fun a i => l i (x a),
    fun i b => A' i (κ (.inl (.inr b))), cPQ, fun a => by rw [hPe]; exact PU (eP a).2, h0, ?_, ?_, fun a => const _, ?_, ?_, ?_, ?_, ?_⟩
  · intro b; rw [hQe]; exact ⟨disjoint_left.1 QU (eQ b).2, fun h => h0Q (h ▸ (eQ b).2)⟩
  · intro a b
    rw [hPe]
    have := hx a (eP b) (eP b).2
    refine this.trans ?_
    by_cases h : a = b
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right]
      intro h'; exact h (eP.injective (Subtype.ext h')).symm
  · intro h
    obtain ⟨g1, g2⟩ := f1 h
    exact ⟨fun a i hi => g1 _ (xS a) i hi, g2⟩
  · intro h
    obtain ⟨g1, s, g2, g3⟩ := f2 h
    refine ⟨?_, fun a i => l i (s a), ?_, ?_⟩
    · rw [g1]
      ext i
      simp only [mem_map, mem_univ, true_and, hPe]
      constructor
      · intro hi; exact ⟨eP.symm ⟨i, hi⟩, by rw [Equiv.apply_symm_apply]⟩
      · rintro ⟨a, rfl⟩; exact (eP a).2
    · intro a
      refine le_trans (le_of_eq ?_) (g2 a)
      simp only [supp, notMem_empty, not_false_eq_true, true_and]
    · intro a
      let L : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) := LinearMap.pi l
      have h2 : L (x a) ∈ Submodule.map L S := Submodule.mem_map_of_mem (xS a)
      rw [g3, Submodule.map_span, ← Set.range_comp] at h2
      exact h2
  · intro b
    refine ⟨fun a => ?_, ?_, fun b' => ?_⟩
    · have := b1 (κ (.inl (.inl a))) (κ (.inl (.inr b)))
      rw [eκ] at this
      rw [hPe]
      simpa using this
    · have := b1 (κ (.inr ())) (κ (.inl (.inr b)))
      rw [eκ] at this
      simpa using this
    · have := b1 (κ (.inl (.inr b'))) (κ (.inl (.inr b)))
      rw [eκ] at this
      rw [hQe]
      simpa [eq_comm] using this
  · intro b
    obtain ⟨q, hq⟩ := b2 (κ (.inl (.inr b)))
    refine ⟨∑ c, (∑ i, if X i 0 then A i c else 0) * q c, fun j => ?_⟩
    simp only [hq, ← a3 _ j, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    split_ifs <;> simp
  · intro z hz u
    let y : Fin (k + 1) → ZMod 2 := fun c => Sum.elim (Sum.elim (fun _ => 0) z) (fun _ => 0) (κ.symm c)
    obtain ⟨z', hz'⟩ := b3 y
    have val : ∀ i, ∑ b, par (A' i (κ (.inl (.inr b)))) * z b = l i z' := by
      intro i
      rw [← hz', ← κ.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [y]
    have at_piv : ∀ d, l (e (κ d)) z' = y (κ d) := by
      intro d
      rw [← hz']
      simp [b1, apply_ite par]
    have at_piv' : ∀ d : (Fin #P ⊕ Fin #Q) ⊕ Unit, l (Sum.elim (Sum.elim (fun a => (eP a : Fin m)) fun a => (eQ a : Fin m)) (fun _ => i₀) d) z' =
        Sum.elim (Sum.elim (fun _ => 0) z) (fun _ => 0) d := by
      intro d
      rw [← eκ, at_piv]; simp only [y, Equiv.symm_apply_apply]
    simp only [val]
    apply cnt
    · rintro rfl
      apply hz
      funext b
      have := at_piv' (.inl (.inr b))
      simpa using this.symm
    · intro i hi
      have := at_piv' (.inl (.inl (eP.symm ⟨i, hi⟩)))
      simpa using this
    · exact at_piv' (.inr ())

end MarginGood
