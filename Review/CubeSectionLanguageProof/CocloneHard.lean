module

public import Review.CubeSectionLanguageProof.CocloneEasy
public import Review.CubeSectionLanguageProof.PostCase

@[expose] public section

/-! # Corollary 11.7: clones without `maj` and `x + y + z`

By Post's classification (`PostCase`) such a clone lies in one of five clones. Each of them preserves a
relation of arity three or four that does not satisfy (CA): the clauses `x ∨ y ∨ z`, `¬x ∨ ¬y ∨ ¬z`,
`¬x ∨ ¬y ∨ z`, `x ∨ y ∨ ¬z`, and for `N` the relation of the pairs of bits `(z₁, z₂)` and `(x, y)` with
`¬x ∨ ¬y` if `(z₁, z₂) = (0, 1)` and `x ∨ y` if `(z₁, z₂) = (1, 0)`. Theorem 11.5 applies to it. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionCoclones.Bridge

open Finset Filter
open scoped Classical

variable {C : ∀ m, Set (Operation m)}

/-- A nonempty relation preserved by the operations of `C` with at least one argument lies in `Inv C`:
an operation without arguments gives a constant operation of one argument. -/
theorem inv_of_pos (hC : IsClone C) {R : Relation} (hne : R.tuples.Nonempty)
    (h : ∀ m, 1 ≤ m → ∀ f ∈ C m, Preserves f R) : R ∈ Inv C := by
  intro m f hf
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · intro t _
    obtain ⟨a, ha⟩ := hne
    have h1 := h 1 le_rfl _ (hC.comp f (fun i => i.elim0 : Fin 0 → Operation 1) hf fun i => i.elim0)
      (fun _ => a) fun _ => ha
    convert h1 using 3
  · exact h m hm f hf

/-- The clause `¬x ∨ ¬y ∨ z`. -/
def impl3 : Relation := ⟨3, by norm_num, {x | x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 1}⟩

/-- The clause `x ∨ y ∨ ¬z`. -/
def coimpl3 : Relation := ⟨3, by norm_num, {x | x 0 = 1 ∨ x 1 = 1 ∨ x 2 = 0}⟩

/-- The relation of arity four for the clone `N`. -/
def quad4 : Relation := ⟨4, by norm_num, {x | x 0 = x 1 ∨ (x 0 = 0 ∧ x 1 = 1 ∧ (x 2 = 0 ∨ x 3 = 0)) ∨
  (x 0 = 1 ∧ x 1 = 0 ∧ (x 2 = 1 ∨ x 3 = 1))}⟩

theorem ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 :=
  (CubeSectionLanguages.Lang.zmod2_cases a).resolve_left h

theorem ne_one {a : ZMod 2} (h : a ≠ 1) : a = 0 :=
  (CubeSectionLanguages.Lang.zmod2_cases a).resolve_right h

/-- The conjunctions and the constants preserve `¬x ∨ ¬y ∨ z`. -/
theorem cloneE_impl3 {m : ℕ} {f : Operation m} (hf : f ∈ cloneE m) : Preserves f impl3 := by
  intro t ht
  rcases hf with ⟨c, hc⟩ | ⟨S, -, hS⟩
  · show f _ = 0 ∨ f _ = 0 ∨ f _ = 1
    simp only [hc]
    rcases CubeSectionLanguages.Lang.zmod2_cases c with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · let u : Fin m → Fin 3 → ZMod 2 := t
    have ht' : ∀ i, u i 0 = 0 ∨ u i 1 = 0 ∨ u i 2 = 1 := ht
    show f (fun i => u i 0) = 0 ∨ f (fun i => u i 1) = 0 ∨ f (fun i => u i 2) = 1
    simp only [hS]
    by_contra hc
    push Not at hc
    obtain ⟨h0, h1, h2⟩ := hc
    rw [prod_ne_zero_iff] at h0 h1
    exact h2 (prod_eq_one fun i hi => ((ht' i).resolve_left (h0 i hi)).resolve_left (h1 i hi))

/-- The disjunctions and the constants preserve `x ∨ y ∨ ¬z`. -/
theorem cloneV_coimpl3 {m : ℕ} {f : Operation m} (hf : f ∈ cloneV m) : Preserves f coimpl3 := by
  intro t ht
  rcases hf with ⟨c, hc⟩ | ⟨S, -, hS⟩
  · show f _ = 1 ∨ f _ = 1 ∨ f _ = 0
    simp only [hc]
    rcases CubeSectionLanguages.Lang.zmod2_cases c with h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · let u : Fin m → Fin 3 → ZMod 2 := t
    have ht' : ∀ i, u i 0 = 1 ∨ u i 1 = 1 ∨ u i 2 = 0 := ht
    show f (fun i => u i 0) = 1 ∨ f (fun i => u i 1) = 1 ∨ f (fun i => u i 2) = 0
    simp only [hS]
    by_contra hc
    push Not at hc
    obtain ⟨h0, h1, h2⟩ := hc
    have e1 : ∀ a : ZMod 2, 1 + a ≠ 1 ↔ a ≠ 0 := by decide
    have e2 : ∀ a : ZMod 2, 1 + a ≠ 0 ↔ a ≠ 1 := by decide
    rw [e1, prod_ne_zero_iff] at h0 h1
    rw [e2] at h2
    refine h2 (prod_eq_one fun i hi => ?_)
    rw [((ht' i).resolve_left ((e2 _).1 (h0 i hi))).resolve_left ((e2 _).1 (h1 i hi)), add_zero]

/-- The constants, the projections and their negations preserve the relation of arity four. -/
theorem cloneN_quad4 {m : ℕ} {f : Operation m} (hf : f ∈ cloneN m) : Preserves f quad4 := by
  intro t ht
  let u : Fin m → Fin 4 → ZMod 2 := t
  let P : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2 → Prop := fun a b c d =>
    a = b ∨ (a = 0 ∧ b = 1 ∧ (c = 0 ∨ d = 0)) ∨ (a = 1 ∧ b = 0 ∧ (c = 1 ∨ d = 1))
  have ht' : ∀ i, P (u i 0) (u i 1) (u i 2) (u i 3) := ht
  show P (f fun i => u i 0) (f fun i => u i 1) (f fun i => u i 2) (f fun i => u i 3)
  rcases hf with ⟨c, hc⟩ | ⟨i, hi | hi⟩
  · simp only [hc]
    exact Or.inl rfl
  · simp only [hi]
    exact ht' i
  · simp only [hi]
    have neg : ∀ a b c d : ZMod 2, P a b c d → P (a+1) (b+1) (c+1) (d+1) := by
      simp only [P]; decide
    exact neg _ _ _ _ (ht' i)

/-! ## None of the five relations satisfies (CA) -/

theorem not_ca_three {R : CubeSectionLanguages.Relation} {ξ : Fin R.arity → ZMod 2}
    (h3 : R.arity = 3) (h : ∀ x, x ∈ R.tuples ↔ x ≠ ξ) : ¬ CubeSectionLanguages.CA {R} :=
  CubeSectionLanguages.Lang.not_ca_clause rfl h3 (ξ := ξ) (Set.ext h)

theorem not_ca_or3 : ¬ CA {or3} := by
  rw [ca_iff, lang_singleton]
  refine not_ca_three (R := toL or3) (ξ := (![0,0,0] : Fin 3 → ZMod 2)) rfl ?_
  show ∀ x : Fin 3 → ZMod 2, (x 0 = 1 ∨ x 1 = 1 ∨ x 2 = 1) ↔ x ≠ ![0,0,0]
  decide

theorem not_ca_nand3 : ¬ CA {nand3} := by
  rw [ca_iff, lang_singleton]
  refine not_ca_three (R := toL nand3) (ξ := (![1,1,1] : Fin 3 → ZMod 2)) rfl ?_
  show ∀ x : Fin 3 → ZMod 2, (x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0) ↔ x ≠ ![1,1,1]
  decide

theorem not_ca_impl3 : ¬ CA {impl3} := by
  rw [ca_iff, lang_singleton]
  refine not_ca_three (R := toL impl3) (ξ := (![1,1,0] : Fin 3 → ZMod 2)) rfl ?_
  show ∀ x : Fin 3 → ZMod 2, (x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 1) ↔ x ≠ ![1,1,0]
  decide

theorem not_ca_coimpl3 : ¬ CA {coimpl3} := by
  rw [ca_iff, lang_singleton]
  refine not_ca_three (R := toL coimpl3) (ξ := (![0,0,1] : Fin 3 → ZMod 2)) rfl ?_
  show ∀ x : Fin 3 → ZMod 2, (x 0 = 1 ∨ x 1 = 1 ∨ x 2 = 0) ↔ x ≠ ![0,0,1]
  decide

theorem not_ca_quad4 : ¬ CA {quad4} := by
  rw [ca_iff, lang_singleton]
  let P : (Fin 4 → ZMod 2) → Prop := fun x => x 0 = x 1 ∨
    (x 0 = 0 ∧ x 1 = 1 ∧ (x 2 = 0 ∨ x 3 = 0)) ∨ (x 0 = 1 ∧ x 1 = 0 ∧ (x 2 = 1 ∨ x 3 = 1))
  have hx : P ![0,1,0,0] ∧ P ![0,1,1,0] ∧ P ![0,1,0,1] ∧
      ¬ P (![0,1,0,0] + ![0,1,1,0] + ![0,1,0,1]) := by
    simp only [P]; decide
  have h0 : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := by decide
  have h1 : (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := by decide
  refine CubeSectionLanguages.Lang.not_ca_of (R := toL quad4) rfl
    ({0, 1} : Finset (Fin 4)) (0 : Fin 4 → ZMod 2) ?_ (![0,1,0,0] : Fin 4 → ZMod 2)
    (![0,1,1,0] : Fin 4 → ZMod 2) (![0,1,0,1] : Fin 4 → ZMod 2) hx.1 hx.2.1 hx.2.2.1 ?_ ?_ hx.2.2.2
  · exact fun x hx => Or.inl ((hx (0 : Fin 4) h0).trans (hx (1 : Fin 4) h1).symm)
  · show ∀ i ∈ ({0, 1} : Finset (Fin 4)),
      (![0,1,1,0] : Fin 4 → ZMod 2) i = (![0,1,0,0] : Fin 4 → ZMod 2) i
    decide
  · show ∀ i ∈ ({0, 1} : Finset (Fin 4)),
      (![0,1,0,1] : Fin 4 → ZMod 2) i = (![0,1,0,0] : Fin 4 → ZMod 2) i
    decide

/-- A clone in one of the five clones has a relation of arity at most four without (CA). -/
theorem exists_not_ca (hC : IsClone C) (h : InFive C) : ∃ R ∈ Inv C, R.arity ≤ 4 ∧ ¬ CA {R} := by
  rcases h with h | h | h | h | h
  · exact ⟨or3, inv_of_pos hC ⟨fun _ => 1, Or.inl rfl⟩ (fun m hm f hf => h m hm hf),
      by simp [or3], not_ca_or3⟩
  · exact ⟨nand3, inv_of_pos hC ⟨fun _ => 0, Or.inl rfl⟩ (fun m hm f hf => h m hm hf),
      by simp [nand3], not_ca_nand3⟩
  · exact ⟨impl3, inv_of_pos hC ⟨fun _ => 0, Or.inl rfl⟩ (fun m hm f hf => cloneE_impl3 (h m hm hf)),
      by simp [impl3], not_ca_impl3⟩
  · exact ⟨coimpl3, inv_of_pos hC ⟨fun _ => 1, Or.inl rfl⟩
      (fun m hm f hf => cloneV_coimpl3 (h m hm hf)), by simp [coimpl3], not_ca_coimpl3⟩
  · exact ⟨quad4, inv_of_pos hC ⟨fun _ => 0, Or.inl rfl⟩ (fun m hm f hf => cloneN_quad4 (h m hm hf)),
      by simp [quad4], not_ca_quad4⟩

/-- A step of Corollary 11.7, third item, the part after Post's classification. -/
theorem five_case_proof (C : ∀ m, Set (Operation m)) (hC : IsClone C) (h : InFive C) :
    (∃ R ∈ Inv C, R.arity ≤ 4 ∧ ¬ CA {R}) ∧
    ∃ b : ℕ, (b = 1 ∨ b = 2) ∧ ∀ D : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ k in atTop, c * k^D ≤ (counts (Inv C) (k+b) ∩ Set.Icc (2^k) (2^(k+b))).ncard := by
  obtain ⟨R, hR, h4, hca⟩ := exists_not_ca hC h
  refine ⟨⟨R, hR, h4, hca⟩, ?_⟩
  rw [ca_iff, lang_singleton] at hca
  obtain ⟨b, h1, h2, h3⟩ := CubeSectionLanguages.Lang.necessary_proof _ hca
  have hb := h2 4 (by rintro S rfl; exact h4)
  refine ⟨b, by omega, fun D => ?_⟩
  obtain ⟨c, hc, hev⟩ := h3 D
  refine ⟨c, hc, hev.mono fun k hk => hk.trans ?_⟩
  rw [counts_eq]
  have hsub : CubeSectionLanguages.counts {toL R} (k+b) ∩ Set.Icc (2^k) (2^(k+b)) ⊆
      CubeSectionLanguages.counts (lang (Inv C)) (k+b) ∩ Set.Icc (2^k) (2^(k+b)) :=
    Set.inter_subset_inter_left _ (CubeSectionLanguages.Lang.counts_mono
      (by rintro S rfl; exact toL_mem hR) _)
  exact_mod_cast Set.ncard_le_ncard hsub
    ((CubeSectionLanguages.Lang.counts_finite _ _).subset Set.inter_subset_left)

/-- Corollary 11.7, third item. -/
theorem other_case_proof (C : ∀ m, Set (Operation m)) (hC : IsClone C)
    (h₁ : maj ∉ C 3) (h₂ : minority ∉ C 3) :
    (∃ R ∈ Inv C, R.arity ≤ 4 ∧ ¬ CA {R}) ∧
    ∃ b : ℕ, (b = 1 ∨ b = 2) ∧ ∀ D : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ k in atTop, c * k^D ≤ (counts (Inv C) (k+b) ∩ Set.Icc (2^k) (2^(k+b))).ncard :=
  five_case_proof C hC (Post.postCase C hC h₁ h₂)

/-- Polynomially many counts above each density need `maj` or `x + y + z`. -/
theorem mem_of_polynomial (hC : IsClone C) (h : ∀ α : ℝ, 0 < α → ∃ K e : ℕ, ∀ k,
      {q ∈ counts (Inv C) k | α * 2^k ≤ q}.ncard ≤ K * (k+1)^e) : maj ∈ C 3 ∨ minority ∈ C 3 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨R, hR, -, hca⟩, -⟩ := other_case_proof C hC hc.1 hc.2
  simp only [counts_eq] at h
  have h1 : CA (Inv C) := (ca_iff _).2 (CubeSectionLanguages.Lang.ca_of_polynomial h)
  exact hca fun S hS => h1 S (by rw [show S = R from hS]; exact hR)

/-- Corollary 11.7, last sentence. -/
theorem coclones_proof (C : ∀ m, Set (Operation m)) (hC : IsClone C) :
    ((maj ∈ C 3 ∨ minority ∈ C 3) ↔ ∀ α : ℝ, 0 < α → ∃ T : ℕ, ∀ k, ∀ q ∈ counts (Inv C) k,
      α * 2^k ≤ q → IsPowerSum T q) ∧
    ((maj ∈ C 3 ∨ minority ∈ C 3) ↔ ∀ α : ℝ, 0 < α → ∃ K e : ℕ, ∀ k,
      {q ∈ counts (Inv C) k | α * 2^k ≤ q}.ncard ≤ K * (k+1)^e) := by
  refine ⟨⟨fun h => (coclones_of_mem_proof C h).1, fun h => mem_of_polynomial hC fun α h0 => ?_⟩,
    ⟨fun h => (coclones_of_mem_proof C h).2, mem_of_polynomial hC⟩⟩
  obtain ⟨T, hT⟩ := h α h0
  exact polynomial_of_sums hT

end FiniteMath.Verification.CubeSectionCoclones.Bridge
