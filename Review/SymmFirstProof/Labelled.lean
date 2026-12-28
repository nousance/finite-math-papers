module

public import Review.SymmFirstProof.Complete
public import Review.SymmFirstProof.TwoSets

@[expose] public section

/-! # The labelled two-sets lemma and labelled tuples -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmFirst
open FiniteMath.SymmCount Finset Matrix
open scoped Classical

/-- The vector `(x,1)`. -/
def withOne (q : ℕ) {G : Type} (x : G → Bool) : G ⊕ Unit → ZMod q :=
  Sum.elim (fun i => if x i then 1 else 0) fun _ => 1

variable {q : ℕ} [Fact q.Prime]

/-- One pair of labels: two families of words with many tests passed under a form of large rank. -/
theorem fibre {η γ C₀ : ℝ} (h2 : TwoSets q η γ C₀) (γ0 : 0 ≤ γ) {G : Type} [Fintype G]
    (M : Matrix (G ⊕ Unit) (G ⊕ Unit) (ZMod q)) (p₀ : ℕ) (hM : 2 * Fintype.card G ≤ M.rank + p₀)
    (S T : Finset (G → Bool)) (hS : S.Nonempty) (hT : T.Nonempty)
    (hd : η * (S.card * T.card) < (((S ×ˢ T).filter fun t =>
      withOne q t.1 ⬝ᵥ M *ᵥ withOne q t.2 = 0 ∨ withOne q t.1 ⬝ᵥ M *ᵥ withOne q t.2 = 1).card : ℝ)) :
    (S.card : ℝ) * T.card ≤ C₀ * (2:ℝ)^((1+γ)*(p₀+2)) := by
  have hr : M.rank ≤ Fintype.card (G ⊕ Unit) := M.rank_le_card_width
  obtain ⟨ν, hν⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨P, Q, hu⟩ := complete M ν hν.symm
  have cG : Fintype.card (G ⊕ Unit) = Fintype.card G + 1 := by simp
  set m := Fintype.card ((G ⊕ Unit) ⊕ Fin ν) with hm
  have hm' : m ≤ p₀ + 2 := by
    rw [hm, Fintype.card_sum, Fintype.card_fin]; omega
  let e : Fin m ≃ (G ⊕ Unit) ⊕ Fin ν := (Fintype.equivFin _).symm
  let W : Matrix (Fin m) (Fin m) (ZMod q) := (fromBlocks M P Q 0).submatrix e e
  have hW : IsUnit W.det := by
    have : W.det = (fromBlocks M P Q 0).det := det_submatrix_equiv_self e _
    rw [this]; convert hu
  let ι : (G → Bool) → Fin m → Bool := fun x =>
    (Sum.elim (Sum.elim x fun _ => true) fun _ => false : (G ⊕ Unit) ⊕ Fin ν → Bool) ∘ e
  have hι : Function.Injective ι := by
    intro x y h
    funext i
    have := congrFun h (e.symm (Sum.inl (Sum.inl i)))
    simpa [ι] using this
  have wι : ∀ x, word q (ι x) = (Sum.elim (withOne q x) 0 : (G ⊕ Unit) ⊕ Fin ν → ZMod q) ∘ e := by
    intro x; funext i
    have : ∀ j, (if (Sum.elim (Sum.elim x fun _ => true) fun _ => false :
        (G ⊕ Unit) ⊕ Fin ν → Bool) j then (1 : ZMod q) else 0) =
        (Sum.elim (withOne q x) 0 : (G ⊕ Unit) ⊕ Fin ν → ZMod q) j := by
      rintro ((j | j) | j)
      · cases h : x j <;> simp [withOne, h]
      · simp [withOne]
      · simp
    exact this (e i)
  have form : ∀ x y, word q (ι x) ⬝ᵥ W *ᵥ word q (ι y) = withOne q x ⬝ᵥ M *ᵥ withOne q y := by
    intro x y
    have h1 : W *ᵥ word q (ι y) = (fromBlocks M P Q 0 *ᵥ Sum.elim (withOne q y) 0) ∘ e := by
      rw [wι, submatrix_mulVec_equiv]
      congr 2
      funext i; simp
    rw [h1, wι, comp_equiv_dotProduct_comp_equiv, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp
  have key := h2.2 m W hW (T.image ι) (S.image ι) (hT.image _) (hS.image _) (by
    rw [card_image_of_injective _ hι, card_image_of_injective _ hι, mul_comm (T.card : ℝ)]
    refine lt_of_lt_of_le hd (Nat.cast_le.2 ?_)
    refine card_le_card_of_injOn (fun t => (ι t.2, ι t.1)) ?_ ?_
    · intro t ht
      obtain ⟨ht, h⟩ := mem_filter.1 (mem_coe.1 ht)
      refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨mem_image_of_mem _ (mem_product.1 ht).2,
        mem_image_of_mem _ (mem_product.1 ht).1⟩, ?_⟩)
      simp only [form]; exact h
    · intro t _ t' _ h
      exact Prod.ext (hι (congrArg Prod.snd h)) (hι (congrArg Prod.fst h)))
  rw [card_image_of_injective _ hι, card_image_of_injective _ hι, mul_comm (T.card : ℝ)] at key
  have C0 := h2.1
  refine key.trans ?_
  have : (m:ℝ) ≤ p₀ + 2 := by exact_mod_cast hm'
  gcongr
  norm_num

/-- Lemma C.4 for a relation which on each pair of labels is bounded as above. -/
theorem labelled_general {Lab W : Type} [Fintype Lab] [Fintype W] (r : Lab × W → Lab × W → Prop)
    (η Z : ℝ) (h0 : 0 < η) (hZ : 0 ≤ Z)
    (hp : ∀ (c c' : Lab) (S T : Finset W), S.Nonempty → T.Nonempty →
      η/2 * (S.card * T.card) < (((S ×ˢ T).filter fun t => r (c, t.1) (c', t.2)).card : ℝ) →
      (S.card : ℝ) * T.card ≤ Z) (X Y : Finset (Lab × W))
    (hd : η * (X.card * Y.card) < (((X ×ˢ Y).filter fun t => r t.1 t.2).card : ℝ)) :
    (X.card : ℝ) * Y.card ≤ 2/η * (Fintype.card Lab : ℝ)^2 * Z := by
  let fib : Finset (Lab × W) → Lab → Finset W := fun X c => (X.filter fun a => a.1 = c).image Prod.snd
  have cf : ∀ X c, (fib X c).card = (X.filter fun a => a.1 = c).card := fun X c =>
    card_image_of_injOn fun a ha b hb h =>
      Prod.ext ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm) h
  have mf : ∀ X c w, w ∈ fib X c ↔ (c, w) ∈ X := by
    intro X c w
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := mem_image.1 h
      obtain ⟨h1, rfl⟩ := mem_filter.1 ha
      exact h1
    · intro h; exact mem_image.2 ⟨(c, w), mem_filter.2 ⟨h, rfl⟩, rfl⟩
  have sf : ∀ X, ∑ c, ((fib X c).card : ℝ) = X.card := by
    intro X
    simp only [cf]
    exact_mod_cast (card_eq_sum_card_fiberwise (f := Prod.fst) (s := X) (t := (univ : Finset Lab))
      (fun _ _ => mem_coe.2 (mem_univ _))).symm
  let N : Lab → Lab → ℕ := fun c c' =>
    ((fib X c ×ˢ fib Y c').filter fun t => r (c, t.1) (c', t.2)).card
  have sN : (((X ×ˢ Y).filter fun t => r t.1 t.2).card : ℝ) ≤ ∑ c, ∑ c', (N c c' : ℝ) := by
    have : ((X ×ˢ Y).filter fun t => r t.1 t.2).card ≤ ∑ c, ∑ c', N c c' := by
      have e : ∑ c, ∑ c', N c c' = ((univ : Finset Lab).sigma fun c => (univ : Finset Lab).sigma
          fun c' => (fib X c ×ˢ fib Y c').filter fun t => r (c, t.1) (c', t.2)).card := by
        rw [card_sigma]
        refine sum_congr rfl fun c _ => ?_
        rw [card_sigma]
      rw [e]
      refine card_le_card_of_injOn (fun t => ⟨t.1.1, t.2.1, (t.1.2, t.2.2)⟩) ?_ ?_
      · intro t ht
        obtain ⟨ht, h⟩ := mem_filter.1 (mem_coe.1 ht)
        obtain ⟨h1, h2⟩ := mem_product.1 ht
        exact mem_coe.2 (mem_sigma.2 ⟨mem_univ _, mem_sigma.2 ⟨mem_univ _, mem_filter.2
          ⟨mem_product.2 ⟨(mf _ _ _).2 h1, (mf _ _ _).2 h2⟩, h⟩⟩⟩)
      · rintro ⟨⟨a, b⟩, c, d⟩ _ ⟨⟨a', b'⟩, c', d'⟩ _ h
        simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
    exact_mod_cast this
  have each : ∀ c c', (N c c' : ℝ) ≤ Z + η/2 * ((fib X c).card * (fib Y c').card) := by
    intro c c'
    by_cases h : η/2 * ((fib X c).card * (fib Y c').card : ℝ) < N c c'
    · have n1 : 0 < N c c' := by
        have : (0:ℝ) < N c c' := lt_of_le_of_lt (by positivity) h
        exact_mod_cast this
      obtain ⟨t, ht⟩ := card_pos.1 n1
      obtain ⟨h1, h2⟩ := mem_product.1 (mem_filter.1 ht).1
      have h3 := hp c c' _ _ ⟨_, h1⟩ ⟨_, h2⟩ h
      have h4 : (N c c' : ℝ) ≤ (fib X c).card * (fib Y c').card := by
        have := card_filter_le (fib X c ×ˢ fib Y c') (fun t => r (c, t.1) (c', t.2))
        rw [card_product] at this; exact_mod_cast this
      have : 0 ≤ η/2 * ((fib X c).card * (fib Y c').card : ℝ) := by positivity
      linarith
    · linarith [not_lt.1 h]
  have tot : ∑ c, ∑ c', (N c c' : ℝ) ≤ (Fintype.card Lab : ℝ)^2 * Z + η/2 * (X.card * Y.card) := by
    refine (sum_le_sum fun c _ => sum_le_sum fun c' _ => each c c').trans (le_of_eq ?_)
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    rw [← sum_mul, sf, sf]; ring
  have : η/2 * (X.card * Y.card : ℝ) ≤ (Fintype.card Lab : ℝ)^2 * Z := by linarith
  have e : 2/η * (Fintype.card Lab : ℝ)^2 * Z = ((Fintype.card Lab : ℝ)^2 * Z) / (η/2) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]; linarith

end FiniteMath.SymmFirst
