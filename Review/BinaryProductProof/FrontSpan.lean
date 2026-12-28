module

public import Review.BinaryProductProof.FrontDefs

@[expose] public section

/-! # Products of zero-one functions and the cliques of a graph

For functions `z_i` with values zero and one on a finite set, a product `z_I` is a combination
of the products over cliques, if each product of two functions that are not joined is a
combination of earlier ones. So a set of points that the functions separate has at most as
many points as the graph has cliques. -/

noncomputable section
namespace SignProjection.Front

open Set Module
open scoped Classical

variable {X ι : Type} {w : ι → ℤ} {z : ι → X → ℝ}

theorem zero_or_one {f : X → ℝ} (h : f * f = f) (x : X) : f x = 0 ∨ f x = 1 := by
  have h' : f x * f x = f x := congrFun h x
  rcases mul_eq_zero.1 (by linarith : f x * (f x - 1) = 0) with h | h
  · exact .inl h
  · exact .inr (by linarith)

theorem monomial_empty : monomial z ∅ = 1 := by simp [monomial]

theorem monomial_single (i : ι) : monomial z {i} = z i := by simp [monomial]

theorem monomial_insert (bin : ∀ i, z i * z i = z i) (i : ι) (I : Finset ι) :
    z i * monomial z I = monomial z (insert i I) := by
  by_cases h : i ∈ I
  · rw [Finset.insert_eq_of_mem h, monomial, ← Finset.mul_prod_erase I z h, ← mul_assoc, bin]
  · rw [monomial, monomial, Finset.prod_insert h]

theorem monomial_mul (bin : ∀ i, z i * z i = z i) (I J : Finset ι) :
    monomial z I * monomial z J = monomial z (I ∪ J) := by
  induction I using Finset.induction_on with
  | empty => simp [monomial]
  | insert i I h ih =>
    rw [← monomial_insert bin, mul_assoc, ih, monomial_insert bin, Finset.insert_union]

/-- A product with a combination of functions is a combination of the products. -/
theorem mul_mem_span {S T : Set (X → ℝ)} {f g : X → ℝ} (hf : f ∈ Submodule.span ℝ S)
    (h : ∀ s ∈ S, s * g ∈ Submodule.span ℝ T) : f * g ∈ Submodule.span ℝ T := by
  have le : Submodule.span ℝ S ≤ (Submodule.span ℝ T).comap (LinearMap.mulRight ℝ g) :=
    Submodule.span_le.2 h
  exact le hf

/-- Every function on a finite set is a combination of the products. -/
theorem monomial_span [Finite X] (bin : ∀ i, z i * z i = z i)
    (sep : ∀ x x', (∀ i, z i x = z i x') → x = x') :
    Submodule.span ℝ (range (monomial z)) = ⊤ := by
  have mul : ∀ f ∈ Submodule.span ℝ (range (monomial z)),
      ∀ g ∈ Submodule.span ℝ (range (monomial z)), f * g ∈ Submodule.span ℝ (range (monomial z)) := by
    intro f hf g hg
    refine mul_mem_span hf ?_
    rintro _ ⟨I, rfl⟩
    rw [mul_comm]
    refine mul_mem_span hg ?_
    rintro _ ⟨J, rfl⟩
    exact Submodule.subset_span ⟨J ∪ I, (monomial_mul bin J I).symm⟩
  have one : (1 : X → ℝ) ∈ Submodule.span ℝ (range (monomial z)) :=
    Submodule.subset_span ⟨∅, monomial_empty⟩
  have val : ∀ i x, z i x = 0 ∨ z i x = 1 := fun i x => zero_or_one (bin i) x
  cases nonempty_fintype X
  have point : ∀ p : X, (Pi.single p 1 : X → ℝ) ∈ Submodule.span ℝ (range (monomial z)) := by
    intro p
    -- for each other point a function that separates it from `p`
    have pick : ∀ x : X, ∃ f ∈ Submodule.span ℝ (range (monomial z)), f p = 1 ∧ (x ≠ p → f x = 0) := by
      intro x
      by_cases e : x = p
      · exact ⟨1, one, rfl, fun h => absurd e h⟩
      · obtain ⟨i, hi⟩ : ∃ i, z i x ≠ z i p := by
          by_contra h
          push Not at h
          exact e (sep x p h)
        have mem : z i ∈ Submodule.span ℝ (range (monomial z)) :=
          Submodule.subset_span ⟨{i}, monomial_single i⟩
        rcases val i p with h | h <;> rcases val i x with h' | h'
        · exact absurd (h'.trans h.symm) hi
        · exact ⟨1 - z i, Submodule.sub_mem _ one mem, by simp [h], fun _ => by simp [h']⟩
        · exact ⟨z i, mem, h, fun _ => h'⟩
        · exact absurd (h'.trans h.symm) hi
    choose f hf hp hx using pick
    have prod : ∀ S : Finset X, ∏ x ∈ S, f x ∈ Submodule.span ℝ (range (monomial z)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using one
      | insert x S h ih => rw [Finset.prod_insert h]; exact mul _ (hf x) _ ih
    have eq : (Pi.single p 1 : X → ℝ) = ∏ x, f x := by
      funext y
      rw [Finset.prod_apply]
      by_cases e : y = p
      · subst e; simp [hp]
      · rw [Pi.single_eq_of_ne e]
        exact (Finset.prod_eq_zero (f := fun x => f x y) (Finset.mem_univ y) (hx y e)).symm
    rw [eq]; exact prod _
  refine Submodule.eq_top_iff'.2 fun g => ?_
  have : g = ∑ p, g p • (Pi.single p 1 : X → ℝ) := by
    funext y
    simp [Finset.sum_apply, Pi.single_apply]
  rw [this]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (point p)

variable [Fintype ι]

theorem monomial_mem (bin : ∀ i, z i * z i = z i) {N : Finset ι}
    (drop : ∀ i ∉ N, z i ∈ Submodule.span ℝ ({1} ∪ {f | ∃ k, w k < w i ∧ f = z k}))
    {H : SimpleGraph ι} (edge : ∀ i ∈ N, ∀ j ∈ N, (graph w z).Adj i j → H.Adj i j)
    (I : Finset ι) :
    monomial z I ∈ Submodule.span ℝ
      (monomial z '' {K | K ⊆ N ∧ H.IsClique ↑K ∧ K.card ≤ I.card}) := by
  let r : Finset ι → Finset ι → Prop := fun J I =>
    J.card < I.card ∨ J.card = I.card ∧ ∑ i ∈ J, w i < ∑ i ∈ I, w i
  have : IsTrans (Finset ι) r := ⟨fun A B C h h' => by
    rcases h with h | ⟨h, k⟩ <;> rcases h' with h' | ⟨h', k'⟩
    · exact .inl (h.trans h')
    · exact .inl (h' ▸ h)
    · exact .inl (h ▸ h')
    · exact .inr ⟨h.trans h', k.trans k'⟩⟩
  have : Std.Irrefl r := ⟨fun A h => by
    rcases h with h | ⟨-, h⟩ <;> exact lt_irrefl _ h⟩
  have wf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  induction I using wf.induction with
  | _ I ih =>
    have step : ∀ J, r J I → monomial z J ∈ Submodule.span ℝ
        (monomial z '' {K | K ⊆ N ∧ H.IsClique ↑K ∧ K.card ≤ I.card}) := by
      intro J hJ
      refine Submodule.span_mono (image_mono ?_) (ih J hJ)
      have : J.card ≤ I.card := by rcases hJ with h | ⟨h, -⟩ <;> omega
      exact fun K hK => ⟨hK.1, hK.2.1, hK.2.2.trans this⟩
    by_cases sub : I ⊆ N
    · by_cases cl : H.IsClique (I : Set ι)
      · exact Submodule.subset_span ⟨I, ⟨sub, cl, le_rfl⟩, rfl⟩
      · -- replace a product of two functions
        obtain ⟨i, hi, j, hj, ne, nadj⟩ : ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ ¬ H.Adj i j := by
          by_contra h
          push Not at h
          exact cl fun i hi j hj ne => h i hi j hj ne
        have mem := not_not.1 fun h => nadj (edge i (sub hi) j (sub hj) ⟨ne, h⟩)
        let R := (I.erase i).erase j
        have hj' : j ∈ I.erase i := Finset.mem_erase.2 ⟨ne.symm, hj⟩
        have card : R.card + 2 = I.card := by
          have h1 := Finset.card_erase_add_one hj'
          have h2 := Finset.card_erase_add_one hi
          simp only [R]; omega
        have sum : w i + w j + ∑ k ∈ R, w k = ∑ k ∈ I, w k := by
          rw [add_assoc, Finset.add_sum_erase _ w hj', Finset.add_sum_erase _ w hi]
        have eq : monomial z I = z i * z j * monomial z R := by
          rw [mul_assoc, monomial_insert bin, monomial_insert bin, Finset.insert_erase hj',
            Finset.insert_erase hi]
        rw [eq]
        refine mul_mem_span mem ?_
        rintro _ ((rfl | ⟨k, rfl⟩) | ⟨k, l, hkl, lt, rfl⟩)
        · rw [one_mul]; exact step _ (.inl (by omega))
        · rw [monomial_insert bin]
          exact step _ (.inl (by have := Finset.card_insert_le k R; omega))
        · rw [mul_assoc, monomial_insert bin, monomial_insert bin]
          refine step _ ?_
          by_cases h : l ∈ R
          · rw [Finset.insert_eq_of_mem h]
            exact .inl (by have := Finset.card_insert_le k R; omega)
          by_cases h' : k ∈ insert l R
          · rw [Finset.insert_eq_of_mem h']
            exact .inl (by have := Finset.card_insert_le l R; omega)
          · refine .inr ⟨?_, ?_⟩
            · rw [Finset.card_insert_of_notMem h', Finset.card_insert_of_notMem h]; omega
            · rw [Finset.sum_insert h', Finset.sum_insert h]; linarith
    · -- replace one function
      obtain ⟨i, hi, hN⟩ := Finset.not_subset.1 sub
      have card := Finset.card_erase_add_one hi
      have eq : monomial z I = z i * monomial z (I.erase i) := by
        rw [monomial_insert bin, Finset.insert_erase hi]
      rw [eq]
      refine mul_mem_span (drop i hN) ?_
      rintro _ (rfl | ⟨k, lt, rfl⟩)
      · rw [one_mul]; exact step _ (.inl (by omega))
      · rw [monomial_insert bin]
        refine step _ ?_
        by_cases h : k ∈ I.erase i
        · rw [Finset.insert_eq_of_mem h]; exact .inl (by omega)
        · refine .inr ⟨by rw [Finset.card_insert_of_notMem h]; omega, ?_⟩
          rw [Finset.sum_insert h, ← Finset.add_sum_erase _ w hi]
          linarith

theorem card_le [Fintype X] (bin : ∀ i, z i * z i = z i)
    (sep : ∀ x x', (∀ i, z i x = z i x') → x = x') {N : Finset ι}
    (drop : ∀ i ∉ N, z i ∈ Submodule.span ℝ ({1} ∪ {f | ∃ k, w k < w i ∧ f = z k}))
    {H : SimpleGraph ι} (edge : ∀ i ∈ N, ∀ j ∈ N, (graph w z).Adj i j → H.Adj i j) :
    Fintype.card X ≤ cl H N := by
  let S := (N.powerset.filter fun K : Finset ι => H.IsClique (K : Set ι)).image (monomial z)
  have top : Submodule.span ℝ (S : Set (X → ℝ)) = ⊤ := by
    rw [eq_top_iff, ← monomial_span bin sep, Submodule.span_le]
    rintro _ ⟨I, rfl⟩
    refine Submodule.span_mono ?_ (monomial_mem bin drop edge I)
    rintro _ ⟨K, ⟨h, h', -⟩, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_image.2
      ⟨K, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 h, h'⟩, rfl⟩)
  have := finrank_span_finset_le_card (R := ℝ) S
  rw [Set.finrank, top, finrank_top, finrank_fintype_fun_eq_card] at this
  exact this.trans Finset.card_image_le

end SignProjection.Front
