module

public import Review.NearFair.CopyRelative

@[expose] public section

/-!
# Canonical labels cover arbitrary copy configurations

The first moment is indexed using increasing supports. These transports
show that an arbitrarily ordered triple or two disjoint pairs appears in
that same finite family, without assuming a canonical ordering in advance.
-/

namespace NearFair

open Finset Tikhomirov

noncomputable section

def supportOfEmbedding {n r : ℕ} (e : Fin r ↪ Fin n) : RowSupport n r :=
  ⟨univ.image e, by rw [card_image_of_injective _ e.injective, card_univ, Fintype.card_fin]⟩

theorem exists_canonical_permutation {n r : ℕ} (e : Fin r ↪ Fin n) :
    ∃ π : Fin r → Fin r, Function.Bijective π ∧
      ∀ i, selectedRows (supportOfEmbedding e) (π i) = e i := by
  let s := supportOfEmbedding e
  let f := s.val.orderIsoOfFin s.property
  let g : Fin r → s.val := fun i => ⟨e i, mem_image.mpr ⟨i, mem_univ i, rfl⟩⟩
  let π : Fin r → Fin r := fun i => f.symm (g i)
  have he (i : Fin r) : selectedRows s (π i) = e i :=
    congrArg Subtype.val (f.apply_symm_apply (g i))
  have hi : Function.Injective π := by
    intro i j hij
    apply e.injective
    rw [← he i, ← he j, hij]
  exact ⟨π, hi.bijective_of_finite, he⟩

theorem triplePattern_reindex (π : Fin 3 → Fin 3) (hπ : Function.Bijective π) (a b : Bool) :
    ∃ a' b' : Bool, ∀ x : Fin 3 → Bool,
      triplePattern a b (fun i => x (π i)) ↔ triplePattern a' b' x := by
  revert π a b
  decide

theorem pairPattern_reindex (π : Fin 4 → Fin 4) (hπ : Function.Bijective π) (a b : Bool) :
    ∃ t : Fin 3, ∃ a' b' : Bool, ∀ x : Fin 4 → Bool,
      pairPattern 0 a b (fun i => x (π i)) ↔ pairPattern t a' b' x := by
  revert a b
  fin_cases π <;> revert hπ <;> decide

theorem triplePattern_has_canonical_label {n : ℕ} (e : Fin 3 ↪ Fin n) (a b : Bool) :
    ∃ l : Copy2Label n, ∀ x : Fin n → Bool,
      triplePattern a b (fun i => x (e i)) ↔ copy2Pattern l x := by
  obtain ⟨π, hπ, he⟩ := exists_canonical_permutation e
  obtain ⟨a', b', h⟩ := triplePattern_reindex π hπ a b
  refine ⟨Sum.inl (supportOfEmbedding e, a', b'), fun x => ?_⟩
  have hx := h (fun i => x (selectedRows (supportOfEmbedding e) i))
  simpa only [he, copy2Pattern_inl] using hx

theorem pairPattern_has_canonical_label {n : ℕ} (e : Fin 4 ↪ Fin n) (a b : Bool) :
    ∃ l : Copy2Label n, ∀ x : Fin n → Bool,
      pairPattern 0 a b (fun i => x (e i)) ↔ copy2Pattern l x := by
  obtain ⟨π, hπ, he⟩ := exists_canonical_permutation e
  obtain ⟨t, a', b', h⟩ := pairPattern_reindex π hπ a b
  refine ⟨Sum.inr (supportOfEmbedding e, t, a', b'), fun x => ?_⟩
  have hx := h (fun i => x (selectedRows (supportOfEmbedding e) i))
  simpa only [he, copy2Pattern_inr] using hx

end

end NearFair
