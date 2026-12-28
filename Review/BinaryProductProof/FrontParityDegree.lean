module

public import Review.BinaryProductProof.FrontSetSizes
public import Review.BinaryProductProof.FrontCompleteType

@[expose] public section

/-! # Graded dimensions and isolated vertices over the field of two elements

This is the characteristic-two version of the degree argument of
FrontCompleteType. A change of generators for the same subspace leaves
the existence of an isolated vertex unchanged at equality. -/

noncomputable section
namespace SignProjection.Front.Parity

open Set Module
open scoped Classical


variable {m : ℕ} {X : Type}

theorem power_span {ι : Type} {z : ι → X → K} (bin : ∀ i, z i * z i = z i) (k : ℕ) :
    Submodule.span K (monomial z '' {I | I.card ≤ k}) =
      Submodule.span K (insert 1 (range z)) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, Submodule.one_eq_span]
    congr 1
    ext f
    simp only [mem_image, mem_ofPred_eq, Nat.le_zero, Finset.card_eq_zero, exists_eq_left,
      monomial_empty, mem_singleton_iff, eq_comm]
  | succ k ih =>
    rw [pow_succ, ← ih, Submodule.span_mul_span]
    apply le_antisymm
    · refine Submodule.span_mono ?_
      rintro _ ⟨I, hI, rfl⟩
      rcases I.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · exact Set.mem_mul.2 ⟨_, ⟨∅, by simp, rfl⟩, 1, .inl rfl, mul_one _⟩
      · refine Set.mem_mul.2 ⟨_, ⟨I.erase i, ?_, rfl⟩, z i, .inr ⟨i, rfl⟩, ?_⟩
        · have hI : I.card ≤ k+1 := hI
          change (I.erase i).card ≤ k
          rw [Finset.card_erase_of_mem hi]; omega
        · rw [mul_comm, monomial_insert bin, Finset.insert_erase hi]
    · refine Submodule.span_mono ?_
      rintro _ h
      obtain ⟨_, ⟨I, hI, rfl⟩, g, hg, rfl⟩ := Set.mem_mul.1 h
      have hI : I.card ≤ k := hI
      rcases hg with rfl | ⟨i, rfl⟩
      · exact ⟨I, show I.card ≤ k+1 by omega, (mul_one _).symm⟩
      · refine ⟨insert i I, ?_, by rw [mul_comm, monomial_insert bin]⟩
        change (insert i I).card ≤ k+1
        have := Finset.card_insert_le i I
        omega

variable [Fintype X]

abbrev Cliques {V : Type} (G : SimpleGraph V) := {t : Finset V // G.IsClique ↑t}

theorem card_cliques {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype (Cliques G)] :
    Fintype.card (Cliques G) = cl G Finset.univ := by
  rw [Fintype.card_subtype, cl, Finset.powerset_univ]

def Separates (z : Fin m → X → K) := ∀ x x', (∀ i, z i x = z i x') → x = x'

theorem clique_top {φ : Fin m → X → K} (sep : Separates φ) (w : Fin m → ℤ) :
    ⊤ ≤ Submodule.span K (range fun t : Cliques (graph w φ) => monomial φ t.val) := by
  have bin := fun i => idem (φ i)
  rw [← monomial_span bin sep, Submodule.span_le]
  rintro _ ⟨I,rfl⟩
  refine Submodule.span_mono ?_ (monomial_mem bin w I)
  rintro _ ⟨t,⟨h,-⟩,rfl⟩
  exact ⟨⟨t,h⟩,rfl⟩

theorem clique_indep {φ : Fin m → X → K} {w : Fin m → ℤ} (sep : Separates φ)
    (e : Fintype.card X = cl (graph w φ) Finset.univ) :
    LinearIndependent K (fun t : Cliques (graph w φ) => monomial φ t.val) :=
  linearIndependent_of_top_le_span_of_card_eq_finrank (clique_top sep w)
    (by rw [finrank_fintype_fun_eq_card, card_cliques, e])

private theorem clique_degree {φ : Fin m → X → K} {w : Fin m → ℤ}
    (sep : Separates φ) (e : Fintype.card X = cl (graph w φ) Finset.univ) (k : ℕ) :
    (Finset.univ.filter fun t : Finset (Fin m) =>
      (graph w φ).IsClique ↑t ∧ t.card ≤ k).card =
      finrank K (Submodule.span K (monomial φ '' {I | I.card ≤ k})) := by
  have mem := monomial_mem (fun i => idem (φ i)) w
  let C := Cliques (graph w φ)
  have indep := clique_indep sep e
  let S := {K : C // K.val.card ≤ k}
  have small := finrank_span_eq_card (indep.comp (fun K : S => K.val) Subtype.val_injective)
  have same : Submodule.span K (monomial φ '' {I | I.card ≤ k}) =
      Submodule.span K (range ((fun K : C => monomial φ K.val) ∘ fun K : S => K.val)) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      refine Submodule.span_mono ?_ (mem I)
      rintro _ ⟨K, ⟨h, le⟩, rfl⟩
      exact ⟨⟨⟨K, h⟩, le.trans hI⟩, rfl⟩
    · refine Submodule.span_mono ?_
      rintro _ ⟨K, rfl⟩
      exact ⟨K.val.val, K.property, rfl⟩
  rw [same, small, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm

theorem same_isolates {φ ψ : Fin m → X → K} {w w' : Fin m → ℤ}
    (two : 2 ≤ m) (f : Separates φ) (g : Separates ψ)
    (e : Fintype.card X = cl (graph w φ) Finset.univ)
    (e' : Fintype.card X = cl (graph w' ψ) Finset.univ)
    (t : Threshold (graph w φ)) (t' : Threshold (graph w' ψ))
    (same : Submodule.span K (range φ) = Submodule.span K (range ψ)) :
    Isolated (graph w φ) ↔ Isolated (graph w' ψ) := by
  rw [isolated_iff_alt t (by simpa), isolated_iff_alt t' (by simpa), alt_eq fun k => ?_]
  rw [← count_ncard, ← count_ncard, clique_degree f e, clique_degree g e',
    power_span (fun i => idem (φ i)), power_span (fun i => idem (ψ i)),
    Submodule.span_insert, Submodule.span_insert, same]

end SignProjection.Front.Parity
