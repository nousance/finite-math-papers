module

public import Review.BinaryProductProof.FrontStandard
public import Review.BinaryProductProof.FrontParityFrame

@[expose] public section

/-! # Standard sets over the field with two elements -/

noncomputable section
namespace SignProjection.Front.Parity

open Set Module
open scoped Classical

variable {m : ℕ} {X : Type}

def StandardTwo (r : Finset (Fin m) → Finset (Fin m) → Prop) (z : Fin m → X → K)
    (I : Finset (Fin m)) : Prop :=
  monomial z I ∉ Submodule.span K (monomial z '' {J | Before r J I})

variable {r : Finset (Fin m) → Finset (Fin m) → Prop} {w : Fin m → ℤ} {z : Fin m → X → K}

theorem two_reduce (s : Sums r w) (I : Finset (Fin m)) : monomial z I ∈ Submodule.span K
    (monomial z '' {J | StandardTwo r z J ∧ (J = I ∨ Before r J I)}) := by
  induction I using s.wf.induction with
  | _ I ih =>
    by_cases h : StandardTwo r z I
    · exact Submodule.subset_span ⟨I, ⟨h, .inl rfl⟩, rfl⟩
    · have mem := not_not.1 h
      refine (Submodule.span_le.2 ?_ :
        Submodule.span K (monomial z '' {J | Before r J I}) ≤ _) mem
      rintro _ ⟨J, hJ, rfl⟩
      refine Submodule.span_mono (image_mono ?_) (ih J hJ)
      rintro S ⟨hK, rfl | hK'⟩
      · exact ⟨hK, .inr hJ⟩
      · exact ⟨hK, .inr (s.trans hK' hJ)⟩

theorem two_top (s : Sums r w) [Finite X] (sep : Separates z) :
    Submodule.span K (monomial z '' {I | StandardTwo r z I}) = ⊤ := by
  rw [eq_top_iff, ← monomial_span (fun i => idem (z i)) sep, Submodule.span_le]
  rintro _ ⟨I, rfl⟩
  refine Submodule.span_mono (image_mono ?_) (two_reduce s I)
  exact fun J hJ => hJ.1

theorem two_subsets (s : Sums r w) {I J : Finset (Fin m)}
    (hI : StandardTwo r z I) (le : J ⊆ I) : StandardTwo r z J := by
  have bin := fun i => idem (z i)
  intro mem
  apply hI
  have eq : monomial z I = monomial z J * monomial z (I \ J) := by
    rw [monomial_mul bin]; congr 1; ext a; simp; tauto
  rw [eq]
  refine mul_mem_span mem ?_
  rintro _ ⟨S, hS, rfl⟩
  rw [monomial_mul bin]
  refine Submodule.subset_span ⟨_, ?_, rfl⟩
  change Before r _ I
  have := s.union hS (Finset.sdiff_disjoint : Disjoint (I \ J) J)
  rw [Finset.union_sdiff_of_subset le] at this
  convert this

theorem two_graph (s : Sums r w) {i j : Fin m} (ne : i ≠ j) :
    StandardTwo r z {i, j} ↔ (graph w z).Adj i j := by
  have pair : ∀ {k l : Fin m}, k ≠ l → monomial z {k, l} = z k * z l := fun h => by
    rw [monomial, Finset.prod_pair h]
  have eq : monomial z '' {J | Before r J {i, j}} = {1} ∪ range z ∪
      {f | ∃ k l, k ≠ l ∧ w k + w l < w i + w j ∧ f = z k * z l} := by
    ext f
    constructor
    · rintro ⟨J, hJ, rfl⟩
      rw [mem_ofPred, s.before, Finset.card_pair ne, Finset.sum_pair ne] at hJ
      rcases hJ with h | ⟨h, h'⟩
      · rcases (by omega : J.card = 0 ∨ J.card = 1) with h | h
        · rw [Finset.card_eq_zero.1 h, monomial_empty]; exact .inl (.inl rfl)
        · obtain ⟨k, rfl⟩ := Finset.card_eq_one.1 h
          rw [monomial_single]; exact .inl (.inr ⟨k, rfl⟩)
      · obtain ⟨k, l, hkl, rfl⟩ := Finset.card_eq_two.1 h
        rw [Finset.sum_pair hkl] at h'
        exact .inr ⟨k, l, hkl, h', pair hkl⟩
    · rintro ((rfl | ⟨k, rfl⟩) | ⟨k, l, hkl, lt, rfl⟩)
      · exact ⟨∅, .inl (by rw [Finset.card_pair ne]; simp), monomial_empty⟩
      · exact ⟨{k}, .inl (by rw [Finset.card_pair ne]; simp), monomial_single k⟩
      · refine ⟨{k, l}, s.before.2 (.inr ⟨?_, ?_⟩), pair hkl⟩
        · rw [Finset.card_pair ne, Finset.card_pair hkl]
        · rwa [Finset.sum_pair ne, Finset.sum_pair hkl]
  rw [StandardTwo, eq, pair ne]
  exact ⟨fun h => ⟨ne, h⟩, fun h => h.2⟩

/-- If there are as many points as cliques, all cliques are standard. -/
theorem two_cliques [Fintype X] (s : Sums r w) (sep : Separates z)
    (e : Fintype.card X = cl (graph w z) Finset.univ) (S : Finset (Fin m)) :
    StandardTwo r z S ↔ (graph w z).IsClique (S : Set (Fin m)) := by
  let P := Finset.univ.filter fun I : Finset (Fin m) => StandardTwo r z I
  let Q := Finset.univ.filter fun I : Finset (Fin m) => (graph w z).IsClique (I : Set (Fin m))
  have sub : P ⊆ Q := by
    intro I hI
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi j hj ne => ?_⟩
    rw [← two_graph s ne]
    refine two_subsets s (Finset.mem_filter.1 hI).2 ?_
    exact Finset.insert_subset hi (Finset.singleton_subset_iff.2 hj)
  have card : Q.card ≤ P.card := by
    have hQ : Q.card = Fintype.card X := by rw [e, cl, Finset.powerset_univ]; congr!
    rw [hQ, ← finrank_fintype_fun_eq_card (R := K) (η := X), ← finrank_top, ← two_top s sep]
    have : monomial z '' {I | StandardTwo r z I} = ((P.image (monomial z) : Finset (X → K)) :
        Set (X → K)) := by
      ext f; simp [P]
    rw [this]
    exact (finrank_span_finset_le_card _).trans Finset.card_image_le
  have eq := Finset.eq_of_subset_of_card_le sub card
  have h : S ∈ P ↔ S ∈ Q := by rw [eq]
  simpa [P, Q] using h

/-- The number of cliques with at most `k` elements. -/
theorem two_degree [Fintype X] (sep : Separates z)
    (e : Fintype.card X = cl (graph w z) Finset.univ) (k : ℕ) :
    {t : Finset (Fin m) | (graph w z).IsClique ↑t ∧ t.card ≤ k}.ncard =
      finrank K (Submodule.span K (monomial z '' {I | I.card ≤ k})) := by
  have bin := fun i => idem (z i)
  have same : Submodule.span K (monomial z '' {I | I.card ≤ k}) =
      Submodule.span K (monomial z '' {t | (graph w z).IsClique ↑t ∧ t.card ≤ k}) := by
    refine le_antisymm (Submodule.span_le.2 ?_)
      (Submodule.span_mono (image_mono fun I hI => hI.2))
    rintro _ ⟨I, hI, rfl⟩
    refine Submodule.span_mono (image_mono ?_) (monomial_mem bin w I)
    exact fun J hJ => ⟨hJ.1, hJ.2.trans hI⟩
  have ind := clique_indep sep e
  let i : {t : Finset (Fin m) | (graph w z).IsClique ↑t ∧ t.card ≤ k} → Cliques (graph w z) :=
    fun t => ⟨t.val, t.property.1⟩
  have inj : Function.Injective i := fun I J h => Subtype.ext (congrArg (fun I => I.val) h)
  have := finrank_span_eq_card (ind.comp i inj)
  rw [same, image_eq_range, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← this]
  rfl

end SignProjection.Front.Parity
