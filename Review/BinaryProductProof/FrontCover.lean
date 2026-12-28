module

public import Review.BinaryProductProof.FrontParity

@[expose] public section

/-! # Deleting one endpoint of each common edge

A clique loses at most one bit of information per deleted vertex. The two
coordinates of the frontier can both be increased by the rank difference. -/

noncomputable section
namespace SignProjection.Front.Parity

open Set Module
open scoped Classical

variable {m : ℕ} {V : Type}

/-- Each undirected edge is listed just once. -/
abbrev Common (G H : SimpleGraph (Fin m)) :=
  {e : Fin m × Fin m // e.1 < e.2 ∧ G.Adj e.1 e.2 ∧ H.Adj e.1 e.2}

private theorem cl_loss (G : SimpleGraph V) (S T : Finset V) :
    cl G (S ∪ T) ≤ 2^T.card * cl G S := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert v T hv ih =>
    rw [Finset.card_insert_of_notMem hv, pow_succ', mul_assoc, Finset.union_insert]
    by_cases h : v ∈ S ∪ T
    · rw [Finset.insert_eq_of_mem h]
      omega
    rw [cl_vertex G h]
    have h' : cl G ((S ∪ T).filter (G.Adj v)) ≤ cl G (S ∪ T) :=
      cl_mono (Finset.filter_subset _ _) fun _ _ _ _ e => e
    omega

private theorem restrict_below (G H : SimpleGraph V) (S : Finset V)
    (h : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → ¬ H.Adj i j) :
    Below S.card (cl G S, cl H S) := by
  let f : S ↪ V := Function.Embedding.subtype _
  have eq : Finset.univ.map f = S := by
    ext x
    simp [f]
  have hb := graph_below (G.comap f)
  rw [Fintype.card_coe, ← cl_map, eq] at hb
  refine hb.mono (Prod.mk_le_mk.2 ⟨le_rfl, ?_⟩)
  have hh : cl H S = cl (H.comap f) Finset.univ := by rw [← cl_map, eq]
  rw [hh]
  refine cl_mono (Finset.Subset.refl _) ?_
  intro v _ w _ ev
  exact ⟨ev.ne, fun e => h v v.property w w.property e ev⟩

private theorem grow {a b : ℕ} (h : Below m (a,b)) (t : ℕ) :
    Below (m+t) (2^t * a,b+t) := by
  induction t with
  | zero => simpa
  | succ t ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    exact ih.double

private theorem grow_both {a b : ℕ} (h : Below m (a,b)) (ha : 0 < a) (t : ℕ) :
    Below (m+t) (a+t,b+t) := by
  induction t with
  | zero => simpa
  | succ t ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    exact ih.double.mono (Prod.mk_le_mk.2 ⟨by omega, le_rfl⟩)

theorem cover_below (G H : SimpleGraph (Fin m)) {s : ℕ}
    (h : Fintype.card (Common G H) ≤ s) :
    Below (m+s) (cl G Finset.univ + s, cl H Finset.univ + s) := by
  let T := Finset.univ.image fun e : Common G H => e.val.1
  let S := Finset.univ \ T
  have ht : T.card ≤ s := Finset.card_image_le.trans (by simpa using h)
  have hm : S.card + T.card = m := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
  have both : S ∪ T = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ T)
  have loss (F : SimpleGraph (Fin m)) : cl F Finset.univ ≤ 2^T.card * cl F S :=
    by
      have aux := cl_loss F S T
      have eq := Subsingleton.elim (show DecidableEq (Fin m) from
        fun i j => Classical.propDecidable (i = j)) (inferInstance : DecidableEq (Fin m))
      rw [eq, both] at aux
      exact aux
  have h0 : Below S.card (cl G S, cl H S) := by
    apply restrict_below
    intro i hi j hj g e
    rcases lt_or_gt_of_ne g.ne with lt | lt
    · exact (Finset.mem_sdiff.1 hi).2 (Finset.mem_image.2
        ⟨⟨(i,j),lt,g,e⟩, Finset.mem_univ _, rfl⟩)
    · exact (Finset.mem_sdiff.1 hj).2 (Finset.mem_image.2
        ⟨⟨(j,i),lt,g.symm,e.symm⟩, Finset.mem_univ _, rfl⟩)
  have h1 := grow h0 T.card
  rw [hm] at h1
  have h2 := below_swap (grow (below_swap h1) T.card)
  have h3 : Below (m+T.card) (cl G Finset.univ + T.card, cl H Finset.univ + T.card) := by
    refine h2.mono (Prod.mk_le_mk.2 ⟨Nat.add_le_add_right (loss G) _, ?_⟩)
    rw [mul_add]
    exact Nat.add_le_add (loss H) (Nat.le_mul_of_pos_left _ (by positivity))
  have h4 := grow_both h3 (by have := cl_pos G Finset.univ; omega) (s-T.card)
  simpa only [Nat.add_assoc, Nat.add_sub_of_le ht] using h4

end SignProjection.Front.Parity
