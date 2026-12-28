module

public import Review.ProductParityGraphsProof.Labels
public import Review.ProductParityGraphsProof.Determined
public import Review.BinaryProductProof.FrontParityDelete
public import Review.BinaryProductProof.FrontParityMinor

@[expose] public section

/-! # Arbitrary parity coordinates at a maximal pair -/

noncomputable section
namespace SignProjection.Front.Parity

open Set Module
open scoped Classical

variable {m : ℕ} {X Y : Type} [Fintype X] [Fintype Y] {M : Matrix X Y ℝ}

/-- Coordinates of the rows and columns over the field with two elements. -/
structure Coordinates (M : Matrix X Y ℝ) (p : Fin m → X → K) (q : Fin m → Y → K) : Prop
    extends Extreme M m where
  fac : ∀ x y, reduce M x y = ∑ i, p i x * q i y

namespace Coordinates

variable {p p' : Fin m → X → K} {q q' : Fin m → Y → K} (f : Coordinates M p q)
include f

theorem transpose : Coordinates M.transpose q p :=
  ⟨f.toExtreme.transpose, fun y x => by
    change reduce M x y = _
    rw [f.fac]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _⟩

theorem sep : Separates p := by
  intro x x' h
  apply f.rows
  funext y
  change M x y = M x' y
  rw [← recover f.bits, ← recover f.bits x', f.fac, f.fac]
  simp only [h]

theorem span_le : Submodule.span K (range (reduce M).col) ≤ Submodule.span K (range p) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨y, rfl⟩
  have : (reduce M).col y = ∑ i, q i y • p i := by
    funext x
    change reduce M x y = _
    rw [f.fac, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem span : Submodule.span K (range p) = Submodule.span K (range (reduce M).col) := by
  refine (Submodule.eq_of_le_of_finrank_le f.span_le ?_).symm
  rw [Matrix.finrank_span_range_col, f.toExtreme.parity]
  simpa [Set.finrank] using finrank_range_le_card (R := K) p

theorem indep : LinearIndependent K p := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, f.span,
    Matrix.finrank_span_range_col, f.toExtreme.parity, Fintype.card_fin]

theorem disjoint (i j : Fin m) (a : (graph (-colex m) q).Adj i j) :
    (graph (colex m) p)ᶜ.Adj i j := by
  have hn (y : Y) : (fun x => (rep (reduce M x y) : ℝ)) ∈ Submodule.span ℝ (range M.col) :=
    Submodule.subset_span ⟨y, funext fun x => (recover f.bits x y).symm⟩
  have pay := common_bound' (colex_weight m) _ f.indep
    (fun i => by rw [← f.span]; exact Submodule.subset_span ⟨i, rfl⟩) f.fac _ hn
  rw [Matrix.finrank_span_range_col, f.rank] at pay
  refine ⟨a.ne, fun b => ?_⟩
  have pos : 0 < Fintype.card (Shared p q (colex m)) := by
    apply Fintype.card_pos_iff.2
    rcases a.ne.lt_or_gt with lt | gt
    · exact ⟨(i,j),lt,b,a⟩
    · exact ⟨(j,i),gt,b.symm,a.symm⟩
  omega

theorem tight :
    Fintype.card X = cl (graph (colex m) p) Finset.univ ∧
    Fintype.card Y = cl (graph (-colex m) q) Finset.univ ∧
      graph (-colex m) q = (graph (colex m) p)ᶜ ∧ Threshold (graph (colex m) p) := by
  have below := graph_below (graph (colex m) p)
  rw [Fintype.card_fin] at below
  have le : cl (graph (-colex m) q) Finset.univ ≤ cl (graph (colex m) p)ᶜ Finset.univ :=
    cl_mono subset_rfl fun i _ j _ => f.disjoint i j
  have right : Fintype.card Y ≤ cl (graph (-colex m) q) Finset.univ :=
    labels_le _ f.transpose.sep
  have eq := antichain f.pair ⟨labels_le _ f.sep, right.trans le⟩ below
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  have back := b.le.trans right
  refine ⟨a.symm, le_antisymm right (le.trans b.le), cl_graph_eq f.disjoint back,
    graph_threshold _ ?_⟩
  rw [Fintype.card_fin, eq]
  exact f.pair

theorem threshold_right : Threshold (graph (-colex m) q) := by
  rw [f.tight.2.2.1]; exact threshold_compl f.tight.2.2.2

end Coordinates

/-- The numbers of cliques depend on the span of the coordinates only. -/
theorem same_type {z z' : Fin m → X → K} {w w' : Fin m → ℤ} (s : Separates z) (s' : Separates z')
    (e : Fintype.card X = cl (graph w z) Finset.univ)
    (e' : Fintype.card X = cl (graph w' z') Finset.univ)
    (t : Threshold (graph w z)) (t' : Threshold (graph w' z'))
    (same : Submodule.span K (range z) = Submodule.span K (range z')) :
    Nonempty (graph w z ≃g graph w' z') := by
  refine t.determined t' fun k => ?_
  have le (k) : {t : Finset (Fin m) | (graph w z).IsClique ↑t ∧ t.card ≤ k}.ncard =
      {t : Finset (Fin m) | (graph w' z').IsClique ↑t ∧ t.card ≤ k}.ncard := by
    rw [two_degree s e, two_degree s' e', power_span (fun i => idem (z i)),
      power_span (fun i => idem (z' i)), Submodule.span_insert, Submodule.span_insert, same]
  have split (G : SimpleGraph (Fin m)) (k) : cliqueNumber G (k+1) +
      {t : Finset (Fin m) | G.IsClique ↑t ∧ t.card ≤ k}.ncard =
      {t : Finset (Fin m) | G.IsClique ↑t ∧ t.card ≤ k+1}.ncard := by
    rw [cliqueNumber, ← ncard_union_eq]
    · congr 1; ext t; simp only [mem_union, mem_setOf_eq]; rw [← and_or_left]
      refine and_congr_right fun _ => by omega
    · rw [Set.disjoint_left]
      rintro t ⟨-, a⟩ ⟨-, b⟩; omega
  cases k with
  | zero =>
    have h := le 0
    simpa [cliqueNumber] using h
  | succ k =>
    have a := split (graph w z) k
    have b := split (graph w' z') k
    rw [le, ← le] at a
    have := le k
    have := le (k+1)
    omega

end SignProjection.Front.Parity
