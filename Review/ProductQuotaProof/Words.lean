module

public import Review.BinaryProductProof.FrontGraphs
public import Review.ProductQuotaProof.Letters

@[expose] public section

/-! # Words and graphs -/

noncomputable section
namespace SignProjection.Quota

open SignProjection.Front

theorem run_reach (w : List Bool) : Reach w.length (run w (1,1)).1 (run w (1,1)).2 := by
  induction w using List.reverseRecOn with
  | nil => exact .zero
  | append_singleton w x ih =>
    rw [run_append, List.length_append]
    cases x
    · exact ih.succ
    · exact ih.double

theorem reach_word {m a b : ℕ} (h : Reach m a b) :
    ∃ w : List Bool, w.length = m ∧ run w (1,1) = (a,b) := by
  induction h with
  | zero => exact ⟨[], rfl, rfl⟩
  | double _ ih =>
    obtain ⟨w, rfl, e⟩ := ih
    exact ⟨w ++ [true], by simp, by rw [run_append, e]; rfl⟩
  | succ _ ih =>
    obtain ⟨w, rfl, e⟩ := ih
    exact ⟨w ++ [false], by simp, by rw [run_append, e]; rfl⟩

/-- Every graph is dominated by a word. -/
theorem graph_word {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ w : List Bool, w.length = Fintype.card V ∧
      cl G Finset.univ ≤ (run w (1,1)).1 ∧ cl Gᶜ Finset.univ ≤ (run w (1,1)).2 := by
  obtain ⟨⟨a, b⟩, hq, le⟩ := graph_below G
  obtain ⟨w, hw, e⟩ := reach_word (front_reach hq)
  exact ⟨w, hw, by rw [e]; exact le.1, by rw [e]; exact le.2⟩

/-- Every word belongs to a graph. -/
theorem word_graph (w : List Bool) : ∃ G : SimpleGraph (Fin w.length), Threshold G ∧
    cl G Finset.univ = (run w (1,1)).1 ∧ cl Gᶜ Finset.univ = (run w (1,1)).2 :=
  (run_reach w).graph

end SignProjection.Quota
