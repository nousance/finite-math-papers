module

public import Review.BinaryProductProof.SplitTrace

@[expose] public section

/-! # Recovering a column from its trace and complementary rows

The trace retains distinct rows of the original system. Their span
consists of functions constant on each fibre of the column map.
A complementary set of rows therefore separates the columns in
each fibre.
-/

noncomputable section
namespace SignProjection.Split

open Finset Length
open scoped Classical

variable {S T : System} {h k : ℕ}

lemma Trace.inj (p : Trace S T) : Function.Injective p.row := by
  intro i j e
  apply T.sep
  intro f hf
  obtain ⟨g, hg⟩ := p.onto ⟨f, hf⟩
  change (⟨f, hf⟩ : T.B).val i = (⟨f, hf⟩ : T.B).val j
  rw [← hg, p.table, p.table, e]

lemma Trace.sub (p : Trace S T) : p.X ⊆ SignProjection.rows S.B := by
  intro g hg
  obtain ⟨i, _, rfl⟩ := mem_image.mp hg
  exact mem_image_of_mem _ (mem_univ (p.row i))

/-- The dense set of surviving sign rows requires at least the
terminal rank in the original row space. -/
lemma Trace.dim (p : Trace S T) (d : Dense S T h k) : T.rank ≤ SignProjection.dim p.X := by
  have inj : Function.Injective (fun i => rowEval S.B (p.row i)) := by
    intro i j he
    exact p.inj (S.sep _ _ (fun f hf => congrFun he ⟨f, hf⟩))
  have size : #p.X = 2*T.a := by
    rw [Trace.X, card_image_of_injective _ inj, card_univ, T.card_a]
  have cap := col_bound (show Signs p.X from fun g hg => rows_signs S.signs g (p.sub hg))
  rw [size] at cap
  by_contra! low
  have le := Nat.pow_le_pow_right (show 0 < 2 by decide)
    (show SignProjection.dim p.X + 1 ≤ T.rank from low)
  rw [pow_succ] at le
  have := d.rows
  omega

lemma Trace.constant (p : Trace S T) {g : S.B → ℝ} (hg : g ∈ space p.X) {f f' : S.B}
    (same : p.col f = p.col f') : g f = g f' := by
  change g ∈ Submodule.span ℝ (p.X : Set (S.B → ℝ)) at hg
  induction hg using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    change f.val (p.row i) = f'.val (p.row i)
    rw [← p.table, same, p.table]
  | zero => rfl
  | add v w _ _ hv hw => simp only [Pi.add_apply, hv, hw]
  | smul c v _ hv => simp only [Pi.smul_apply, hv]

lemma Trace.inject (p : Trace S T) (E : Basis p) {f f' : S.B}
    (same : p.col f = p.col f') (bits : rowEval E.U f = rowEval E.U f') : f = f' := by
  apply Subtype.ext
  funext i
  have mem : rowEval S.B i ∈ SignProjection.rows S.B := mem_image_of_mem _ (mem_univ i)
  obtain ⟨L, g, hg, eq⟩ := E.represent mem
  change rowEval S.B i f = rowEval S.B i f'
  rw [eq, eq, bits, p.constant hg same]

end SignProjection.Split
end
