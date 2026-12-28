module

public import Review.BinaryProductProof.SplitModel
public import Review.BinaryProductProof.SplitRigidity
public import Review.BinaryProductProof.SplitOrient

@[expose] public section

/-! # The incidences of all lifted directions

A single rich fibre orients every nonordinary row. In any other
direction the corresponding coordinate either varies among the
lifts, so it is read without a shift, or the entire row is constant
after orienting the columns in that direction. -/

noncomputable section
namespace SignProjection.Split

open Finset
open scoped Classical

variable {S T : System} {p : Trace S T} {k : ℕ}

private lemma assign (E : Basis p) {c : T.B} (r : Rich E c) (e : Fin k ≃ E.U)
    (i : S.I) :
    ∃ (z : Option (Fin k)) (s : ℝ), IsSign s ∧ (z = none ↔ Flat p i) ∧
      ∀ t, z = some t → Oriented p i (e t).val s := by
  by_cases flat : Flat p i
  · exact ⟨none,1,Or.inl rfl,iff_of_true rfl flat,fun t h => by cases h⟩
  obtain ⟨j,s,sg,o⟩ := (forms E r i).resolve_left flat
  obtain ⟨t,rfl⟩ := e.surjective j
  refine ⟨some t,s,sg,iff_of_false (by simp) flat,fun t' h => ?_⟩
  cases h
  exact o

private lemma no_change {g : S.B → ℝ} {i : S.I} {s : ℝ} {c : T.B}
    (o : Oriented p i g s) (no : ¬ Changes p c g) :
    ¬ Changes p c (rowEval S.B i) := by
  rintro ⟨f,f',hf,hf',ne⟩
  have eq : g f = g f' := by
    by_contra bad
    exact no ⟨f,f',hf,hf',bad⟩
  apply ne
  apply sub_eq_zero.mp
  exact (o f f' (hf.trans hf'.symm)).trans (by rw [eq,sub_self,mul_zero])

private lemma flat_iff {i : S.I} : Flat p i ↔ ∀ c, ¬ Changes p c (rowEval S.B i) := by
  constructor
  · rintro same _ ⟨f,f',hf,hf',ne⟩
    exact ne (same f f' (hf.trans hf'.symm))
  · intro h f f' eq
    by_contra ne
    exact h _ ⟨f,f',eq,rfl,ne⟩

theorem present (E : Basis p) {c : T.B} (r : Rich E c) (size : #E.U = k) :
    ∃ P : Pattern (Model.value S) T.b k, ∀ i, P.tag i = none ↔ Flat p i := by
  let e := (Finset.equivFinOfCardEq size).symm
  obtain ⟨g,t,onto,sg,same⟩ := directions T
  choose w hw using onto.comp p.onto
  change ∀ j, g (p.col (w j)) = j at hw
  choose z s sr flat edge using assign E r e
  let N (u : Fin T.b) (v : Fin k) := decide (Changes p (p.col (w u)) (e v).val)
  have link (b : T.B) (v : Fin k) : N (g b) v = true ↔ Changes p b (e v).val := by
    simp only [N,decide_eq_true_eq]
    exact changes_iff p (sg _) (sg _) (same _ _ (hw _)) (E.sub (e v).property)
  let x (i : S.I) (u : Fin T.b) := t (p.col (w u)) * (w u).val i
  have stable (i : S.I) (f : S.B) (no : ¬ Changes p (p.col f) (rowEval S.B i)) :
      t (p.col f) * Model.value S i f = x i (g (p.col f)) :=
    normalized p (sg _) (sg _) (same _ _ (hw _).symm) rfl rfl no
  refine ⟨{
    link := N
    base := g c
    all := fun v => (link c v).mpr (varies E r (e v))
    group := fun f => g (p.col f)
    tag := z
    col := fun f => t (p.col f)
    row := s
    x := x
    y := fun f v => t (p.col f) * (e v).val f
    sc := fun f => sg (p.col f)
    sr := sr
    sx := fun i u => (sg _).times (S.signs _ (w u).property i)
    sy := fun f v => (sg _).times (rows_signs S.signs _ (E.sub (e v).property) f)
    ordinary := fun i hi f => stable i f (flat_iff.mp ((flat i).mp hi) _)
    exceptional := ?_
  },flat⟩
  intro i v hv f
  have o := edge i v hv
  split
  · next yes =>
      have hl := read E (sr i) o (f := f) ((link (p.col f) v).mp yes)
      simp only [Model.value,hl]
      ring
  · next no => exact stable i f (no_change o (mt (link (p.col f) v).mpr no))

end SignProjection.Split
