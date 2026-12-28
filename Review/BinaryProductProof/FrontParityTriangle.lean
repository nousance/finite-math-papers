module

public import Review.BinaryProductProof.FrontParityMinor

@[expose] public section

/-! # A triangle in the given entries at every maximal pair -/

noncomputable section
namespace SignProjection.Front.Parity

open Set Module
open scoped Classical


variable {m : ℕ} {X Y : Type} {M : Matrix X Y ℝ}

def Triangular (M : Matrix X Y ℝ) (m : ℕ) : Prop :=
  ∃ (x : Fin m ↪ X) (y : Fin m ↪ Y), (∀ i, M (x i) (y i) = 1) ∧
    ∀ i j, j < i → M (x i) (y j) = 0

theorem Triangular.transpose (t : Triangular M.transpose m) : Triangular M m := by
  obtain ⟨x,y,diag,low⟩ := t
  let r : Fin m ↪ Fin m := ⟨Fin.rev, Fin.rev_injective⟩
  exact ⟨r.trans y,r.trans x, fun i => diag i.rev, fun i j lt =>
    low j.rev i.rev (Fin.rev_lt_rev.2 lt)⟩

variable [Fintype X] [Fintype Y]

theorem Frame.extend (f : Frame M (m+1)) (i : Fin (m+1)) {v : Y}
    (col : f.p i = (reduce M).col v) (t : Triangular (f.minor i v) m) :
    Triangular M (m+1) := by
  obtain ⟨u,on_⟩ := f.on_entry i col
  obtain ⟨x,y,diag,low⟩ := t
  have off := f.off i col
  let r := fun k => (x k).val
  let c := fun k => (y k).val
  have rx : u ∉ range r := by
    rintro ⟨k,rfl⟩
    exact zero_ne_one ((off (x k)).symm.trans on_)
  have cy : v ∉ range c := by
    rintro ⟨k,h⟩
    exact (y k).property h
  let r' : Fin (m+1) ↪ X := ⟨Fin.cons u r, Fin.cons_injective_iff.2
    ⟨rx,Subtype.val_injective.comp x.injective⟩⟩
  let c' : Fin (m+1) ↪ Y := ⟨Fin.cons v c, Fin.cons_injective_iff.2
    ⟨cy,Subtype.val_injective.comp y.injective⟩⟩
  refine ⟨r', c', ?_, ?_⟩
  · intro k
    cases k using Fin.cases with
    | zero => exact on_
    | succ k => simpa [r',c',r,c,minor] using diag k
  · intro k j h
    cases k using Fin.cases with
    | zero => exact absurd h (Fin.not_lt_zero _)
    | succ k =>
      cases j using Fin.cases with
      | zero => simpa [r',c',r] using off (x k)
      | succ j => simpa [r',c',r,c,minor] using low k j (Fin.succ_lt_succ_iff.1 h)

/-- No row or column operations are used, even when the induction
changes which side supplies the basis. -/
theorem Extreme.triangle (e : Extreme M m) : Triangular M m := by
  induction m generalizing X Y with
  | zero => exact ⟨⟨Fin.elim0,fun {i} => i.elim0⟩, ⟨Fin.elim0,fun {i} => i.elim0⟩,
      fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    have step {U V : Type} [Fintype U] [Fintype V] {A : Matrix U V ℝ} (f : Frame A (m+1))
        (h : Isolated f.H) : Triangular A (m+1) := by
      obtain ⟨i,iso⟩ := h
      obtain ⟨v,col,unit⟩ := f.unit i
      exact f.extend i col (ih (f.smaller i iso col unit))
    obtain ⟨f⟩ := e.frame
    obtain ⟨g⟩ := e.transpose.frame
    exact (f.orient g (Nat.succ_pos m)).elim (step f) (fun h => (step g h).transpose)

end SignProjection.Front.Parity
