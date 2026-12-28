module

public import Review.BinaryProductProof.FrontParityDegree
public import Review.BinaryProductProof.FrontTable

@[expose] public section

/-! # Opposite orders at a maximal pair of sizes -/

noncomputable section
namespace SignProjection.Front.Parity

open Set Module
open scoped Classical


variable {m : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

structure Extreme (M : Matrix X Y ℝ) (m : ℕ) : Prop where
  bits : ∀ x y, M x y = 0 ∨ M x y = 1
  rows : Function.Injective M.row
  cols : Function.Injective M.col
  rank : M.rank = m
  pair : (Fintype.card X, Fintype.card Y) ∈ front m

/-- Coordinates of the rows and columns relative to an actual column basis. -/
structure Frame (M : Matrix X Y ℝ) (m : ℕ) extends Extreme M m where
  p : Fin m → X → K
  q : Fin m → Y → K
  indep : LinearIndependent K p
  choice : ∀ i, ∃ y, p i = (reduce M).col y
  fac : ∀ x y, reduce M x y = ∑ i, p i x * q i y

variable {M : Matrix X Y ℝ}

theorem Extreme.transpose (e : Extreme M m) : Extreme M.transpose m :=
  ⟨fun y x => e.bits x y, e.cols, e.rows, (Matrix.rank_transpose M).trans e.rank,
    front_swap e.pair⟩

theorem Extreme.zeroes (e : Extreme M m) : (∃ x, M.row x = 0) ∧ (∃ y, M.col y = 0) :=
  origins _ e.bits e.rows e.cols (e.rank.symm ▸ e.pair)

theorem Extreme.parity (e : Extreme M m) : (reduce M).rank = m :=
  (no_loss _ e.bits e.rows e.cols (e.rank.symm ▸ e.pair)).trans e.rank

theorem Extreme.frame (e : Extreme M m) : Nonempty (Frame M m) := by
  obtain ⟨p,q,hp,choice,fac⟩ := (show ∃ (p : Fin m → X → K) (q : Fin m → Y → K),
      LinearIndependent K p ∧ (∀ i, ∃ y, p i = (reduce M).col y) ∧
      ∀ x y, reduce M x y = ∑ i, p i x * q i y from by
    rw [← e.parity]; exact choose_columns _)
  exact ⟨e,p,q,hp,choice,fac⟩

namespace Frame

variable (f : Frame M m)

theorem sep_p : Separates f.p := by
  intro x x' h
  apply f.rows
  funext y
  change M x y = M x' y
  rw [← recover f.bits, ← recover f.bits x', f.fac, f.fac]
  simp only [h]

theorem sep_q : Separates f.q := by
  intro y y' h
  apply f.cols
  funext x
  change M x y = M x y'
  rw [← recover f.bits, ← recover f.bits x y', f.fac, f.fac]
  simp only [h]

theorem combination (y : Y) :
    ∑ i, f.q i y • f.p i = (reduce M).col y := by
  funext x
  change _ = reduce M x y
  rw [f.fac]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem unit (i : Fin m) :
    ∃ y, f.p i = (reduce M).col y ∧ ∀ j, f.q j y = if j = i then 1 else 0 := by
  obtain ⟨y,hy⟩ := f.choice i
  refine ⟨y,hy,Fintype.linearIndependent_iffₛ.1 f.indep (fun j => f.q j y)
    (fun j => if j = i then 1 else 0) ?_⟩
  rw [f.combination, ← hy]
  simp [ite_smul]

theorem zero :
    ∃ y, ∀ j, f.q j y = 0 := by
  obtain ⟨y,hy⟩ := f.toExtreme.zeroes.2
  refine ⟨y,Fintype.linearIndependent_iff.1 f.indep (fun j => f.q j y) ?_⟩
  rw [f.combination]
  funext x
  have : M x y = 0 := congrFun hy x
  simp [reduce, Matrix.col, this]

theorem span_p : Submodule.span K (range f.p) = Submodule.span K (range (reduce M).col) := by
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_mono ?_) ?_
  · rintro _ ⟨i,rfl⟩
    obtain ⟨y,hy⟩ := f.choice i
    exact ⟨y,hy.symm⟩
  · rw [finrank_span_eq_card f.indep, Fintype.card_fin, Matrix.finrank_span_range_col,
      f.toExtreme.parity]

theorem span_q : Submodule.span K (range f.q) = Submodule.span K (range (reduce M).row) := by
  symm
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨x,rfl⟩
    have eq : (reduce M).row x = ∑ i, f.p i x • f.q i := by
      funext y
      change reduce M x y = _
      rw [f.fac]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (mem_range_self i))
  · rw [Matrix.finrank_span_range_row, f.toExtreme.parity]
    simpa [Set.finrank] using finrank_range_le_card (R := K) f.q

abbrev G := graph (colex m) f.p
abbrev H := graph (-colex m) f.q

theorem disjoint (i j : Fin m) (a : f.H.Adj i j) : f.Gᶜ.Adj i j := by
  have hn (y : Y) : (fun x => (rep (reduce M x y) : ℝ)) ∈ Submodule.span ℝ (range M.col) :=
    Submodule.subset_span ⟨y, funext fun x => (recover f.bits x y).symm⟩
  have pay := common_bound (colex_weight m) _ f.indep f.choice f.fac _ hn
  rw [Matrix.finrank_span_range_col, f.rank] at pay
  refine ⟨a.ne, fun b => ?_⟩
  have pos : 0 < Fintype.card (Shared f.p f.q (colex m)) := by
    apply Fintype.card_pos_iff.2
    rcases a.ne.lt_or_gt with lt | gt
    · exact ⟨(i,j),lt,b,a⟩
    · exact ⟨(j,i),gt,b.symm,a.symm⟩
  omega

theorem tight :
    Fintype.card X = cl f.G Finset.univ ∧ Fintype.card Y = cl f.H Finset.univ ∧
      f.H = f.Gᶜ ∧ Threshold f.G := by
  have below := graph_below f.G
  rw [Fintype.card_fin] at below
  have le : cl f.H Finset.univ ≤ cl f.Gᶜ Finset.univ :=
    cl_mono subset_rfl fun i _ j _ => f.disjoint i j
  have right : Fintype.card Y ≤ cl f.H Finset.univ := labels_le _ f.sep_q
  have eq := antichain f.pair ⟨labels_le _ f.sep_p, right.trans le⟩ below
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  have back := b.le.trans right
  refine ⟨a.symm, le_antisymm right (le.trans b.le), cl_graph_eq f.disjoint back,
    graph_threshold _ ?_⟩
  rw [Fintype.card_fin, eq]
  exact f.pair

theorem orient (g : Frame M.transpose m) (pos : 0 < m) :
    Isolated f.H ∨ Isolated g.H := by
  obtain ⟨a, -, e, t⟩ := f.tight
  obtain ⟨-, b, e', t'⟩ := g.tight
  rcases t.isolated (by simpa) with iso | iso
  · right
    by_cases two : 2 ≤ m
    · refine (same_isolates two f.sep_p g.sep_q a b t (show Threshold g.H from e'.symm ▸ threshold_compl t') ?_).1 iso
      rw [f.span_p, g.span_q]
      rfl
    · refine ⟨⟨0,pos⟩, fun w c => c.ne (Fin.ext ?_)⟩
      simp only
      omega
  · exact Or.inl (e.symm ▸ iso)

end Frame

end SignProjection.Front.Parity
