module

public import Review.BinaryProductProof.FrontCommon

@[expose] public section

/-! # Simultaneous sizes without a triangle

The rank lost modulo two is room on both sides at once. No hypothesis
about the presence of zero types is needed for this direction. -/

noncomputable section
namespace SignProjection.Front.Parity

open Set Module
open scoped Classical


variable {X Y : Type}

/-- Choose zero and one for the residues of a binary real matrix. -/
def reduce (M : Matrix X Y ℝ) : Matrix X Y K :=
  Matrix.of fun x y => if M x y = 0 then 0 else 1

theorem recover {M : Matrix X Y ℝ} (bin : ∀ x y, M x y = 0 ∨ M x y = 1) (x : X) (y : Y) :
    (rep (reduce M x y) : ℝ) = M x y := by
  rcases bin x y with h | h <;> simp [reduce, h]

variable [Fintype X] [Fintype Y]

theorem size_with_loss (M : Matrix X Y ℝ) (bin : ∀ x y, M x y = 0 ∨ M x y = 1)
    (rows : Function.Injective M.row) (cols : Function.Injective M.col) :
    (reduce M).rank ≤ M.rank ∧
      Below M.rank (Fintype.card X + (M.rank - (reduce M).rank),
        Fintype.card Y + (M.rank - (reduce M).rank)) := by
  let N := reduce M
  obtain ⟨p,q,hp,choice,fac⟩ := choose_columns N
  have eq (x y) : M x y = (rep (∑ i, p i x * q i y) : ℝ) := by
    rw [← fac]
    exact (recover bin x y).symm
  have left : ∀ x x', (∀ i, p i x = p i x') → x = x' := by
    intro x x' h
    apply rows
    funext y
    change M x y = M x' y
    simp only [eq, h]
  have right : ∀ y y', (∀ i, q i y = q i y') → y = y' := by
    intro y y' h
    apply cols
    funext x
    change M x y = M x y'
    simp only [eq, h]
  let w := colex N.rank
  have hn (y : Y) : (fun x => (rep (N x y) : ℝ)) ∈ Submodule.span ℝ (range M.col) := by
    exact Submodule.subset_span ⟨y, funext fun x => (recover bin x y).symm⟩
  have pay := common_bound (colex_weight N.rank) N hp choice fac _ hn
  rw [Matrix.finrank_span_range_col] at pay
  have le : N.rank ≤ M.rank := Nat.le_of_add_right_le pay
  refine ⟨le, ?_⟩
  let s := M.rank - N.rank
  have fee : Fintype.card (Shared p q w) ≤ s := Nat.le_sub_of_add_le (by
    rw [add_comm]; exact pay)
  have hb := cover_below (graph w p) (graph (-w) q) fee
  rw [show N.rank + s = M.rank from Nat.add_sub_of_le le] at hb
  exact hb.mono (Prod.mk_le_mk.2 ⟨Nat.add_le_add_right (labels_le w left) s,
    Nat.add_le_add_right (labels_le (-w) right) s⟩)

/-- The forward implication in the size assertion of Theorem S. -/
theorem sizes (M : Matrix X Y ℝ) (bin : ∀ x y, M x y = 0 ∨ M x y = 1)
    (rows : Function.Injective M.row) (cols : Function.Injective M.col) :
    Below M.rank (Fintype.card X, Fintype.card Y) :=
  (size_with_loss M bin rows cols).2.mono (Prod.mk_le_mk.2
    ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩)

/-- At a maximal pair of sizes the parity rank equals the real rank. -/
theorem no_loss (M : Matrix X Y ℝ) (bin : ∀ x y, M x y = 0 ∨ M x y = 1)
    (rows : Function.Injective M.row) (cols : Function.Injective M.col)
    (maximal : (Fintype.card X,Fintype.card Y) ∈ front M.rank) :
    (reduce M).rank = M.rank := by
  obtain ⟨le, hb⟩ := size_with_loss M bin rows cols
  have eq := antichain maximal
    (Prod.mk_le_mk.2 ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩) hb
  have h := congrArg Prod.fst eq
  simp only at h
  omega

end SignProjection.Front.Parity
