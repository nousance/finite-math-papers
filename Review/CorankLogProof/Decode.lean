module

public import Review.CorankLogProof.Dual

@[expose] public section

/-!
# The relation on the smaller cube

We retain both Schur conditions. The auxiliary condition gives incidence on the smaller
cube. The real condition on decoded words lets us return to the rank count over the reals.
-/

noncomputable section
namespace CorankLog
open Matrix Finset Corner
open scoped Classical

variable {F : Type*} [Field F] {b n t : ℕ}
variable (V : Matrix (Fin b) (Fin b) F) (U : Square t) (r c : Fin b → Fin t)

def row (y : Cube b) : Cube t :=
  fun j => decide (pair V y (fun i => U (r i) j) = 1)

def col (x : Cube b) : Cube t :=
  fun i => decide (pair V (fun j => U i (c j)) x = 1)

/-- On compatible words the two projections retract the two decoders. -/
def both (y x : Cube b) : Prop :=
  binary V y x ∧ row V U r y ∘ c = y ∧ col V U c x ∘ r = x ∧
    binary (bits ℝ U)⁻¹ (row V U r y) (col V U c x)

theorem incidence_both {η K : ℝ} (h : Incidence (binary V) η K) :
    Incidence (both V U r c) η K := by
  intro X Y hX hY hd
  refine h X Y hX hY (hd.trans_le (sum_le_sum fun y _ => Nat.cast_le.mpr (card_le_card ?_)))
  exact fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩

/-- The smaller compatible lists inject into the real lists, including the empty list. -/
theorem decode_le (j : ℕ) :
    Nat.card (Pairs (both V U r c) j j) ≤ Nat.card (Pairs (binary (bits ℝ U)⁻¹) j j) := by
  let f : Pairs (both V U r c) j j → Pairs (binary (bits ℝ U)⁻¹) j j :=
    fun z => ⟨(row V U r ∘ z.val.1, col V U c ∘ z.val.2),
      fun i k => (z.property i k).2.2.2⟩
  apply Nat.card_le_card_of_injective f
  intro z w he
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · have hy : row V U r (z.val.1 i) = row V U r (w.val.1 i) :=
      congrFun (congrArg Prod.fst (congrArg Subtype.val he)) i
    exact (z.property i i).2.1.symm.trans ((congrArg (· ∘ c) hy).trans (w.property i i).2.1)
  · have hx : col V U c (z.val.2 i) = col V U c (w.val.2 i) :=
      congrFun (congrArg Prod.snd (congrArg Subtype.val he)) i
    exact (z.property i i).2.2.1.symm.trans
      ((congrArg (· ∘ r) hx).trans (w.property i i).2.2.1)

def matching (F : Type*) [Field F] (R C : Positions n t) (U : Square t) (W : Square n) :=
  Matches ℝ R C U W ∧ (bits F W).rank ≤ (bits F U).rank

variable {U r c} {R C : Positions n t} {W : Square n}

private lemma reconstruct (hw : matching F R C U W)
    (hd : ((bits F U).submatrix r c).det ≠ 0) (hb : (bits F U).rank = b) (i j : Fin n) :
    bits F W i j = pair ((bits F U).submatrix r c)⁻¹
      (fun k => W i (pick C (c k))) (fun k => W (pick R (r k)) j) := by
  obtain ⟨⟨rfl, _, _⟩, hn⟩ := hw
  have he := schur (bits F W) (pick R ∘ r) (pick C ∘ c) hd (hn.trans hb.le)
  exact congrArg (fun M : Matrix (Fin n) (Fin n) F => M i j) he

private lemma read_bit {i j : Fin n} {a : F} (h : bits F W i j = a) :
    decide (a = 1) = W i j := by
  subst a
  cases he : W i j <;> simp [bits, he]

private lemma recover (hw : matching F R C U W)
    (hd : ((bits F U).submatrix r c).det ≠ 0) (hb : (bits F U).rank = b)
    (i : Fin (n-t)) :
    let V := ((bits F U).submatrix r c)⁻¹
    row V U r ((adjacent R C W).1 i ∘ c) = (adjacent R C W).1 i ∧
    col V U c ((adjacent R C W).2 i ∘ r) = (adjacent R C W).2 i := by
  have hp := hw.1.1
  subst U
  constructor
  · funext j
    exact read_bit (reconstruct hw hd hb (rest R i) (pick C j))
  · funext j
    exact read_bit (reconstruct hw hd hb (pick R j) (rest C i))

private lemma passes (hw : matching F R C U W)
    (hd : ((bits F U).submatrix r c).det ≠ 0) (hb : (bits F U).rank = b)
    (i j : Fin (n-t)) :
    both ((bits F U).submatrix r c)⁻¹ U r c
      ((adjacent R C W).1 i ∘ c) ((adjacent R C W).2 j ∘ r) := by
  unfold both
  rw [(recover hw hd hb i).1, (recover hw hd hb j).2]
  refine ⟨?_, rfl, rfl, compatible hw.1 i j⟩
  have he := reconstruct hw hd hb (rest R i) (rest C j)
  have : bits F W (rest R i) (rest C j) = 0 ∨ bits F W (rest R i) (rest C j) = 1 := by
    cases h : W (rest R i) (rest C j) <;> simp [bits, h]
  rw [he] at this
  exact this

/-- With a simultaneous pivot fixed, the full arrays inject into the smaller lists. -/
theorem encode_le (R C : Positions n t) (hd : ((bits F U).submatrix r c).det ≠ 0)
    (hb : (bits F U).rank = b) :
    Nat.card {W // matching F R C U W} ≤
      Nat.card (Pairs (both ((bits F U).submatrix r c)⁻¹ U r c) (n-t) (n-t)) := by
  let f : {W // matching F R C U W} →
      Pairs (both ((bits F U).submatrix r c)⁻¹ U r c) (n-t) (n-t) :=
    fun W => ⟨(fun i => (adjacent R C W.val).1 i ∘ c,
      fun j => (adjacent R C W.val).2 j ∘ r), passes W.property hd hb⟩
  apply Nat.card_le_card_of_injective f
  intro W Z he
  refine Subtype.ext (determined W.property.1 Z.property.1
    (Prod.ext (funext fun i => ?_) (funext fun i => ?_)))
  · have hy := congrFun (congrArg Prod.fst (congrArg Subtype.val he)) i
    exact (recover W.property hd hb i).1.symm.trans
      ((congrArg (row _ U r) hy).trans (recover Z.property hd hb i).1)
  · have hx := congrFun (congrArg Prod.snd (congrArg Subtype.val he)) i
    exact (recover W.property hd hb i).2.symm.trans
      ((congrArg (col _ U c) hx).trans (recover Z.property hd hb i).2)

end CorankLog
