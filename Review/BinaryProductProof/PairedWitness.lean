module

public import Review.BinaryProductProof.WitnessRank
public import Review.BinaryProductProof.BoundaryArithmetic

@[expose] public section

/-!
# One family attaining both endpoints

There are g+1 paired groups (including a reference) and t single
groups. The same construction realizes the four-term family when
only two groups are paired.
-/

noncomputable section
namespace SignProjection.Witness
open Finset Module Hierarchy
open scoped Classical

abbrev Bits (g t : ℕ) := Fin g ⊕ Fin t
abbrev Row (g t : ℕ) := (Bits g t → Bool) ⊕ (Fin t → Bool)
abbrev Col (g t : ℕ) := (Option (Fin g) × Bool) ⊕ Fin t

variable {g t : ℕ}

def read (x : Bits g t → Bool) : Option (Bits g t) → ℝ
  | none => 1
  | some i => turn (x i) 1

def index : Col g t → Option (Bits g t)
  | .inl (none,_) => none
  | .inl (some i,_) => some (.inl i)
  | .inr j => some (.inr j)

def select : Option (Bits g t) → Col g t
  | none => .inl (none,false)
  | some (.inl i) => .inl (some i,false)
  | some (.inr j) => .inr j

lemma select_index (i : Option (Bits g t)) : index (select i) = i := by
  rcases i with _|⟨i|i⟩ <;> rfl

def rare (y : Fin t → Bool) : Col g t → ℝ
  | .inl (_,s) => turn s 1
  | .inr j => turn (y j) 1

def table (g t : ℕ) : Matrix (Row g t) (Col g t) ℝ :=
  Matrix.of fun row col => match row with
    | .inl x => read x (index col)
    | .inr y => rare y col

lemma turn_inj {a b : Bool} (h : turn a 1 = turn b 1) : a = b := by
  cases a <;> cases b <;> norm_num [turn] at *

lemma read_inj (i j : Option (Bits g t)) (h : ∀ x, read x i = read x j) : i = j := by
  cases i <;> cases j
  · rfl
  · have := h (fun _ => true)
    norm_num [read,turn] at this
  · have := h (fun _ => true)
    norm_num [read,turn] at this
  · rename_i i j
    by_contra ne
    have := h (fun k => decide (k = i))
    have diff : j ≠ i := fun e => ne (congrArg some e.symm)
    norm_num [read,turn,diff] at this

lemma turn_sign (s : Bool) : IsSign (turn s 1) := by
  cases s <;> simp [IsSign,turn]

theorem signed (i : Row g t) (j : Col g t) : IsSign (table g t i j) := by
  rcases i with x | y
  · change IsSign (read x (index j))
    cases index j
    · exact Or.inl rfl
    · exact turn_sign _
  · rcases j with ⟨_,_⟩|_ <;> exact turn_sign _

theorem row_reduced (g t : ℕ) : Reduced (table g t).row := by
  constructor
  · rintro (x|y) (x'|y') same
    · have eq : x = x' := by
        funext i
        have e : read x (index (select (some i))) = read x' (index (select (some i))) :=
          same (select (some i))
        rw [select_index] at e
        exact turn_inj e
      rw [eq]
    · have : (1 : ℝ) = -1 := same (.inl (none,true))
      norm_num at this
    · have : (-1 : ℝ) = 1 := same (.inl (none,true))
      norm_num at this
    · have eq : y = y' := by
        funext j
        exact turn_inj (same (.inr j))
      rw [eq]
  · have fixed (i : Row g t) : table g t i (.inl (none,false)) = 1 := by
      cases i <;> rfl
    intro i j opp
    have h := opp (.inl (none,false))
    rw [Matrix.row_apply, Matrix.row_apply,fixed,fixed] at h
    norm_num at h

theorem col_reduced (g t : ℕ) : Reduced (table g t).col := by
  constructor
  · intro i j eq
    have same := read_inj (index i) (index j) (fun x => eq (.inl x))
    have align : rare (fun _ => false) i = rare (fun _ => false) j :=
      eq (.inr (fun _ => false))
    rcases i with ⟨_|i,b⟩|i <;> rcases j with ⟨_|j,c⟩|j <;>
      simp [index,rare] at same align ⊢
    · exact turn_inj align
    · exact ⟨same,turn_inj align⟩
    · exact same
  · have fixed (j : Col g t) : table g t (.inl (fun _ => false)) j = 1 := by
      change read (fun _ => false) (index j) = 1
      cases index j <;> rfl
    intro i j opp
    have h := opp (.inl (fun _ => false))
    rw [Matrix.col_apply,Matrix.col_apply,fixed,fixed] at h
    norm_num at h

def generators (g t : ℕ) : Option (Option (Bits g t)) → Row g t → ℝ
  | none => (table g t).col (.inl (none,true)) - (table g t).col (.inl (none,false))
  | some i => (table g t).col (select i)

theorem upper (g t : ℕ) : (table g t).rank ≤ g+t+1+1 := by
  let V := Submodule.span ℝ (Set.range (generators g t))
  have gen (a) : generators g t a ∈ V := Submodule.subset_span (Set.mem_range_self _)
  have sub : Submodule.span ℝ (Set.range (table g t).col) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,b⟩|j,rfl⟩
    · have u : (table g t).col (.inl (i,false)) ∈ V := by
        cases i with
        | none => exact gen (some none)
        | some i => exact gen (some (some (.inl i)))
      cases b
      · exact u
      have eq : (table g t).col (.inl (i,true)) =
          (table g t).col (.inl (i,false)) + generators g t none := by
        funext v
        rcases v with x|y <;> cases i <;> simp [generators,table,rare,index,read,turn]
      rw [eq]
      exact V.add_mem u (gen none)
    · exact gen (some (some (.inr j)))
  rw [← Matrix.finrank_span_range_col]
  apply (Submodule.finrank_mono sub).trans
  have cap : finrank ℝ V ≤ Fintype.card (Option (Option (Bits g t))) :=
    finrank_range_le_card (R:=ℝ) (generators g t)
  simpa [Bits] using cap

def ordinary (g t : ℕ) : Finset (Row g t) :=
  (univ : Finset (Bits g t → Bool)).image Sum.inl

lemma ordinary_count (g t : ℕ) : #(ordinary g t) = 2^(g+t) := by
  unfold ordinary
  rw [card_image_of_injective _ Sum.inl_injective,card_univ,Fintype.card_fun]
  simp [Bits]

lemma row_count (g t : ℕ) : Fintype.card (Row g t) = 2^(g+t)+2^t := by
  simp [Row,Bits]

lemma col_count (g t : ℕ) : Fintype.card (Col g t) = 2*(g+t+1)-t := by
  simp [Col]
  omega

theorem survives {l : ℕ} (ng : 1 ≤ g) (pos : 1 ≤ l) (le : l ≤ 2^t) :
    (table g t).rank = g+t+1+1 ∧ Survives (table g t) l := by
  apply survival_certificate (table g t) signed (row_reduced g t) (g+t+1) l pos
    (upper g t) (.inl (none,false)) (.inl (none,true)) (ordinary g t)
  · intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    rfl
  · rintro (x|y) hi
    · exact (hi (mem_image_of_mem _ (mem_univ x))).elim
    · exact (show (1 : ℝ) ≠ -1 by norm_num)
  · rw [ordinary_count,Nat.add_sub_cancel,pow_add]
    have b : 2 ≤ 2^g := Nat.pow_le_pow_right (show 0 < 2 by decide) ng
    have := Nat.mul_le_mul_right (2^t) b
    omega
  · rw [ordinary_count,row_count]
    omega

end SignProjection.Witness
