module

public import Review.BinaryProductProof.ClassStatement
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
/-!
# The two tables and the catalogue entries 148 and 149
-/
noncomputable section
namespace FiniteMath.Verification.ProductClasses
open Matrix

/-- Entries of a table can be compared. The instance search does not see this through the type of
matrices. -/
local instance cell (M : Table) (i : Fin 9) (j : Fin 16) (n : ℕ) : Decidable (M i j = n) :=
  Nat.decEq _ _

local instance row (M : Table) (i i' : Fin 9) : Decidable (∀ j, M i j = M i' j) := inferInstance

local instance (i : Fin 9) (x : Fin 16) : Decidable (wordCells i x) := by
  unfold wordCells; infer_instance

local instance (i : Fin 9) (x : Fin 16) : Decidable (isolatedCells i x) := by
  unfold isolatedCells; infer_instance

/-- A permutation from two lists that are inverse to each other. -/
def permOf {n : ℕ} (f g : Fin n → Fin n) (h : ∀ i, g (f i) = i) (h' : ∀ i, f (g i) = i) :
    Equiv.Perm (Fin n) := ⟨f,g,h,h'⟩

theorem same_148 : Equivalent word class148 :=
  ⟨Equiv.refl _,permOf ![8,4,2,1,12,10,6,9,5,3,14,13,11,7,15,0]
    ![15,3,2,9,1,8,6,13,0,7,5,12,4,11,10,14] (by decide) (by decide),by decide +kernel⟩

theorem same_149 : Equivalent isolated class149 :=
  ⟨permOf ![1,2,3,4,8,7,6,5,0] ![8,0,1,2,3,7,6,5,4] (by decide) (by decide),
    permOf ![0,8,4,12,2,10,6,14,1,9,5,13,3,11,7,15]
      ![0,8,4,12,2,10,6,14,1,9,5,13,3,11,7,15] (by decide) (by decide),by decide +kernel⟩

theorem basic_word : Basic word :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem basic_isolated : Basic isolated :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

/-! ## The rank -/

/-- The rank from two integral factorizations. -/
lemma rank_of (M : Table) (A : Matrix (Fin 9) (Fin 5) ℤ) (B : Matrix (Fin 5) (Fin 16) ℤ)
    (P : Matrix (Fin 5) (Fin 9) ℤ) (Q : Matrix (Fin 16) (Fin 5) ℤ)
    (h : A*B = M.map (Nat.cast : ℕ → ℤ)) (k : P*(A*B)*Q = 1) : realRank M = 5 := by
  let c := Int.castRingHom ℝ
  have e : M.map (Nat.cast : ℕ → ℝ) = A.map c * B.map c := by
    rw [← Matrix.map_mul,h]
    ext i j
    simp [c]
  have one : P.map c * (A.map c * B.map c) * Q.map c = 1 := by
    rw [← Matrix.map_mul,← Matrix.map_mul,← Matrix.map_mul,k,Matrix.map_one] <;> simp
  unfold realRank
  rw [e]
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width (A.map c))
  · have a := rank_mul_le_left (P.map c * (A.map c * B.map c)) (Q.map c)
    rw [one,rank_one,Fintype.card_fin] at a
    exact a.trans (rank_mul_le_right _ _)

/-- The first five rows. -/
def top (M : Table) : Matrix (Fin 5) (Fin 16) ℤ := fun k j => M (k.castLE (by decide)) j

/-- The columns `0, 1, 2, 4, 8`. -/
def picks : Matrix (Fin 16) (Fin 5) ℤ := fun j k => if j = ![0,1,2,4,8] k then 1 else 0

theorem rank_word : realRank word = 5 :=
  rank_of word (fun i k => if i.val = k.val ∨ (5 ≤ i.val ∧ (k.val = 0 ∨ i.val = k.val+4)) then 1 else 0)
    (top word) (fun k i => if i.val = k.val then 1 else 0) picks (by decide +kernel) (by decide +kernel)

theorem rank_isolated : realRank isolated = 5 :=
  rank_of isolated (fun i k => if i.val = k.val ∨ (5 ≤ i.val ∧ k.val = 0) then 1 else
      if 5 ≤ i.val ∧ i.val = k.val+4 then -1 else 0)
    (top isolated) (fun k i => if i.val = k.val then 1 else
      if k.val = 0 ∧ i.val ≤ 4 then -1 else 0) picks (by decide +kernel) (by decide +kernel)

/-- Only the second table has a row of ones. -/
theorem apart : ¬Equivalent word isolated := by
  rintro ⟨r,c,h⟩
  have k : ∀ i, ∃ x, word i x = 0 := by decide +kernel
  obtain ⟨x,hx⟩ := k (r 0)
  have := h 0 (c.symm x)
  rw [Equiv.apply_symm_apply,hx] at this
  exact absurd this (by simp [isolated])

/-! ## The printed properties -/

/-- The word with given digits. -/
def join (v : Fin 4 → ℕ) (h : ∀ i, v i = 0 ∨ v i = 1) : Fin 16 :=
  ⟨v 0 + 2*v 1 + 4*v 2 + 8*v 3,by
    rcases h 0 with a|a <;> rcases h 1 with b|b <;> rcases h 2 with c|c <;> rcases h 3 with d|d <;>
      rw [a,b,c,d] <;> decide⟩

lemma bit_join (v : Fin 4 → ℕ) (h : ∀ i, v i = 0 ∨ v i = 1) (i : Fin 4) :
    bit (join v h) i.val = v i := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  unfold bit join
  fin_cases i <;> simp <;> omega

lemma join_zero (v : Fin 4 → ℕ) (h : ∀ i, v i = 0 ∨ v i = 1) : join v h = 0 ↔ ∀ i, v i = 0 := by
  rw [Fin.ext_iff,Fin.forall_fin_succ,Fin.forall_fin_succ,Fin.forall_fin_succ,Fin.forall_fin_one]
  change v 0 + 2*v 1 + 4*v 2 + 8*v 3 = 0 ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0
  omega

/-- Rows by their number: the first, the next four, and the last four. -/
lemma nine (P : Fin 9 → Prop) (h0 : P 0) (h1 : ∀ i : Fin 4, P ⟨i+1,by omega⟩)
    (h2 : ∀ i : Fin 4, P ⟨i+5,by omega⟩) : ∀ i, P i := by
  intro i
  obtain ⟨i,hi⟩ := i
  have : i = 0 ∨ (1 ≤ i ∧ i ≤ 4) ∨ 5 ≤ i := by omega
  rcases this with rfl|h|h
  · exact h0
  · have := h1 ⟨i-1,by omega⟩
    simpa [show i-1+1 = i by omega] using this
  · have := h2 ⟨i-5,by omega⟩
    simpa [show i-5+5 = i by omega] using this

theorem shape_148 {M : Table} (h : Basic M) : Equivalent word M ↔
    ∃ r : Equiv.Perm (Fin 9), ∀ i : Fin 4, ∀ j,
      M (r 0) j + M (r ⟨i + 1, by omega⟩) j = M (r ⟨i + 5, by omega⟩) j := by
  constructor
  · rintro ⟨r,c,e⟩
    refine ⟨r.symm,fun i j => ?_⟩
    have k : ∀ (i : Fin 4) (x : Fin 16),
        word 0 x + word ⟨i+1,by omega⟩ x = word ⟨i+5,by omega⟩ x := by decide +kernel
    rw [e,e,e,Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact k i (c j)
  rintro ⟨r,rel⟩
  let v (j : Fin 16) : Fin 4 → ℕ := fun i => M (r ⟨i+1,by omega⟩) j
  have hv (j) (i) : v j i = 0 ∨ v j i = 1 := h.binary _ _
  let f (j : Fin 16) : Fin 16 := join (v j) (hv j)
  -- the first row is determined by the next four
  have first (j) : M (r 0) j = if f j = 0 then 1 else 0 := by
    split
    next z =>
      have z := (join_zero _ _).mp z
      refine (h.binary _ _).resolve_left fun z0 => ?_
      obtain ⟨i,hi⟩ := h.column_nonzero j
      obtain ⟨i,rfl⟩ := r.surjective i
      revert hi
      refine nine (fun i => ¬M (r i) j ≠ 0) (by simp [z0]) (fun i => ?_) (fun i => ?_) i
      · exact not_not.mpr (z i)
      · rw [← rel,z0,show M (r ⟨i+1,_⟩) j = 0 from z i]; simp
    next z =>
      refine (h.binary _ _).resolve_right fun o => z ((join_zero _ _).mpr fun i => ?_)
      have a := rel i j
      have b := h.binary (r ⟨i+5,by omega⟩) j
      have d := hv j i
      change _ + v j i = _ at a
      omega
  have rows (j) : ∀ i, M (r i) j = word i (f j) := by
    apply nine
    · exact first j
    · intro i
      have : word ⟨i+1,by omega⟩ (f j) = bit (f j) i := by
        simp [word,show i.val+1 ≤ 4 by omega]
      rw [this,bit_join]
    · intro i
      have : word ⟨i+5,by omega⟩ (f j) = bit (f j) i + if f j = 0 then 1 else 0 := by
        simp [word,show ¬i.val+5 ≤ 4 by omega]
      rw [this,bit_join,← rel,first,add_comm]
  have inj : Function.Injective f := fun j j' e => h.columns _ _ fun i => by
    obtain ⟨i,rfl⟩ := r.surjective i
    rw [rows,rows,e]
  refine ⟨r.symm,Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),fun i j => ?_⟩
  have := rows j (r.symm i)
  rwa [Equiv.apply_symm_apply] at this

theorem shape_149 {M : Table} : Equivalent isolated M ↔
    ∃ r : Equiv.Perm (Fin 9), (∀ j, M (r 8) j = 1) ∧
      (∀ i : Fin 4, ∀ j, M (r ⟨i, by omega⟩) j + M (r ⟨7 - i, by omega⟩) j = M (r 8) j) ∧
      ∀ w : Fin 4 → Fin 2, ∃! j, ∀ i : Fin 4, M (r ⟨i, by omega⟩) j = (w i).val := by
  -- the order of the rows in the catalogue
  let t : Equiv.Perm (Fin 9) := permOf ![1,2,3,4,8,7,6,5,0] ![8,0,1,2,3,7,6,5,4] (by decide) (by decide)
  constructor
  · rintro ⟨r,c,e⟩
    have row (i) (j) : M ((t.trans r.symm) i) j = isolated (t i) (c j) := by
      rw [e]; simp
    refine ⟨t.trans r.symm,fun j => ?_,fun i j => ?_,fun w => ?_⟩
    · rw [row]; rfl
    · rw [row,row,row]
      have k : ∀ (i : Fin 4) (x : Fin 16), isolated (t ⟨i,by omega⟩) x +
          isolated (t ⟨7-i,by omega⟩) x = isolated (t 8) x := by decide +kernel
      exact k i (c j)
    · have hw (i) : (w i).val = 0 ∨ (w i).val = 1 := by omega
      have dig : ∀ (i : Fin 4) (x : Fin 16), isolated (t ⟨i,by omega⟩) x = bit x i := by decide +kernel
      have sep : ∀ x y : Fin 16, (∀ i : Fin 4, bit x i = bit y i) → x = y := by decide +kernel
      refine ⟨c.symm (join (fun i => w i) hw),fun i => ?_,fun j hj => ?_⟩
      · rw [row,dig,Equiv.apply_symm_apply,bit_join]
      · rw [Equiv.eq_symm_apply]
        refine sep _ _ fun i => ?_
        rw [bit_join,← hj i,row,dig]
  · rintro ⟨r,one,rel,bij⟩
    let v (j : Fin 16) : Fin 4 → ℕ := fun i => M (r ⟨i,by omega⟩) j
    have hv (j) (i) : v j i = 0 ∨ v j i = 1 := by
      have := rel i j
      rw [one] at this
      change v j i + _ = 1 at this
      omega
    let f (j : Fin 16) : Fin 16 := join (v j) (hv j)
    have inj : Function.Injective f := by
      intro j j' e
      let w : Fin 4 → Fin 2 := fun i => ⟨v j' i,by have := hv j' i; omega⟩
      refine (bij w).unique (fun i => ?_) (fun i => rfl)
      change v j i = v j' i
      rw [← bit_join (v j) (hv j),← bit_join (v j') (hv j')]
      exact congrArg (fun x => bit x i.val) e
    have low (i : Fin 4) (j) : M (r ⟨i,by omega⟩) j = bit (f j) i := (bit_join (v j) (hv j) i).symm
    have rows (j) : ∀ i, M (r (t.symm i)) j = isolated i (f j) := by
      apply nine
      · exact one j
      · intro i
        have a : t.symm ⟨i+1,by omega⟩ = ⟨i,by omega⟩ := by
          revert i; decide
        have b : isolated ⟨i+1,by omega⟩ (f j) = bit (f j) i := by
          simp [isolated,show i.val+1 ≤ 4 by omega]
        rw [a,b,low]
      · intro i
        have a : t.symm ⟨i+5,by omega⟩ = ⟨7-i,by omega⟩ := by
          revert i; decide
        have b : isolated ⟨i+5,by omega⟩ (f j) = 1 - bit (f j) i := by
          simp [isolated,show ¬i.val+5 ≤ 4 by omega]
        have := rel i j
        rw [one,low] at this
        rw [a,b]
        omega
    refine ⟨r.symm.trans t,Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),fun i j => ?_⟩
    have := rows j (t (r.symm i))
    rwa [Equiv.symm_apply_apply,Equiv.apply_symm_apply] at this

/-! The same with the rows numbered as in the catalogue paper. -/

theorem indexed_148 {M : Table} (h : Basic M) : Equivalent word M ↔
    ∃ r : Equiv.Perm (Fin 9), ∀ i k : Fin 9, 1 ≤ i.val → i.val ≤ 4 → k.val = i.val + 4 →
      ∀ j, M (r 0) j + M (r i) j = M (r k) j := by
  rw [shape_148 h]
  refine exists_congr fun r => ⟨fun a i k one four e j => ?_,fun a i j =>
    a ⟨i+1,by omega⟩ ⟨i+5,by omega⟩ (by simp) (by simp) (by simp) j⟩
  obtain ⟨i,hi⟩ := i
  obtain ⟨k,hk⟩ := k
  obtain ⟨i,rfl⟩ : ∃ l, i = l+1 := ⟨i-1,by simp at one; omega⟩
  obtain rfl : k = i+5 := by simp at e; omega
  exact a ⟨i,by simp at four; omega⟩ j

theorem indexed_149 {M : Table} : Equivalent isolated M ↔
    ∃ r : Equiv.Perm (Fin 9), (∀ j, M (r 8) j = 1) ∧
      (∀ i k : Fin 9, i.val ≤ 3 → k.val = 7 - i.val → ∀ j, M (r i) j + M (r k) j = M (r 8) j) ∧
      ∀ w : Fin 4 → Fin 2, ∃! j, ∀ i : Fin 4, M (r (i.castAdd 5)) j = (w i).val := by
  rw [shape_149]
  refine exists_congr fun r => and_congr_right fun _ => and_congr ⟨fun a i k three e j => ?_,
    fun a i j => a ⟨i,by omega⟩ ⟨7-i,by omega⟩ (by simp; omega) (by simp) j⟩ Iff.rfl
  obtain ⟨i,hi⟩ := i
  obtain ⟨k,hk⟩ := k
  obtain rfl : k = 7-i := by simpa using e
  exact a ⟨i,by simp at three; omega⟩ j

/-! ## The marked cells -/

theorem cells :
    ({p : Fin 9 × Fin 16 | wordCells p.1 p.2}.ncard = 5 ∧
      (∀ i x, wordCells i x → word i x = 1) ∧
      ∀ i x i' x', wordCells i x → wordCells i' x' → (i, x) ≠ (i', x') →
        word i x' = 0 ∨ word i' x = 0) ∧
    ({p : Fin 9 × Fin 16 | isolatedCells p.1 p.2}.ncard = 8 ∧
      (∀ i x, isolatedCells i x → isolated i x = 1) ∧
      ∀ i x i' x', isolatedCells i x → isolatedCells i' x' → (i, x) ≠ (i', x') →
        isolated i x' = 0 ∨ isolated i' x = 0) := by
  have count (P : Fin 9 → Fin 16 → Prop) [∀ i x, Decidable (P i x)] :
      {p : Fin 9 × Fin 16 | P p.1 p.2}.ncard = (Finset.univ.filter fun p : Fin 9 × Fin 16 => P p.1 p.2).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext p; simp
  refine ⟨⟨?_,by decide +kernel,by decide +kernel⟩,?_,by decide +kernel,by decide +kernel⟩
  · rw [count wordCells]; decide +kernel
  · rw [count isolatedCells]; decide +kernel

end FiniteMath.Verification.ProductClasses
end
