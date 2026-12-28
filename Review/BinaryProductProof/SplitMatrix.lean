module

public import Review.BinaryProductProof.SplitPresentation
public import Review.BinaryProductProof.SplitDensity
public import Review.BinaryProductProof.SplitDescent

@[expose] public section

/-! # Reduction of the strict upper range to a split incidence table -/

noncomputable section
namespace SignProjection.Split

open Finset
open scoped Classical

variable {S T : System} {h q k : ℕ}
variable {I J : Type} {M : Matrix I J ℝ}

private def firstRow (a : S.I ≃ Bool × I) (i : I) := a.symm (false,i)

private def firstCol (b : S.B ≃ Bool × J) (j : J) := b.symm (false,j)

private lemma unroll (a : S.I ≃ Bool × I) (b : S.B ≃ Bool × J)
    (eq : ∀ i j, Model.signedTable M (a i) (b j) = Model.value S i j) (i : I) (j : J) :
    M i j = Model.value S (firstRow a i) (firstCol b j) := by
  rw [← eq,firstRow,firstCol,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  simp [Model.signedTable, Model.bit]

private lemma retained (p : Trace S T) (a : S.I ≃ Bool × I) (b : S.B ≃ Bool × J)
    (eq : ∀ i j, Model.signedTable M (a i) (b j) = Model.value S i j) (i : T.I) :
    Flat p (firstRow a (a (p.row i)).2) := by
  intro f f' same
  have he : Model.value S (p.row i) f = Model.value S (p.row i) f' := by
    change f.val _ = f'.val _
    rw [← p.table,same,p.table]
  change Model.value S _ _ = Model.value S _ _
  rw [← eq,← eq] at he ⊢
  simp only [firstRow,Equiv.apply_symm_apply,Model.signedTable] at he ⊢
  exact congrArg (_ * ·) (mul_left_cancel₀ (sign_ne_zero (Model.bit_sign _)) he)

variable [Fintype I] [Fintype J]

def regular (P : Pattern (fun i j => M i j) q k) :=
  univ.filter fun i => P.tag i = none

def Regime (h q k b : ℕ) :=
  5 ≤ q ∧ 1 ≤ k ∧ q+k = h+1 ∧ 3*(q+1)*2^k < 4*b ∧ b ≤ q*2^k

/-- A small exceptional part and an intrinsically determined width band. -/
theorem matrix (M : Matrix I J ℝ) (hs : 5 ≤ h)
    (sg : ∀ i j, IsSign (M i j)) (row : Reduced M.row) (col : Reduced M.col)
    (rank : M.rank ≤ h+1) (large : h+2 ≤ Fintype.card J)
    (order : Fintype.card J ≤ Fintype.card I)
    (high : (h+2)*C h < Fintype.card I*Fintype.card J) :
    ∃ (q k : ℕ) (P : Pattern (fun i j => M i j) q k), Regime h q k (Fintype.card J) ∧
      3*2^q < 8*#(regular P) ∧ 2*(Fintype.card I-#(regular P))*Fintype.card J ≤ C h := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨S,ea,eb,r,a,b,eq⟩ := Model.realize_table M sg row col
  have big : Above S h :=
    ⟨hs,r.trans rank,by omega,by omega,by rwa [ea,eb]⟩
  obtain ⟨T,k,⟨p⟩,term⟩ := big.terminal
  have d := term.dense big
  obtain ⟨E⟩ := complete p.sub
  obtain ⟨size,c,rich⟩ := thick big p d E
  obtain ⟨P,flat⟩ := present E rich size
  let Q : Pattern (fun i j => M i j) T.b k :=
    P.pull (firstRow a) (firstCol b) (unroll a b eq)
  have mem (i : T.I) : (a (p.row i)).2 ∈ regular Q :=
    mem_filter.mpr ⟨mem_univ _,(flat _).mpr (retained p a b eq i)⟩
  let f (i : T.I) : Bool × (regular Q) :=
    ((a (p.row i)).1,⟨(a (p.row i)).2,mem i⟩)
  have inj : Function.Injective f := by
    intro i j e
    apply p.inj
    apply a.injective
    have u := congrArg Prod.fst e
    have v := congrArg (fun x : Bool × (regular Q) => x.2.val) e
    exact Prod.ext u v
  have count := Fintype.card_le_of_injective f inj
  rw [T.card_a,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] at count
  refine ⟨T.b,k,Q,?_,?_,?_⟩
  · rw [← eb]
    exact ⟨by rw [d.width]; exact d.base,d.pos,by rw [d.width]; exact d.size,
      by rw [d.width]; exact d.cols,d.lift⟩
  · have many := d.rows
    rw [← d.width] at many
    omega
  · rw [← ea,← eb]
    exact (Nat.mul_le_mul_right S.b (Nat.mul_le_mul_left 2
      (Nat.sub_le_sub_left (show T.a ≤ #(regular Q) by omega) _))).trans d.bound

private lemma width_order {m l b : ℕ} (left : Regime h q k b) (right : Regime h m l b) :
    l ≤ k := by
  obtain ⟨_,_,u,_,a⟩ := left
  obtain ⟨_,_,v,c,_⟩ := right
  by_contra! larger
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ l by omega)
  have scale : q ≤ (m+1)*2^j := by
    rw [show q = m+1+j by omega]
    nlinarith only [Nat.mul_le_mul_left (m+1) (Hierarchy.pow_growth j), Nat.zero_le (m*j)]
  rw [eq,pow_add,pow_succ] at c
  nlinarith only [a,c,Nat.mul_le_mul_right (2^k) scale,Nat.zero_le b]

/-- At fixed rank the width identifies the number of exceptional classes. -/
theorem unique {m l b : ℕ} (left : Regime h q k b) (right : Regime h m l b) :
    q = m ∧ k = l := by
  have e := (width_order left right).antisymm (width_order right left)
  have := left.2.2.1
  have := right.2.2.1
  omega

end SignProjection.Split
