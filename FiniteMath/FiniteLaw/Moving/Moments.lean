module

public import FiniteMath.FiniteLaw.Moving.Overlap

/-! Exact first moment of the full family. A ratio can send a letter outside
the alphabet, so its factor is the mass of the image, extended by zero. -/

@[expose] public section
noncomputable section
namespace JSS.Moving

open Finset Matrix JSS.Multiplicity
open scoped Classical

variable {ι : Type} [Fintype ι] {F : Type*} [Field F] {v : ι → ℝ} {k n : ℕ}

def atom (a : ι → F) (v : ι → ℝ) (y : F) := ∑ i, if a i = y then v i else 0

def pattern (a : ι → F) (v : ι → ℝ) {I : Type} [Fintype I] (g : I → ratios a) :=
  ∑ x, v x * ∏ i, atom a v ((g i : F) * a x)

def leading (a : ι → F) (v : ι → ℝ) (k n : ℕ) :=
  2 * (n.choose k : ℝ) * (atom a v 0)^(k*n) +
  2 * (n.choose (k+1) : ℝ) * ∑ g : Fin k → ratios a, (pattern a v g)^n

theorem prop_probability (a : ι → F) (hs : ∑ i, v i = 1) (P : PropLabel (ratios a) n k) :
    columnMass v a (.inr P) = pattern a v P.2 := by
  let r := anchor P.1
  let S := P.1.val
  let E (x : ι) (i : Fin n) (y : ι) :=
    if i = r then y = x else i ∈ S → a y = propMultiplier P i * a x
  let f (x : ι) (i : Fin n) (y : ι) := if E x i y then v y else 0
  have expand (z : Fin n → ι) :
      (if (fun i => a (z i)) ∈ rowSpace (.inr P) then maskMass v z else 0) =
        ∑ x, ∏ i, f x i (z i) := by
    have char (x : ι) : (∀ i, E x i (z i)) ↔
        z r = x ∧ (fun i => a (z i)) ∈ rowSpace (.inr P) := by
      constructor
      · intro h
        have e : z r = x := by simpa [E] using h r
        subst x
        refine ⟨rfl,?_⟩
        intro i hi
        by_cases e' : i = r
        · subst i
          simp [r,propMultiplier_anchor]
        · have he := h i
          simp only [E,ite_eq_right e'] at he
          exact he hi
      · rintro ⟨rfl,h⟩ i
        by_cases e : i = r
        · simp [E,e]
        · simp only [E,ite_eq_right e]
          exact fun hi => h i hi
    unfold f
    simp_rw [Fintype.prod_ite_zero,char]
    rw [sum_eq_single_of_mem (z r) (mem_univ _) (by
      intro x _ e
      simp [Ne.symm e])]
    simp [maskMass]
  unfold columnMass eventMass pattern
  simp_rw [expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← Fintype.prod_sum (f x)]
  let h (i : Fin n) := ∑ y, f x i y
  have hr : h r = v x := by simp [h,f,E]
  have supp : (∏ i ∈ S, h i) = ∏ i, h i := by
    apply prod_subset (subset_univ S)
    intro i _ hi
    have ne : i ≠ r := fun e => hi (e.symm ▸ (anchor_mem P.1 : r ∈ S))
    simp [h,f,E,ne,hi,hs]
  rw [← supp,← prod_erase_mul S h (show r ∈ S from anchor_mem P.1),hr,mul_comm,
    prod_subtype (S.erase r) (fun _ => Iff.rfl) h]
  congr 1
  apply prod_congr rfl
  intro i _
  obtain ⟨ne,hi⟩ := mem_erase.mp i.property
  simp only [h,f,E,ite_eq_right ne,hi,true_implies,propMultiplier_erase P i,atom]

theorem reindex (a : ι → F) (v : ι → ℝ) {I : Type} [Fintype I] [DecidableEq I]
    (hI : Fintype.card I = k) (n : ℕ) :
    (∑ g : I → ratios a, (pattern a v g)^n) =
      ∑ g : Fin k → ratios a, (pattern a v g)^n := by
  let e : I ≃ Fin k := (Fintype.equivFin I).trans (finCongr hI)
  let E := Equiv.arrowCongr e (Equiv.refl (ratios a))
  apply Fintype.sum_equiv E
  intro g
  unfold pattern
  congr 1
  apply sum_congr rfl
  intro x _
  congr 1
  apply Fintype.prod_equiv e
  intro i
  simp [E, Equiv.arrowCongr, Function.comp_def]

theorem label_moment (a : ι → F) (hv : ∀ i, 0 < v i) (hs : ∑ i, v i = 1) (n k : ℕ) :
    (∑ l : Label (ratios a) n k, Sparse.mass v
      (fun X : Sparse.Square n ι => labelEvent l (X.map a))) = leading a v k n := by
  simp_rw [Shannon.Counting.label_mass_eq_row]
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul]
  rw [Fintype.sum_sum_type]
  simp_rw [Shannon.Counting.zeroLabel_mass hv hs]
  have prop (P : PropLabel (ratios a) n k) :
      Sparse.mass v (fun X : Sparse.Square n ι => rowEvent (.inr P) (X.map a)) =
        (pattern a v P.2)^n :=
    (rowEvent_mass v a (.inr P)).trans (congrArg (fun z : ℝ => z^n) (prop_probability a hs P))
  simp_rw [prop]
  rw [Fintype.sum_sigma]
  have hS (S : PropSupport n k) :
      (∑ g : S.val.erase (anchor S) → ratios a, (pattern a v g)^n) =
      ∑ g : Fin k → ratios a, (pattern a v g)^n :=
    reindex a v (I := S.val.erase (anchor S))
      (by simp only [Fintype.card_coe,card_erase_anchor]) n
  simp_rw [hS]
  simp only [sum_const,card_univ,card_propSupport,card_zeroLabel,nsmul_eq_mul,leading,atom]
  ring

omit [Field F] in
theorem continuous_atom (a : ι → F) (y : F) : Continuous (fun v => atom a v y) := by
  unfold atom
  apply continuous_finsetSum
  intro i _
  by_cases h : a i = y <;> simp only [h,ite_true,ite_false] <;> fun_prop

theorem continuous_leading (a : ι → F) (k n : ℕ) : Continuous (fun v => leading a v k n) := by
  unfold leading pattern
  have h := continuous_atom a
  fun_prop

end JSS.Moving
