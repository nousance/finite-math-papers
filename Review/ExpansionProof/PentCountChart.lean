module
public import Review.ExpansionProof.PentCountModel
public import Review.ExpansionProof.Pentagon

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Pent

open Module Finset Function Core
open scoped Classical


/-!
# Normalizing the five-form and its two contained triples

Write a,b,c,d,e for the oriented input values and p,q,r for the outputs.
For overlap one the singleton array is (p,−r,−q,c) and the pairs are
(a,b),(d,e). For overlap two the array is (q,−a,d,−r) and the pairs
are (b,c),(p,−e). These lists specify both signs and actual labels.
-/

private def reorder (v : Label → Label) (b : Label → Bool)
    (h : ∀ i j, v i = v j → i = j) : Code :=
  (Equiv.ofBijective v (Finite.injective_iff_bijective.mp h), b)

private def first : Code :=
  reorder ![5,7,6,2,0,1,3,4] ![true,false,false,true,true,true,true,true] (by decide +kernel)

private def second : Code :=
  reorder ![6,0,3,7,1,2,5,4] ![true,false,true,false,true,true,true,false] (by decide +kernel)

private theorem first_ok (a b c d e p q r : ℝ)
    (hp : p = a+b+c+d+e) (hq : q = a+b+c) (hr : r = c+d+e) :
    OK ((put first).symm ![a,b,c,d,e,p,q,r]) := by
  norm_num [OK,first,reorder,sign,FiniteMath.Review.ExpansionGeometry.sign]
  exact ⟨by linarith!,by linarith!,by linarith!⟩

private theorem second_ok (a b c d e p q r : ℝ)
    (hp : p = a+b+c+d+e) (hq : q = a+b+c) (hr : r = b+c+d) :
    OK ((put second).symm ![a,b,c,d,e,p,q,r]) := by
  norm_num [OK,second,reorder,sign,FiniteMath.Review.ExpansionGeometry.sign]
  exact ⟨by linarith!,by linarith!,by linarith!⟩

variable {V : Space 8} {P : Chart V 5}

private def input (D : Pentagon P) (x : Vec) (j : Fin 5) : ℝ :=
  sign (D.a j) * x (P.idx j)

private def output (D : Pentagon P) (x : Vec) (i : Label) : ℝ := sign (D.b i) * x i

private theorem output_eq (D : Pentagon P) (x : Vec) (hx : x ∈ V)
    (i : Label) (hi : i ∈ P.pivots) :
    output D x i = ∑ j ∈ support (P.form i), input D x j := by
  have he := D.form_apply i hi (P.read ⟨x,hx⟩)
  rw [P.form_apply,LinearEquiv.symm_apply_apply] at he
  unfold output
  change x i = _ at he
  rw [he,← mul_assoc,sign_mul_self,one_mul]
  exact sum_congr rfl fun j _ => by rw [P.read_apply]; rfl

private theorem layout (D : Pentagon P) (f : Equiv.Perm (Fin 5)) :
    ∃ l : Code, ∀ x : Vec, (put l).symm x =
      ![input D x (f 0),input D x (f 1),input D x (f 2),input D x (f 3),input D x (f 4),
        output D x D.p,output D x D.q,output D x D.r] := by
  let v : Label → Label :=
    ![P.idx (f 0), P.idx (f 1), P.idx (f 2), P.idx (f 3), P.idx (f 4), D.p, D.q, D.r]
  let b : Label → Bool :=
    ![D.a (f 0), D.a (f 1), D.a (f 2), D.a (f 3), D.a (f 4), D.b D.p, D.b D.q, D.b D.r]
  have hv : Surjective v := by
    intro i
    by_cases hi : i ∈ P.pivots
    · rw [D.pivots] at hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact ⟨5,rfl⟩
      · exact ⟨6,rfl⟩
      · exact ⟨7,rfl⟩
    · rw [P.mem_pivots] at hi
      push Not at hi
      obtain ⟨j,rfl⟩ := hi
      obtain ⟨k,rfl⟩ := f.surjective j
      fin_cases k
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
  refine ⟨(Equiv.ofBijective v ⟨Finite.injective_iff_surjective.mpr hv,hv⟩, b), ?_⟩
  intro x
  ext i
  fin_cases i <;> rfl

private theorem read_then (c d : Code) (x : Vec) :
    (put (thenCode c d)).symm x = (put c).symm ((put d).symm x) := by
  apply (put (thenCode c d)).injective
  rw [LinearEquiv.apply_symm_apply,put_then,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]


private theorem sum_three (x : Fin 5 → ℝ) (f : Equiv.Perm (Fin 5)) (a b c : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ i ∈ ({f a,f b,f c} : Finset (Fin 5)), x i = x (f a) + x (f b) + x (f c) := by
  simp [hab,hac,hbc,add_assoc]

private theorem sum_five (x : Fin 5 → ℝ) (f : Equiv.Perm (Fin 5)) :
    ∑ i, x i = x (f 0) + x (f 1) + x (f 2) + x (f 3) + x (f 4) := by
  rw [← Equiv.sum_comp f x,Fin.sum_univ_five]

theorem of_chart (D : Pentagon P) : ∃ c, decode c = V := by
  obtain ⟨f,hq,hr⟩ := D.relabel
  obtain ⟨l,hl⟩ := layout D f
  have eqn (x : Vec) (hx : x ∈ V) :
      output D x D.p =
        input D x (f 0) + input D x (f 1) + input D x (f 2) + input D x (f 3) + input D x (f 4) ∧
      output D x D.q = input D x (f 0) + input D x (f 1) + input D x (f 2) := by
    rw [output_eq D x hx D.p (by simp [D.pivots]), D.full,
        output_eq D x hx D.q (by simp [D.pivots]), hq]
    exact ⟨sum_five _ _, sum_three _ _ _ _ _ (by decide) (by decide) (by decide)⟩
  have suffices_le (c : Code) (hc : V ≤ decode c) : decode c = V :=
    (Submodule.eq_of_le_of_finrank_le hc (by rw [rank_decode,rank_model,P.dim])).symm
  rcases hr with hr | hr
  · refine ⟨thenCode first l,suffices_le _ ?_⟩
    intro x hx
    rw [mem_decode,read_then,hl]
    apply first_ok _ _ _ _ _ _ _ _ (eqn x hx).1 (eqn x hx).2
    rw [output_eq D x hx D.r (by simp [D.pivots]),hr]
    exact sum_three _ _ _ _ _ (by decide) (by decide) (by decide)
  · refine ⟨thenCode second l,suffices_le _ ?_⟩
    intro x hx
    rw [mem_decode,read_then,hl]
    apply second_ok _ _ _ _ _ _ _ _ (eqn x hx).1 (eqn x hx).2
    rw [output_eq D x hx D.r (by simp [D.pivots]),hr]
    exact sum_three _ _ _ _ _ (by decide) (by decide) (by decide)


end FiniteMath.Boundary.Pent
end
