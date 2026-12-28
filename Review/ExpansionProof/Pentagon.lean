module

public import Review.ExpansionProof.PentagonDefs
public import Review.ExpansionProof.Reduced

@[expose] public section

/-!
# Normal form on five inputs

Use the full output to orient every input. Alignment then gives one
orientation for each remaining output. The two triples meet in one
or two positions, giving the two five-term presentations in §16.
-/

noncomputable section
namespace FiniteMath.Boundary.Core

open Module Finset Function
open scoped Classical

variable {m : ℕ} {V : Space m}

/-- A five-input reduced section at the threshold has just one full
output and two triples in a suitably chosen chart. -/
theorem Reduced.pentagon (hr : Reduced V) (P : Chart V 5) (hs : signSpan V = V)
    (hc : 2 * (accepted V).card = 2 ^ 5) : ∃ Q : Chart V 5, Nonempty (Pentagon Q) := by
  obtain ⟨-,Q,p,q,r,hpq,hqr,hpr,hpiv,hp,hq,hr'⟩ := hr.five_chart P hs hc
  have hp' : p ∈ Q.pivots := by simp [hpiv]
  have full : support (Q.form p) = univ := eq_univ_of_card _ (by rwa [Fintype.card_fin])
  have ha (j : Fin 5) : ∃ a, coeff (Q.form p) j = sign a := by
    have hn : j ∈ support (Q.form p) := by simp [full]
    rcases (Q.ternary_of_reduced hc.ge hs hr le_rfl p j).resolve_left (mem_support.mp hn)
      with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  choose a ha using ha
  choose b hb using fun i => Q.aligned hp' i (fun R => R.ternary_of_reduced hc.ge hs hr le_rfl)
  refine ⟨Q,⟨⟨p,q,r,hpq,hpr,hqr,hpiv,full,hq,hr',?_,a,b,?_⟩⟩⟩
  · intro he
    exact hqr (Q.eq_of_support hr hs hc le_rfl (by simp [hpiv]) he)
  · intro i _ j
    by_cases hj : j ∈ support (Q.form i)
    · have hj' : j ∈ support (Q.form p) := by simp [full]
      simp only [hj,ite_true,hb i j (mem_support.mp hj') (mem_support.mp hj),ha j]
    · have hz : coeff (Q.form i) j = 0 := by simpa using hj
      simp only [hj,ite_false,hz]

namespace Pentagon

private theorem permutation {a b c d e : Fin 5}
    (hall : ({a,b,c,d,e} : Finset (Fin 5)) = univ) :
    ∃ f : Equiv.Perm (Fin 5), f 0 = a ∧ f 1 = b ∧ f 2 = c ∧ f 3 = d ∧ f 4 = e := by
  let g : Fin 5 → Fin 5 := ![a,b,c,d,e]
  have hg : Surjective g := by
    intro x
    have hx : x ∈ ({a,b,c,d,e} : Finset (Fin 5)) := by simp [hall]
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
  exact ⟨Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr hg,hg⟩,rfl,rfl,rfl,rfl,rfl⟩

private theorem triples {A B : Finset (Fin 5)} (ha : A.card = 3) (hb : B.card = 3)
    (hne : A ≠ B) :
    ∃ f : Equiv.Perm (Fin 5), A = {f 0,f 1,f 2} ∧
      (B = {f 2,f 3,f 4} ∨ B = {f 1,f 2,f 3}) := by
  have hu := card_union_add_card_inter A B
  have hl := card_le_univ (A ∪ B)
  rw [Fintype.card_fin] at hl
  have hi : (A ∩ B).card < 3 := by
    by_contra! h
    exact hne ((eq_of_subset_of_card_le inter_subset_left (by omega : A.card ≤ (A ∩ B).card)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by omega)))
  have hd := card_sdiff_add_card_inter A B
  have he := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at he
  rcases (show (A ∩ B).card = 1 ∨ (A ∩ B).card = 2 by omega) with h|h
  · obtain ⟨a,b,-,hab⟩ := card_eq_two.mp (by omega : (A \ B).card = 2)
    obtain ⟨c,hc⟩ := card_eq_one.mp h
    obtain ⟨d,e,-,hde⟩ := card_eq_two.mp (by omega : (B \ A).card = 2)
    have hA : A = {a,b,c} := by
      rw [← sdiff_union_inter A B,hab,hc]
      ext x
      simp only [mem_insert,mem_singleton,mem_union]
      tauto
    have hB : B = {c,d,e} := by
      rw [← sdiff_union_inter B A,hde,inter_comm B A,hc,union_singleton]
    have hU : A ∪ B = univ := eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
    have hall : ({a,b,c,d,e} : Finset (Fin 5)) = univ := by
      rw [← hU,hA,hB]
      ext x
      simp only [mem_insert,mem_singleton,mem_union]
      tauto
    obtain ⟨f,h₀,h₁,h₂,h₃,h₄⟩ := permutation hall
    exact ⟨f,by rw [h₀,h₁,h₂,hA],Or.inl (by rw [h₂,h₃,h₄,hB])⟩
  · obtain ⟨a,ha'⟩ := card_eq_one.mp (by omega : (A \ B).card = 1)
    obtain ⟨b,c,-,hbc⟩ := card_eq_two.mp h
    obtain ⟨d,hd'⟩ := card_eq_one.mp (by omega : (B \ A).card = 1)
    obtain ⟨e,he'⟩ := card_eq_one.mp (show (A ∪ B)ᶜ.card = 1 by
      rw [card_compl,Fintype.card_fin]
      omega)
    have hA : A = {a,b,c} := by rw [← sdiff_union_inter A B,ha',hbc,singleton_union]
    have hB : B = {b,c,d} := by
      rw [← sdiff_union_inter B A,hd',inter_comm B A,hbc]
      ext x
      simp only [mem_insert,mem_singleton,mem_union]
      tauto
    have hU := union_compl (A ∪ B)
    rw [he'] at hU
    have hall : ({a,b,c,d,e} : Finset (Fin 5)) = univ := by
      rw [← hU,hA,hB]
      ext x
      simp only [mem_insert,mem_singleton,mem_union]
      tauto
    obtain ⟨f,h₀,h₁,h₂,h₃,h₄⟩ := permutation hall
    exact ⟨f,by rw [h₀,h₁,h₂,hA],Or.inr (by rw [h₁,h₂,h₃,hB])⟩

/-- Name the supports as 123,345 or 123,234, using zero-based indices. -/
theorem relabel {P : Chart V 5} (D : Pentagon P) :
    ∃ f : Equiv.Perm (Fin 5), support (P.form D.q) = {f 0,f 1,f 2} ∧
      (support (P.form D.r) = {f 2,f 3,f 4} ∨ support (P.form D.r) = {f 1,f 2,f 3}) :=
  triples D.left D.right D.distinct

end Pentagon
end FiniteMath.Boundary.Core
end
