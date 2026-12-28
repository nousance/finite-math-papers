module

public import Review.ExpansionProof.TripodSigns

@[expose] public section

/-!
# The two original triple presentations of the five-input core

All three identities below hold on the entire real input space. The
same signed permutation is used for the three forms. The signs of the
last two outputs are chosen relative to the first output.
-/

noncomputable section
namespace FiniteMath.Boundary.Core.Chart

open Module Finset Function
open scoped Classical

variable {m : ℕ} {V : Space m}

private theorem three_sum {L : Form 5} {a b c : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : support L = {a,b,c}) (x : Fin 5 → ℝ) :
    L x = coeff L a * x a + coeff L b * x b + coeff L c * x c := by
  have he : L x = ∑ i ∈ support L, coeff L i * x i := by
    rw [form_sum]
    symm
    apply sum_subset_zero_on_sdiff (subset_univ _)
    · intro i hi
      exact mul_eq_zero_of_right _ (show coeff L i = 0 by simpa using (mem_sdiff.mp hi).2)
    · intro i _
      exact mul_comm _ _
  rw [he,h,sum_insert (by simp [hab,hac]),sum_pair hbc,add_assoc]

private theorem three_signed_sum {L : Form 5} {a b c : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : support L = {a,b,c}) (u : Bool) (x : Fin 5 → ℝ) :
    sign u * L x = sign u * coeff L a * x a + sign u * coeff L b * x b +
      sign u * coeff L c * x c := by
  rw [three_sum hab hac hbc h]
  ring

/-- The original three rows are 123,124,135 or 123,124,(3,-4,5),
with indices written from zero in the formulas. -/
theorem triple_forms (P : Chart V 5) (hr : Reduced V) (hs : signSpan V = V)
    (hc : 2 * (accepted V).card = 2 ^ 5)
    (ht : ∀ i ∈ P.pivots, (support (P.form i)).card = 3) :
    ∃ (p q r : Fin m) (f : Equiv.Perm (Fin 5)) (b : Fin 5 → Bool) (u v : Bool),
      let z := fun (x : Fin 5 → ℝ) (i : Fin 5) => sign (b i) * x (f i)
      P.pivots = {p,q,r} ∧
      (∀ x, P.form p x = z x 0 + z x 1 + z x 2) ∧
      (∀ x, sign u * P.form q x = z x 0 + z x 1 + z x 3) ∧
      ((∀ x, sign v * P.form r x = z x 0 + z x 2 + z x 4) ∨
       (∀ x, sign v * P.form r x = z x 2 - z x 3 + z x 4)) := by
  obtain ⟨p,q,r,f,hpiv,hA,hB,hD⟩ := P.triple_supports hr hs hc ht
  have hp : p ∈ P.pivots := by simp [hpiv]
  have hq : q ∈ P.pivots := by simp [hpiv]
  have hpq : p ≠ q := by
    intro he
    have h : f 2 ∈ support (P.form p) := by simp [hA]
    simp [he,hB] at h
  have htern (Q : Chart V 5) := Q.ternary_of_reduced hc.ge hs hr le_rfl
  obtain ⟨a,u,hu,hq'⟩ := Overlap.orient_pair (htern P p) (htern P q) (P.aligned hp q htern)
  have hp' (i) (hi : i ∈ support (P.form p)) : coeff (P.form p) i = sign (a i) :=
    (one_mul _).symm.trans (hu i hi)
  obtain ⟨v,hv⟩ := P.aligned hp r htern
  have hr' (i) (hi : i ∈ support (P.form p)) (hj : i ∈ support (P.form r)) :
      sign v * coeff (P.form r) i = sign (a i) := by
    rw [hv i (mem_support.mp hi) (mem_support.mp hj),← mul_assoc,sign_mul_self,one_mul,hp' i hi]
  have h2 : f 2 ∈ support (P.form r) := by rcases hD with h|h <;> simp [h]
  have h4 : f 4 ∈ support (P.form r) := by rcases hD with h|h <;> simp [h]
  obtain ⟨w,hw⟩ : ∃ w, sign v * coeff (P.form r) (f 4) = sign w := by
    rcases (htern P r (f 4)).resolve_left (mem_support.mp h4) with h|h <;>
      cases v <;> norm_num [h,Bool.exists_bool,sign,FiniteMath.Review.ExpansionGeometry.sign]
  let b : Fin 5 → Bool := fun i => if i = 4 then w else a (f i)
  refine ⟨p,q,r,f,b,u,v,hpiv,?_,?_,?_⟩
  · intro x
    rw [three_sum (by simp) (by simp) (by simp) hA,
      hp' (f 0) (by simp [hA]),hp' (f 1) (by simp [hA]),hp' (f 2) (by simp [hA])]
    rfl
  · intro x
    rw [three_signed_sum (by simp) (by simp) (by simp) hB,
      hq' (f 0) (by simp [hB]),hq' (f 1) (by simp [hB]),hq' (f 3) (by simp [hB])]
    rfl
  · rcases hD with hD|hD
    · left
      intro x
      rw [three_signed_sum (by simp) (by simp) (by simp) hD,
        hr' (f 0) (by simp [hA]) (by simp [hD]),hr' (f 2) (by simp [hA]) h2,hw]
      rfl
    · right
      have h0 : coeff (P.form q) (f 0) = sign u * coeff (P.form p) (f 0) := by
        rw [hp' (f 0) (by simp [hA]),← hq' (f 0) (by simp [hB]),
          ← mul_assoc,sign_mul_self,one_mul]
      have h3 := P.opposite_relative_signs hp hq hpq htern f hA hB hD h0
        (hv (f 2) (mem_support.mp (by simp [hA])) (mem_support.mp h2))
      intro x
      rw [three_signed_sum (by simp) (by simp) (by simp) hD,
        hr' (f 2) (by simp [hA]) h2,h3,hq' (f 3) (by simp [hB]),hw,neg_mul,← sub_eq_add_neg]
      rfl

end FiniteMath.Boundary.Core.Chart
end
