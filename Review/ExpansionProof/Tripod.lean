module

public import Review.ExpansionProof.TripodFamily
public import Review.ExpansionProof.ReducedExchange

@[expose] public section

/-!
# Recharting a system consisting entirely of triples

If all triples share two inputs, those inputs can cancel simultaneously
in every row. The half of the cube on which this happens would exhaust
the successful set, leaving all other inputs inessential. Therefore a
pair of outputs shares exactly one input. Exchanging on that input
produces a five-term form in a new chart of the same real space.
-/

noncomputable section
namespace FiniteMath.Boundary.Core.Chart

open Module Finset Function
open scoped Classical

variable {m k : ℕ} {V : Space m} {a b : Fin k}

private theorem valid_of_cancel {f : Form k} (ht : ∀ j, ternary (coeff f j))
    (hf : (support f).card = 3) (hab : a ≠ b) (ha : a ∈ support f) (hb : b ∈ support f)
    {x : Fin k → Bool} (h : sign (x a) * coeff f a + sign (x b) * coeff f b = 0) :
    x ∈ valid f := by
  have hb' : b ∈ (support f).erase a := mem_erase.mpr ⟨hab.symm,hb⟩
  obtain ⟨c,hc⟩ := card_eq_one.mp (show (((support f).erase a).erase b).card = 1 by
    rw [card_erase_of_mem hb',card_erase_of_mem ha,hf])
  have hc' : c ∈ support f := by
    have hmem : c ∈ ((support f).erase a).erase b := by simp [hc]
    exact (mem_erase.mp (mem_erase.mp hmem).2).2
  have he : f (signs x) = ∑ j ∈ support f, sign (x j) * coeff f j := by
    rw [form_sum]
    symm
    apply sum_subset (subset_univ _)
    intro j _ hj
    exact mul_eq_zero_of_right _ (show coeff f j = 0 by simpa using hj)
  rw [mem_valid,he,← add_sum_erase _ _ ha,← add_sum_erase _ _ hb',hc,sum_singleton,
    ← add_assoc,h,zero_add]
  rcases (ht c).resolve_left (mem_support.mp hc') with h'|h'
  · exact ⟨x c,by rw [h',mul_one]⟩
  · exact ⟨!(x c),by cases x c <;>
      norm_num [h',sign,FiniteMath.Review.ExpansionGeometry.sign]⟩

private theorem cancellation_cover {u v : ℝ} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1)
    (hab : a ≠ b) (x : Fin k → Bool) :
    sign (x a) * u + sign (x b) * v = 0 ∨
    sign (flipAt a x a) * u + sign (flipAt a x b) * v = 0 := by
  have hneg : sign (flipAt a x a) = -sign (x a) := by
    simp only [flipAt,FiniteMath.Review.ExpansionGeometry.switchAt,ite_true]
    cases x a <;> norm_num [sign,FiniteMath.Review.ExpansionGeometry.sign]
  have he : flipAt a x b = x b := by
    simp [flipAt,FiniteMath.Review.ExpansionGeometry.switchAt,hab.symm]
  rw [hneg,he]
  rcases hu with h|h <;> rcases hv with g|g <;> rcases sign_cases (x a) with i|i <;>
    rcases sign_cases (x b) with j|j <;> norm_num [h,g,i,j]

variable (P : Chart V k) (hr : Reduced V) (hs : signSpan V = V)
  (hc : 2 * (accepted V).card = 2 ^ k) (hk : 5 ≤ k)
  (ht : ∀ i ∈ P.pivots, (support (P.form i)).card = 3)

include hr hs hc hk ht in
private theorem no_common_pair (hab : a ≠ b)
    (hpair : ∀ i ∈ P.pivots, a ∈ support (P.form i) ∧ b ∈ support (P.form i)) : False := by
  obtain ⟨p,hp⟩ := P.pivots_nonempty hr hk
  obtain ⟨ha,hb⟩ := hpair p hp
  have htern (Q : Chart V k) := Q.ternary_of_reduced hc.ge hs hr hk
  let S := univ.filter fun x : Fin k → Bool =>
    sign (x a) * coeff (P.form p) a + sign (x b) * coeff (P.form p) b = 0
  have hsub : S ⊆ P.inputs := by
    intro x hx
    rw [← P.subsystem_pivots,P.mem_subsystem]
    intro i hi
    obtain ⟨ha',hb'⟩ := hpair i hi
    obtain ⟨e,he⟩ := P.aligned hp i htern
    apply valid_of_cancel (htern P i) (ht i hi) hab ha' hb'
    rw [he a (mem_support.mp ha) (mem_support.mp ha'),he b (mem_support.mp hb) (mem_support.mp hb'),
      mul_left_comm _ (sign e),mul_left_comm (sign (x b)) (sign e),← mul_add,
      (mem_filter.mp hx).2,mul_zero]
  have hcover : univ ⊆ S ∪ S.image (flipAt a) := by
    intro x _
    rcases cancellation_cover ((htern P p a).resolve_left (mem_support.mp ha))
      ((htern P p b).resolve_left (mem_support.mp hb)) hab x with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact mem_union_right _ (mem_image.mpr
        ⟨flipAt a x,mem_filter.mpr ⟨mem_univ _,h⟩,flip_flip _ _⟩)
  have hfull : S = P.inputs := by
    have h := (card_le_card hcover).trans ((card_union_le ..).trans
      (Nat.add_le_add_left card_image_le _))
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at h
    apply eq_of_subset_of_card_le hsub
    rw [P.card_inputs]
    omega
  obtain ⟨j,hj⟩ : ∃ j : Fin k, j ∉ ({a,b} : Finset (Fin k)) := by
    by_contra! h
    have hc' := congrArg Finset.card (eq_univ_of_forall h)
    simp [hab] at hc'
    omega
  simp only [mem_insert,mem_singleton,not_or] at hj
  obtain ⟨x,hx,hx'⟩ := P.essential hr hs hc j
  apply hx'
  rw [← hfull] at hx ⊢
  simpa only [S,mem_filter,flipAt,FiniteMath.Review.ExpansionGeometry.switchAt,
    Ne.symm hj.1,Ne.symm hj.2,ite_false,mem_univ] using hx

include hr hs hc hk ht in
theorem exists_single_intersection :
    ∃ p ∈ P.pivots, ∃ q ∈ P.pivots, (support (P.form p) ∩ support (P.form q)).card = 1 := by
  by_contra! hn
  obtain ⟨a,b,hab,hpair⟩ := P.common_of_no_single hr hc hk ht hn
  exact P.no_common_pair hr hs hc hk ht hab hpair

include hr hs hc hk ht in
/-- Even an all-triple presentation has a chart with a five-term output. -/
theorem exists_five_of_triples :
    ∃ (Q : Chart V k) (i : Fin m), i ∈ Q.pivots ∧ (support (Q.form i)).card = 5 := by
  obtain ⟨p,hp,q,hq,hover⟩ := P.exists_single_intersection hr hs hc hk ht
  have hpq : p ≠ q := by
    rintro rfl
    simp [ht p hp] at hover
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (support (P.form p) ∩ support (P.form q)).card by omega)
  obtain ⟨hjp,hjq⟩ := mem_inter.mp hj
  obtain ⟨Q,-,-,hq',-,-,h⟩ := P.support_exchange hr hs hc hk hp hq hpq hjp hjq
  rw [ht p hp,ht q hq,hover] at h
  exact ⟨Q,q,hq',by omega⟩

end FiniteMath.Boundary.Core.Chart
end
