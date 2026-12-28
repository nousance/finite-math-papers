module

public import Review.BinaryProductProof.FrontParityDegree
public import Review.ProductParityGraphsProof.Determined

@[expose] public section

/-! # The signed table of cliques and stable sets determines the clique numbers

Over the field with two elements the exponent of an entry is a sum of coordinates of the
clique. A sign change of a row is itself such a sum plus a constant. So the spaces of
polynomials of each degree agree. -/

noncomputable section
namespace SignProjection.Front

open Set Module
open scoped Classical
open Parity (K bit idem)

variable {V W X : Type}

/-- The functions of degree at most `k` on the cliques. -/
theorem indicator_degree [Fintype X] (G : SimpleGraph V) (S : Finset V)
    (e : X ≃ {C // C ∈ cliqueSets G S}) (k : ℕ) :
    finrank K (Submodule.span K (Parity.monomial (fun (i : V) (x : X) =>
      if i ∈ (e x).val then (1 : K) else 0) '' {I | I.card ≤ k})) =
      ((cliqueSets G S).filter fun C => C.card ≤ k).card := by
  set z : V → X → K := fun i x => if i ∈ (e x).val then 1 else 0 with hz
  have mono (I : Finset V) (x : X) : Parity.monomial z I x = if I ⊆ (e x).val then 1 else 0 := by
    rw [Parity.monomial, Finset.prod_apply]
    split_ifs with h
    · exact Finset.prod_eq_one fun i hi => if_pos (h hi)
    · obtain ⟨i, hi, hn⟩ := Finset.not_subset.1 h
      exact Finset.prod_eq_zero hi (if_neg hn)
  have zero (I : Finset V) (h : I ∉ cliqueSets G S) : Parity.monomial z I = 0 := by
    funext x
    rw [mono, if_neg]; rfl
    intro sub
    obtain ⟨a, b⟩ := mem_cliqueSets.1 (e x).property
    exact h (mem_cliqueSets.2 ⟨sub.trans a, b.subset (Finset.coe_subset.2 sub)⟩)
  let m : {C // C ∈ cliqueSets G S} → X → K := fun C => Parity.monomial z C.val
  have sep : ∀ x x', (∀ i, z i x = z i x') → x = x' := by
    intro x x' h
    apply e.injective
    apply Subtype.ext
    ext i
    have := h i
    simp only [hz] at this
    by_cases a : i ∈ (e x).val <;> by_cases b : i ∈ (e x').val <;> simp_all
  have top : ⊤ ≤ Submodule.span K (range m) := by
    rw [← Parity.monomial_span (fun i => idem (z i)) sep, Submodule.span_le]
    rintro _ ⟨I, rfl⟩
    by_cases h : I ∈ cliqueSets G S
    · exact Submodule.subset_span ⟨⟨I, h⟩, rfl⟩
    · rw [zero I h]; exact Submodule.zero_mem _
  have ind : LinearIndependent K m := linearIndependent_of_top_le_span_of_card_eq_finrank top (by
    rw [finrank_fintype_fun_eq_card]; exact (Fintype.card_congr e).symm)
  let i : {C // C ∈ (cliqueSets G S).filter fun C => C.card ≤ k} → {C // C ∈ cliqueSets G S} :=
    fun C => ⟨C.val, (Finset.mem_filter.1 C.property).1⟩
  have inj : Function.Injective i := fun A B h => Subtype.ext (congrArg (fun C => C.val) h)
  have eq : Submodule.span K (Parity.monomial z '' {I | I.card ≤ k}) =
      Submodule.span K (range (m ∘ i)) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      by_cases h : I ∈ cliqueSets G S
      · exact Submodule.subset_span ⟨⟨I, Finset.mem_filter.2 ⟨h, hI⟩⟩, rfl⟩
      · rw [zero I h]; exact Submodule.zero_mem _
    · refine Submodule.span_mono ?_
      rintro _ ⟨C, rfl⟩
      exact ⟨C.val, (Finset.mem_filter.1 C.property).2, rfl⟩
  rw [eq, finrank_span_eq_card (ind.comp i inj), Fintype.card_coe]

/-- The numbers of cliques with at most `k` elements determine the polynomial. -/
theorem cliquePoly_of_counts {G : SimpleGraph V} {H : SimpleGraph W} {S : Finset V}
    {T : Finset W} (h : ∀ k, ((cliqueSets G S).filter fun C => C.card ≤ k).card =
      ((cliqueSets H T).filter fun C => C.card ≤ k).card) : cliquePoly G S = cliquePoly H T := by
  have coeff {U : Type} (F : SimpleGraph U) (R : Finset U) (k : ℕ) : (cliquePoly F R).coeff k =
      (((cliqueSets F R).filter fun C => C.card = k).card : ℤ) := by
    rw [cliquePoly, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_X_pow]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext C
    simp [eq_comm]
  have split {U : Type} (F : SimpleGraph U) (R : Finset U) (k : ℕ) :
      ((cliqueSets F R).filter fun C => C.card ≤ k + 1).card =
        ((cliqueSets F R).filter fun C => C.card ≤ k).card +
          ((cliqueSets F R).filter fun C => C.card = k + 1).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext C; simp only [Finset.mem_filter, Finset.mem_union]
      rw [← and_or_left]; exact and_congr_right fun _ => by omega
    · rw [Finset.disjoint_left]; intro C h1 h2
      have := (Finset.mem_filter.1 h1).2
      have := (Finset.mem_filter.1 h2).2
      omega
  ext k
  rw [coeff, coeff]
  cases k with
  | zero => simpa using h 0
  | succ k =>
    have a := split G S k
    have b := split H T k
    have := h k
    have := h (k+1)
    omega

/-- The exponent of a sign. -/
def exponent (x : ℝ) : K := if x = 1 then 0 else 1

theorem exponent_mul {x y : ℝ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    exponent (x * y) = exponent x + exponent y := by
  have two : (1 : K) + 1 = 0 := rfl
  have ne : (-1 : ℝ) ≠ 1 := by norm_num
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [exponent, ne, two]

theorem inter_le {G : SimpleGraph V} {S C D : Finset V} (hC : C ∈ cliqueSets G S)
    (hD : D ∈ cliqueSets Gᶜ S) : (C ∩ D).card ≤ 1 := by
  refine Finset.card_le_one.2 fun i hi j hj => ?_
  obtain ⟨ic, id⟩ := Finset.mem_inter.1 hi
  obtain ⟨jc, jd⟩ := Finset.mem_inter.1 hj
  by_contra ne
  exact ((mem_cliqueSets.1 hD).2 id jd ne).2 ((mem_cliqueSets.1 hC).2 ic jc ne)

theorem exponent_entry {n : ℕ} (h : n ≤ 1) : exponent (1 - 2 * (n : ℝ)) = (n : K) := by
  interval_cases n
  · simp [exponent]
  · norm_num [exponent]

theorem entry_sign {n : ℕ} (h : n ≤ 1) : (1 - 2 * (n : ℝ)) = 1 ∨ (1 - 2 * (n : ℝ)) = -1 := by
  interval_cases n
  · simp
  · norm_num

/-- Sign changes of the rows stay in the span. -/
theorem absorb {T : Type} {N N' : X → T → K} {ρ : X → K} {γ : T → K} {U : Submodule K (X → K)}
    (h : ∀ x t, N x t = ρ x + γ t + N' x t) {o : T} (zero : ∀ x, N x o = 0)
    (one : (1 : X → K) ∈ U) (mem : ∀ t, (fun x => N' x t) ∈ U) (t : T) : (fun x => N x t) ∈ U := by
  have hρ : ρ ∈ U := by
    have e : ρ = -(γ o • (1 : X → K)) - fun x => N' x o := by
      funext x
      have := h x o
      rw [zero] at this
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      linear_combination -this
    rw [e]
    exact U.sub_mem (U.neg_mem (U.smul_mem _ one)) (mem o)
  have e : (fun x => N x t) = ρ + γ t • (1 : X → K) + fun x => N' x t := by
    funext x
    rw [h x t]
    simp
  rw [e]
  exact U.add_mem (U.add_mem hρ (U.smul_mem _ one)) (mem t)

/-- Tables that agree up to permutations and signs of the rows and columns have the same
clique numbers. -/
theorem signed_same {G : SimpleGraph V} {H : SimpleGraph W} {S : Finset V} {T : Finset W}
    (e : {C // C ∈ cliqueSets G S} ≃ {C // C ∈ cliqueSets H T})
    (f : {C // C ∈ cliqueSets Gᶜ S} ≃ {C // C ∈ cliqueSets Hᶜ T})
    {r : {C // C ∈ cliqueSets G S} → ℝ} {c : {C // C ∈ cliqueSets Gᶜ S} → ℝ}
    (hr : ∀ C, r C = 1 ∨ r C = -1) (hc : ∀ D, c D = 1 ∨ c D = -1)
    (h : ∀ C D, 1 - 2 * ((C.val ∩ D.val).card : ℝ) =
      r C * c D * (1 - 2 * (((e C).val ∩ (f D).val).card : ℝ))) :
    cliquePoly G S = cliquePoly H T := by
  refine cliquePoly_of_counts fun k => ?_
  let X := {C // C ∈ cliqueSets G S}
  let p : V → X → K := fun i x => if i ∈ x.val then 1 else 0
  let q : W → X → K := fun i x => if i ∈ (e x).val then 1 else 0
  rw [← indicator_degree G S (Equiv.refl X) k, ← indicator_degree H T e k]
  change finrank K (Submodule.span K (Parity.monomial p '' _)) =
    finrank K (Submodule.span K (Parity.monomial q '' _))
  rw [Parity.power_span (fun i => idem (p i)), Parity.power_span (fun i => idem (q i))]
  suffices same : Submodule.span K (insert 1 (range p)) = Submodule.span K (insert 1 (range q)) by
    rw [same]
  -- entries as sums of coordinates
  have sum {U : Type} (R D : Finset U) : ((R ∩ D).card : K) = ∑ i ∈ D, if i ∈ R then 1 else 0 := by
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.inter_comm]
  have rel (C : X) (D : {C // C ∈ cliqueSets Gᶜ S}) : ((C.val ∩ D.val).card : K) =
      exponent (r C) + exponent (c D) + (((e C).val ∩ (f D).val).card : K) := by
    have a := inter_le C.property D.property
    have b := inter_le (e C).property (f D).property
    rw [← exponent_entry a, ← exponent_entry b, h, exponent_mul _ (entry_sign b),
      exponent_mul (hr C) (hc D)]
    rcases hr C with x | x <;> rcases hc D with y | y <;> norm_num [x, y]
  have empty {U : Type} (F : SimpleGraph U) (R : Finset U) : ∅ ∈ cliqueSets F R :=
    mem_cliqueSets.2 ⟨Finset.empty_subset _, by simp⟩
  have single {U : Type} (F : SimpleGraph U) {R : Finset U} {i : U} (hi : i ∈ R) :
      {i} ∈ cliqueSets F R := mem_cliqueSets.2 ⟨Finset.singleton_subset_iff.2 hi, by simp⟩
  have onep : (1 : X → K) ∈ Submodule.span K (insert 1 (range p)) :=
    Submodule.subset_span (Or.inl rfl)
  have oneq : (1 : X → K) ∈ Submodule.span K (insert 1 (range q)) :=
    Submodule.subset_span (Or.inl rfl)
  have memp (D : Finset V) : (fun C : X => ((C.val ∩ D).card : K)) ∈
      Submodule.span K (insert 1 (range p)) := by
    have : (fun C : X => ((C.val ∩ D).card : K)) = ∑ i ∈ D, p i := by
      funext C; rw [sum, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  have memq (D : Finset W) : (fun C : X => (((e C).val ∩ D).card : K)) ∈
      Submodule.span K (insert 1 (range q)) := by
    have : (fun C : X => (((e C).val ∩ D).card : K)) = ∑ i ∈ D, q i := by
      funext C; rw [sum, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  have char (a b : K) : a = b + a + b := by
    have : b + b = 0 := by rw [← two_mul, show (2 : K) = 0 from rfl, zero_mul]
    linear_combination -this
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact oneq
    by_cases hi : i ∈ S
    · have := absorb (N := fun (C : X) D => ((C.val ∩ (D : {C // C ∈ cliqueSets Gᶜ S}).val).card : K))
        rel (o := ⟨∅, empty _ _⟩) (by simp) oneq (fun D => memq _) ⟨{i}, single _ hi⟩
      have e' : (fun C : X => ((C.val ∩ {i}).card : K)) = p i := by
        funext C; exact (sum _ _).trans (Finset.sum_singleton _ _)
      rw [← e']; exact this
    · have : p i = 0 := by
        funext C
        have : i ∉ C.val := fun h => hi ((mem_cliqueSets.1 C.property).1 h)
        simp [p, this]
      rw [this]; exact Submodule.zero_mem _
  · refine Submodule.span_le.2 ?_
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact onep
    by_cases hi : i ∈ T
    · have rel' (C : X) (D : {C // C ∈ cliqueSets Hᶜ T}) : (((e C).val ∩ D.val).card : K) =
          exponent (r C) + exponent (c (f.symm D)) + ((C.val ∩ (f.symm D).val).card : K) := by
        have := rel C (f.symm D)
        rw [f.apply_symm_apply] at this
        rw [this]
        linear_combination (char (((e C).val ∩ D.val).card : K)
          (exponent (r C) + exponent (c (f.symm D))))
      have := absorb (N := fun (C : X) D => (((e C).val ∩ (D : {C // C ∈ cliqueSets Hᶜ T}).val).card : K))
        rel' (o := ⟨∅, empty _ _⟩) (by simp) onep (fun D => memp _) ⟨{i}, single _ hi⟩
      have e' : (fun C : X => (((e C).val ∩ {i}).card : K)) = q i := by
        funext C; exact (sum _ _).trans (Finset.sum_singleton _ _)
      rw [← e']; exact this
    · have : q i = 0 := by
        funext C
        have : i ∉ (e C).val := fun h => hi ((mem_cliqueSets.1 (e C).property).1 h)
        simp [q, this]
      rw [this]; exact Submodule.zero_mem _

end SignProjection.Front
