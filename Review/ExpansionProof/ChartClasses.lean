module

public import Review.ExpansionProof.ChartExchange
public import Review.ExpansionProof.ClassDefs

@[expose] public section

/-!
# From ternary charts to signed classes

The equations obtained by subtracting the graph outputs from the
corresponding ambient coordinates give independent axes at the pivots.
A common sign aligns the two equations on all their shared inputs.
Activity excludes a zero column. The remaining three directions are
the two axes and the common diagonal.
-/

noncomputable section
namespace FiniteMath.Boundary

open Module Finset Function
open scoped Classical

variable {s k : ℕ}

namespace Core.Chart

variable {V : Space s} (P : Chart V k) {p q i : Fin s}

/-- The normalized ambient equation corresponding to the output `p`. -/
def equation (p : Fin s) : Form s :=
  LinearMap.proj p - (P.form p).comp (LinearMap.funLeft ℝ ℝ P.idx)

theorem equation_apply (p : Fin s) (x : Fin s → ℝ) :
    P.equation p x = x p - P.form p (x ∘ P.idx) := rfl

theorem coeff_equation_pivot (p : Fin s) (hi : i ∈ P.pivots) :
    coeff (P.equation p) i = if p = i then 1 else 0 := by
  have h : Pi.single i (1 : ℝ) ∘ P.idx = 0 := by
    funext j
    exact Pi.single_eq_of_ne (P.mem_pivots.mp hi j) _
  rw [coeff,P.equation_apply,h,map_zero,sub_zero,Pi.single_apply]

theorem coeff_equation_free (hp : p ∈ P.pivots) (j : Fin k) :
    coeff (P.equation p) (P.idx j) = -coeff (P.form p) j := by
  have h : Pi.single (P.idx j) (1 : ℝ) ∘ P.idx = Pi.single j 1 := by
    funext l
    simp only [comp_apply,Pi.single_apply,P.idx.injective.eq_iff]
  rw [coeff,P.equation_apply,h,Pi.single_eq_of_ne (P.mem_pivots.mp hp j).symm,zero_sub]
  rfl

theorem ternary_equation (hp : p ∈ P.pivots) (ht : ∀ j, ternary (coeff (P.form p) j))
    (i : Fin s) : ternary (coeff (P.equation p) i) := by
  by_cases hi : i ∈ P.pivots
  · rw [P.coeff_equation_pivot p hi]
    split <;> simp [ternary]
  rw [P.mem_pivots] at hi
  push Not at hi
  obtain ⟨j,rfl⟩ := hi
  rw [P.coeff_equation_free hp]
  rcases ht j with h|h|h <;> simp [ternary,h]

theorem aligned_equations (hp : p ∈ P.pivots) (hq : q ∈ P.pivots) (hpq : p ≠ q)
    (ht : ∀ (Q : Chart V k) i j, ternary (coeff (Q.form i) j)) :
    ∃ e : Bool, ∀ i, coeff (P.equation p) i ≠ 0 → coeff (P.equation q) i ≠ 0 →
      coeff (P.equation q) i = sign e * coeff (P.equation p) i := by
  obtain ⟨e,he⟩ := P.aligned hp q ht
  refine ⟨e,?_⟩
  intro i hi hj
  by_cases h : i ∈ P.pivots
  · rw [P.coeff_equation_pivot p h] at hi
    rw [P.coeff_equation_pivot q h] at hj
    by_cases hpi : p = i
    · subst i
      simp [hpq.symm] at hj
    · simp [hpi] at hi
  rw [P.mem_pivots] at h
  push Not at h
  obtain ⟨j,rfl⟩ := h
  rw [P.coeff_equation_free hp] at hi
  rw [P.coeff_equation_free hq] at hj
  rw [P.coeff_equation_free hp,P.coeff_equation_free hq,
    he j (neg_ne_zero.mp hi) (neg_ne_zero.mp hj),mul_neg]

/-- Real membership, with no restriction on the alphabet of `x`. -/
theorem mem_equations (h : P.pivots = {p,q}) (x : Fin s → ℝ) :
    x ∈ V ↔ P.equation p x = 0 ∧ P.equation q x = 0 := by
  constructor
  · intro hx
    have hr : x ∘ P.idx = P.read ⟨x,hx⟩ := funext fun j => (P.read_apply ⟨x,hx⟩ j).symm
    have he (i) : P.equation i x = 0 := by
      rw [P.equation_apply,hr,P.form_apply,LinearEquiv.symm_apply_apply,sub_self]
    exact ⟨he p,he q⟩
  · rintro ⟨hp,hq⟩
    have he : x = (P.read.symm (x ∘ P.idx)).val := by
      funext i
      change x i = P.form i (x ∘ P.idx)
      by_cases hi : i ∈ P.pivots
      · simp only [h,mem_insert,mem_singleton] at hi
        rcases hi with rfl|rfl
        · exact sub_eq_zero.mp hp
        · exact sub_eq_zero.mp hq
      rw [P.mem_pivots] at hi
      push Not at hi
      obtain ⟨j,rfl⟩ := hi
      rw [P.form_idx]
      rfl
    exact he.symm ▸ (P.read.symm (x ∘ P.idx)).property

end Core.Chart

namespace Classes

open Core Expansion

variable {V : Space s}

private def label (x y : ℝ) : Fin 3 := if x = 0 then 1 else if y = 0 then 0 else 2

private def contribution (j t : Fin 3) (b : Bool) : ℝ :=
  (if t = j then sign b else 0) - (if t = 2 then sign b else 0)

/-- Axes encode the first two blocks. A diagonal coefficient is negated,
since the third sum occurs on the other side of each equation. -/
private theorem orient (x y : ℝ) (hx : ternary x) (hy : ternary y)
    (hne : x = 0 → y ≠ 0) (he : x ≠ 0 → y ≠ 0 → y = x) :
    ∃ b : Bool, x = contribution 0 (label x y) b ∧ y = contribution 1 (label x y) b := by
  by_cases hx' : x = 0
  · rcases hy.resolve_left (hne hx') with h|h <;>
      norm_num [hx',h,label,contribution,Bool.exists_bool,sign,FiniteMath.Review.ExpansionGeometry.sign]
  by_cases hy' : y = 0
  · rcases hx.resolve_left hx' with h|h <;>
      norm_num [hy',h,label,contribution,Bool.exists_bool,sign,FiniteMath.Review.ExpansionGeometry.sign]
  rw [he hx' hy']
  rcases hx.resolve_left hx' with h|h <;>
    norm_num [h,label,contribution,Bool.exists_bool,sign,FiniteMath.Review.ExpansionGeometry.sign]

private theorem form_eq_total_sub (f : Fin s → Fin 3) (b : Fin s → Bool) (j : Fin 3)
    (r : Form s) (hr : ∀ i, coeff r i = contribution j (f i) (b i)) (x : Fin s → ℝ) :
    r x = total f b j x - total f b 2 x := by
  rw [form_sum,total,total,block,block,sum_filter,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  change x i * coeff r i = _
  rw [hr i,contribution,mul_sub]
  simp only [mul_comm (x i),ite_mul,zero_mul]

/-- Every fully active codimension-two space with ternary coefficients in
every chart has a presentation by two or three signed classes. -/
theorem coverage_of_ternary (P : Chart V k) (hd : k + 2 = s) (ha : active V = univ)
    (ht : ∀ (Q : Chart V k) i j, ternary (coeff (Q.form i) j)) :
    ∃ f b, present f ∧ plane f b = V := by
  obtain ⟨p,q,hpq,h⟩ := card_eq_two.mp (show P.pivots.card = 2 by rw [P.card_pivots]; omega)
  have hp : p ∈ P.pivots := by simp [h]
  have hq : q ∈ P.pivots := by simp [h]
  obtain ⟨e,he⟩ := P.aligned_equations hp hq hpq ht
  let r := P.equation p
  let u := sign e • P.equation q
  have hu (i) : coeff u i = sign e * coeff (P.equation q) i := rfl
  have hmem (x : Fin s → ℝ) : x ∈ V ↔ r x = 0 ∧ u x = 0 := by
    rw [P.mem_equations h]
    change _ ↔ P.equation p x = 0 ∧ sign e * P.equation q x = 0
    simp
  let f := fun i => label (coeff r i) (coeff u i)
  have horient (i) : ∃ b, coeff r i = contribution 0 (f i) b ∧
      coeff u i = contribution 1 (f i) b := by
    apply orient _ _ (P.ternary_equation hp (ht P p) i)
    · rw [hu]
      rcases sign_cases e with h'|h' <;>
        rcases P.ternary_equation hq (ht P q) i with g|g|g <;> simp [ternary,h',g]
    · intro hr hu'
      exact mem_active.mp (show i ∈ active V by simp [ha]) ((hmem _).mpr ⟨hr,hu'⟩)
    · intro hr hu'
      rw [hu] at hu' ⊢
      rw [he i hr (right_ne_zero_of_mul hu'),← mul_assoc,sign_mul_self,one_mul]
  choose b hb using horient
  refine ⟨f,b,?_,?_⟩
  · refine ⟨⟨p,mem_block.mpr ?_⟩,⟨q,mem_block.mpr ?_⟩⟩
    · simp [f,label,r,hu,P.coeff_equation_pivot _ hp,hpq.symm]
    · simp [f,label,r,P.coeff_equation_pivot _ hq,hpq]
  · ext x
    rw [mem_plane,hmem,form_eq_total_sub f b 0 r (fun i => (hb i).1),
      form_eq_total_sub f b 1 u (fun i => (hb i).2),sub_eq_zero,sub_eq_zero]

end Classes
end FiniteMath.Boundary
end
