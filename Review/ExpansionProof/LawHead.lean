module

public import Review.ExpansionProof.LawHeadSplit
public import Review.ExpansionProof.TwoSideBridge

@[expose] public section

/-!
# Charging a bounded set of exposed rows

Requiring a support of size greater than `s + H` before deleting the head
leaves a nonzero restriction with support greater than `s`. The target is
enlarged by the span of the exposed rows only. All events in the estimated
tail probability are tested under a fresh product law.
-/

noncomputable section
namespace FiniteMath.Boundary

open Finset FiniteMath.Review
open scoped Classical

variable {m l k H s : ℕ} {ρ δ d c : ℝ}

namespace HeadLaw

theorem support_split (I : Finset (Fin m)) (u : Fin m → ℝ) :
    twoSupport u = twoSupport (u ∘ front I) + twoSupport (u ∘ back I) := by
  simp only [twoSupport, card_filter]
  exact sum_split I (fun i => if u i ≠ 0 then (1 : ℕ) else 0)

theorem support_tail (I : Finset (Fin m)) (hI : I.card ≤ H) (u : Fin m → ℝ)
    (hu : s + H < twoSupport u) : s < twoSupport (u ∘ back I) := by
  have hf : twoSupport (u ∘ front I) ≤ I.card :=
    (card_filter_le _ _).trans_eq (card_univ.trans (Fintype.card_fin _))
  rw [support_split I u] at hu
  omega

theorem support_smul {a : ℝ} (ha : a ≠ 0) (u : Fin m → ℝ) :
    twoSupport (a • u) = twoSupport u := by
  simp [twoSupport, Pi.smul_apply, ha]

theorem unit_scale (u : Fin m → ℝ) (hu : 0 < twoSupport u) :
    ∃ a : ℝ, a ≠ 0 ∧ ∑ i, (a • u) i ^ 2 = 1 := by
  obtain ⟨i, hi⟩ := card_pos.mp hu
  have h : 0 < ∑ j, u j ^ 2 := sum_pos' (fun j _ => sq_nonneg _)
    ⟨i, mem_univ i, sq_pos_of_ne_zero (mem_filter.mp hi).2⟩
  refine ⟨(Real.sqrt (∑ j, u j ^ 2))⁻¹, by positivity, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, inv_pow, Real.sq_sqrt h.le,
    inv_mul_cancel₀ h.ne']

theorem form_smul (a : ℝ) (u : Fin m → ℝ) (x : Word m) :
    form (a • u) x = a * form u x := by
  simp only [form, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem atom_smul {a : ℝ} (ha : a ≠ 0) (u : Fin m → ℝ) (z : ℝ) :
    ExpansionInput.freshAtom ρ δ (a • u) (a * z) = ExpansionInput.freshAtom ρ δ u z := by
  simp only [atom_expect, form_smul, mul_right_inj' ha]

/-- Image of a row coefficient vector, viewed in Euclidean coordinates. -/
def rowMap (x : Sample m l) : (Fin m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin l) where
  toFun u := WithLp.toLp 2 (fun j => form u (x j))
  map_add' u v := by
    ext j
    change form (u + v) (x j) = form u (x j) + form v (x j)
    simp only [form, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' a u := by
    ext j
    exact form_smul a u (x j)

theorem rowMap_split (I : Finset (Fin m)) (x : Sample m l) (u : Fin m → ℝ) :
    rowMap x u = rowMap (subSample (front I) id x) (u ∘ front I) +
      rowMap (subSample (back I) id x) (u ∘ back I) := by
  ext j
  exact form_split I u (x j)

def enlarge (V : Submodule ℝ (EuclideanSpace ℝ (Fin l))) (y : Sample m l) :=
  V ⊔ LinearMap.range (rowMap y)

theorem enlarge_finrank {V : Submodule ℝ (EuclideanSpace ℝ (Fin l))}
    (hV : Module.finrank ℝ V ≤ k) (y : Sample m l) (hm : m ≤ H) :
    Module.finrank ℝ (enlarge V y) ≤ k + H := by
  have hr := LinearMap.finrank_range_le (rowMap y)
  rw [Module.finrank_pi, Fintype.card_fin] at hr
  have := Submodule.finrank_sup_add_finrank_inf_eq V (LinearMap.range (rowMap y))
  unfold enlarge
  omega

theorem tail_mem {V : Submodule ℝ (EuclideanSpace ℝ (Fin l))}
    (I : Finset (Fin m)) (x : Sample m l) (u : Fin m → ℝ) (hu : rowMap x u ∈ V) :
    rowMap (subSample (back I) id x) (u ∘ back I) ∈ enlarge V (subSample (front I) id x) := by
  rw [rowMap_split I x u] at hu
  have h := (enlarge V (subSample (front I) id x)).sub_mem
    (Submodule.mem_sup_left hu)
    (Submodule.mem_sup_right (LinearMap.mem_range_self
      (rowMap (subSample (front I) id x)) (u ∘ front I)))
  simpa only [add_sub_cancel_left] using h

theorem projected_tail (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1 / 2)
    (I : Finset (Fin m)) (hI : I.card ≤ H)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin l))) (x : Sample m l)
    (hx : twoProjected ρ δ d (s + H) V x) :
    twoProjected ρ δ d s (enlarge V (subSample (front I) id x)) (subSample (back I) id x) := by
  obtain ⟨u, _, hs, hu, z, hz⟩ := hx
  have htail := support_tail I hI u hs
  obtain ⟨a, ha, ha'⟩ := unit_scale _ (Nat.zero_le s |>.trans_lt htail)
  obtain ⟨z', hz'⟩ := atom_tail hρ hρ' hδ I u hz
  refine ⟨a • (u ∘ back I), ha', ?_, ?_, a * z', ?_⟩
  · rwa [support_smul ha]
  · change rowMap (subSample (back I) id x) _ ∈ _
    rw [map_smul]
    exact Submodule.smul_mem _ a (tail_mem I x u hu)
  · rwa [atom_smul ha]

end HeadLaw

open HeadLaw

/-- Apply the uniform smaller-dimensional bound after exposing the rows in
`I`. Only their necessary event is charged, with its original probability. -/
theorem two_charge_le (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1 / 2)
    (I : Finset (Fin m)) (hI : I.card ≤ H) (E : Sample m l → Prop)
    (hE : ∀ x y, (∀ j i, i ∈ I → x j i = y j i) → E x → E y)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin l))) (hV : Module.finrank ℝ V ≤ k)
    (hnext : ∀ V' : Submodule ℝ (EuclideanSpace ℝ (Fin l)), Module.finrank ℝ V' ≤ k + H →
      prob ρ (pos ρ δ) (neg ρ δ) (twoProjected (m := m - I.card) ρ δ d s V') ≤ c) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun x => E x ∧ twoProjected ρ δ d (s + H) V x) ≤
      prob ρ (pos ρ δ) (neg ρ δ) E * c :=
  prob_head_le hρ (pos_nonneg hρ' hδ) (neg_nonneg hρ' hδ) (pos_neg_sum _ _) I E _ hE
    (fun y => twoProjected ρ δ d s (enlarge V y))
    (fun y => hnext _ (enlarge_finrank hV y hI))
    (projected_tail hρ hρ' hδ I hI V)

end FiniteMath.Boundary
end
