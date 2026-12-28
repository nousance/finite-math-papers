module

public import Review.ExpansionProof.SixLabelCube

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth

open Module Finset Function Core
open scoped Classical

variable {m : ℕ}

namespace FourCube

/-!
# Exactly four antipodal sign pairs

Prescribing sign values on a complete parity class gives sixteen independent
choices. Eight are signed coordinates. The other eight are half the opposite
vertices, which all fail on every opposite column. Missing columns in both
parities give an extra sign-valued linear combination instead.
-/

abbrev Choice := Index × Bool

def UnitSign (a : ℝ) := ∃ b, a = sign b

def axis (q : Choice) : Coeff := Pi.single q.1 (sign q.2)

def half (b : Bool) (q : Choice) : Coeff := (sign q.2 / 2) • vertex (!b, q.1)

theorem dot_axis (q : Choice) (x : Coeff) : dot (axis q) x = sign q.2 * x q.1 := by
  simp [dot, axis, Pi.single_apply]

theorem axis_pass (q : Choice) (p : Ray) : UnitSign (dot (axis q) (vertex p)) := by
  rw [dot_axis]
  exact ⟨twist q.2 (pattern p q.1), (sign_twist ..).symm⟩

theorem axis_injective : Injective axis := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have ht := congrFun h i
  by_cases he : i = j
  · subst j
    simp [axis] at ht
    rw [FiniteMath.Review.ExpansionGeometry.sign_injective ht]
  · simp [axis, he] at ht

theorem half_pass (b : Bool) (q : Choice) (i : Index) :
    UnitSign (dot (half b q) (vertex (b,i))) := by
  rw [half, dot_smul, dot_comm]
  rcases cross b i q.1 with hc|hc
  · exact ⟨q.2, by rw [hc]; ring⟩
  · exact ⟨twist q.2 false, by rw [hc, sign_twist, show sign false = -1 from rfl]; ring⟩

theorem half_fail (b : Bool) (q : Choice) (i : Index) :
    ¬ UnitSign (dot (half b q) (vertex (!b,i))) := by
  rintro ⟨u,hu⟩
  rw [half, dot_smul, same] at hu
  split at hu <;> rcases sign_cases q.2 with hs|hs <;>
    rcases sign_cases u with ht|ht <;> norm_num [hs,ht] at hu

theorem half_injective (b : Bool) : Injective (half b) := by
  rintro ⟨i,a⟩ ⟨j,c⟩ h
  have ht := congrArg (fun x => dot x (vertex (!b,i))) h
  simp only [half, dot_smul, same, ↓reduceIte] at ht
  by_cases he : j = i
  · subst j
    rw [ite_eq_left rfl] at ht
    have hh := FiniteMath.Review.ExpansionGeometry.sign_injective
      (show sign a = sign c by linarith)
    rw [hh]
  · rw [ite_eq_right he] at ht
    exact (sign_ne_zero a (by linarith)).elim

def candidate (b : Bool) : Choice ⊕ Choice → Coeff := Sum.elim axis (half b)

theorem candidate_pass (b : Bool) (q : Choice ⊕ Choice) (i : Index) :
    UnitSign (dot (candidate b q) (vertex (b,i))) := by
  cases q with
  | inl q => exact axis_pass q _
  | inr q => exact half_pass b q i

theorem axis_ne_half (b : Bool) (p q : Choice) : axis p ≠ half b q := by
  intro he
  have h := axis_pass p (!b, 0)
  rw [he] at h
  exact half_fail b q 0 h

theorem candidate_injective (b : Bool) : Injective (candidate b) := by
  rintro (a|a) (c|c) h
  · exact congrArg Sum.inl (axis_injective h)
  · exact (axis_ne_half b a c h).elim
  · exact (axis_ne_half b c a h.symm).elim
  · exact congrArg Sum.inr (half_injective b h)

/-- All sixteen patterns on one parity class are accounted for. -/
theorem exists_candidate (b : Bool) {x : Coeff}
    (h : ∀ j, UnitSign (dot x (vertex (b,j)))) :
    ∃ p, x = candidate b p := by
  choose w hw using (fun q i => show ∃ c, dot (candidate b q) (vertex (b,i)) = sign c from
    candidate_pass b q i)
  have hb : Bijective w := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by simp [Choice, Index]⟩
    intro p q he
    apply candidate_injective b
    exact determined b fun j => by rw [hw, hw, he]
  unfold UnitSign at h
  choose y hy using h
  obtain ⟨p,rfl⟩ := hb.surjective y
  exact ⟨p, determined b fun j => by rw [hy, hw]⟩

def Good (s : Finset Ray) : Prop :=
  ∃ b : Bool, (∀ i, (b,i) ∈ s) ∧ ∃ j, (!b,j) ∈ s

def OnlyAxes (s : Finset Ray) : Prop :=
  ∀ x, (∀ p ∈ s, UnitSign (dot x (vertex p))) → ∃ q, x = axis q

theorem Good.onlyAxes {s : Finset Ray} (h : Good s) : OnlyAxes s := by
  obtain ⟨b,hb,i,hi⟩ := h
  intro x hx
  obtain ⟨q|q, rfl⟩ := exists_candidate b (fun j => hx _ (hb j))
  · exact ⟨q,rfl⟩
  · exact (half_fail b q i (hx _ hi)).elim

/-- Choose the orientation making the two omitted columns agree in
their cross inner product. -/
theorem align (i j : Index) :
    ∃ c, dot (half false (j,c)) (vertex (false,i)) = 1 := by
  rcases cross false i j with hc|hc
  · refine ⟨true, ?_⟩
    rw [half, dot_smul, dot_comm, hc]
    norm_num [sign, FiniteMath.Review.ExpansionGeometry.sign]
  · refine ⟨false, ?_⟩
    rw [half, dot_smul, dot_comm, hc]
    norm_num [sign, FiniteMath.Review.ExpansionGeometry.sign]

theorem OnlyAxes.complete {s : Finset Ray} (h : OnlyAxes s) :
    ∃ b : Bool, ∀ i, (b,i) ∈ s := by
  by_contra! hn
  obtain ⟨i,hi⟩ := hn false
  obtain ⟨j,hj⟩ := hn true
  obtain ⟨c,hc⟩ := align i j
  let x := half true (i,true) + half false (j,c)
  have hx (p : Ray) (hp : p ∈ s) : UnitSign (dot x (vertex p)) := by
    rw [show x = _ from rfl, dot_add]
    rcases p with ⟨_|_, k⟩
    · have hik : i ≠ k := by intro he; exact hi (he.symm ▸ hp)
      have hz : dot (half true (i,true)) (vertex (false,k)) = 0 := by
        rw [half, dot_smul, Bool.not_true, same, ite_eq_right hik, mul_zero]
      rw [hz, zero_add]
      exact half_pass false _ _
    · have hjk : j ≠ k := by intro he; exact hj (he.symm ▸ hp)
      have hz : dot (half false (j,c)) (vertex (true,k)) = 0 := by
        rw [half, dot_smul, Bool.not_false, same, ite_eq_right hjk, mul_zero]
      rw [hz, add_zero]
      exact half_pass true _ _
  obtain ⟨q,hq⟩ := h _ hx
  have ha := axis_pass q (false,i)
  rw [← hq, show x = _ from rfl, dot_add, hc] at ha
  obtain ⟨u,hu⟩ := ha
  rw [half, dot_smul, Bool.not_true, same, ite_eq_left rfl, show sign true = 1 from rfl] at hu
  rcases sign_cases u with ht|ht <;> linarith

theorem OnlyAxes.good {s : Finset Ray} (h : OnlyAxes s) : Good s := by
  obtain ⟨b,hb⟩ := h.complete
  refine ⟨b,hb,?_⟩
  by_contra! hn
  have hx (p : Ray) (hp : p ∈ s) :
      UnitSign (dot (half b (0,true)) (vertex p)) := by
    rcases p with ⟨a,i⟩
    have he : a = b := by
      by_contra ha
      have : a = !b := by cases a <;> cases b <;> simp_all
      exact hn i (this ▸ hp)
    subst a
    exact half_pass ..
  obtain ⟨q,hq⟩ := h _ hx
  exact axis_ne_half b q _ hq.symm

/-- Removing one coordinate still leaves a spanning set of columns.
This also handles repetitions of the removed column. -/
theorem Good.erase_spans {s : Finset Ray} (h : Good s) (q : Ray) {x : Coeff}
    (hz : ∀ p ∈ s, p ≠ q → dot x (vertex p) = 0) : x = 0 := by
  obtain ⟨b,hb,j,hj⟩ := h
  rcases q with ⟨a,i⟩
  by_cases hab : a = b
  · subst a
    let c := dot x (vertex (b,i)) / 4
    have he : x = c • vertex (b,i) := by
      apply determined b
      intro k
      rw [dot_smul, same]
      by_cases hk : i = k
      · subst k
        rw [ite_eq_left rfl]
        unfold c
        ring
      rw [ite_eq_right hk, mul_zero]
      exact hz _ (hb k) (by simp [Ne.symm hk])
    have hj' := hz _ hj (by cases b <;> simp)
    rw [he, dot_smul] at hj'
    have hc : c = 0 := by
      rcases cross b i j with ht|ht <;> rw [ht] at hj' <;> linarith
    rw [he, hc, zero_smul]
  · apply determined b
    intro k
    rw [hz _ (hb k) (by simp [Ne.symm hab])]
    simp [dot]

end FourCube

end FiniteMath.Boundary.Expansion.Sixth
end
