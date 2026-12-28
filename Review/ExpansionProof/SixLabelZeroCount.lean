module

public import Review.ExpansionProof.SixLabelZeroTest

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth

open Module Finset Function Core
open scoped Classical

variable {m : ℕ}

namespace FourCube

/-!
# Exact number of one-zero words at the sole opposite column

On a complete class the sixteen possible sign-valued forms consist of
eight axes and eight half vertices. Of these, precisely the six oriented
half vertices perpendicular to the exceptional column vanish on it.
The ignored bit at that column doubles the count.
-/

theorem half_zero_iff (b : Bool) (q : Choice) (k : Index) :
    dot (half b q) (vertex (!b,k)) = 0 ↔ q.1 ≠ k := by
  rw [half, dot_smul, same]
  by_cases he : q.1 = k
  · rw [ite_eq_left he]
    simp [he]
  · rw [ite_eq_right he]
    simp [he]

theorem signs_bit {a : ℝ} (ha : UnitSign a) : sign (decide (a = 1)) = a := by
  rcases ha.cases with he|he <;> norm_num [he,sign,FiniteMath.Review.ExpansionGeometry.sign]

def halfWord (A : Rows m) (b : Bool) (i : Fin m) (z : Choice × Bool) : Fin m → Bool :=
  update (fun j => decide (synth A (half b z.1) j = 1)) i z.2

theorem halfWord_eq {A : Rows m} {b : Bool} {i : Fin m}
    (hi : SoleOpposite A b i) {z : Choice × Bool} (h : z.1.1 ≠ (ray A i).2) :
    update (signs (halfWord A b i z)) i 0 = synth A (half b z.1) := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [update_self, synth_apply]
    change 0 = _ * dot _ (vertex (ray A i))
    rw [ray_eq hi.1, (half_zero_iff b z.1 _).mpr h, mul_zero]
  · rw [update_of_ne hj]
    unfold signs halfWord
    rw [comp_apply, update_of_ne hj]
    apply signs_bit
    rw [test_at_label, ray_eq (hi.2 j hj)]
    exact half_pass b _ _

theorem halfWord_inj {A : Rows m} {b : Bool} {i : Fin m}
    (hg : Good (rays A)) (hi : SoleOpposite A b i)
    {z z' : Choice × Bool} (h : z.1.1 ≠ (ray A i).2) (h' : z'.1.1 ≠ (ray A i).2)
    (he : halfWord A b i z = halfWord A b i z') : z = z' := by
  apply Prod.ext
  · apply half_injective b
    apply synth_injective hg
    rw [← halfWord_eq hi h, ← halfWord_eq hi h', he]
  · simpa [halfWord] using congrFun he i

theorem exists_halfWord {A : Rows m} {b : Bool} {i : Fin m}
    (hb : ∀ k, (b,k) ∈ rays A) (hi : SoleOpposite A b i)
    {y : Fin m → Bool} (hy : y ∈ forcedZero (rowSpan A) i) :
    ∃ z : Choice × Bool, z.1.1 ≠ (ray A i).2 ∧ halfWord A b i z = y := by
  obtain ⟨x,hx,hz,h⟩ := forced_tests hy
  obtain ⟨q|q,rfl⟩ := exists_candidate b (survives_class hb hi.1 h)
  · exact ((axis_pass q _).ne_zero hz).elim
  · rw [ray_eq hi.1] at hz
    have hq := (half_zero_iff b q _).mp hz
    let z : Choice × Bool := (q,y i)
    refine ⟨z,hq,?_⟩
    have he : update (signs (halfWord A b i z)) i 0 = update (signs y) i 0 :=
      (halfWord_eq (z := z) hi hq).trans hx
    funext j
    by_cases hj : j = i
    · subst j
      simp [halfWord,z]
    · apply FiniteMath.Review.ExpansionGeometry.sign_injective
      have hj' := congrFun he j
      rw [update_of_ne hj, update_of_ne hj] at hj'
      exact hj'

theorem soleOpposite_card {A : Rows m} {b : Bool} {i : Fin m}
    (hb : ∀ k, (b,k) ∈ rays A) (hi : SoleOpposite A b i) :
    (forcedZero (rowSpan A) i).card = 12 := by
  have hg : Good (rays A) := by
    refine ⟨b,hb,(ray A i).2,?_⟩
    exact ray_eq hi.1 ▸ ray_mem A i
  let codes : Finset (Choice × Bool) :=
    ((univ.erase (ray A i).2) ×ˢ univ) ×ˢ univ
  have hc (z : Choice × Bool) : z ∈ codes ↔ z.1.1 ≠ (ray A i).2 := by simp [codes]
  have he : codes.card = (forcedZero (rowSpan A) i).card := by
    apply card_bij (fun z _ => halfWord A b i z)
    · intro z hz
      exact mem_forcedZero.mpr ⟨_, (halfWord_eq (z := z) hi ((hc z).mp hz)).symm⟩
    · exact fun z hz z' hz' h =>
        halfWord_inj hg hi ((hc z).mp hz) ((hc z').mp hz') h
    · intro y hy
      obtain ⟨z,hz,hzy⟩ := exists_halfWord hb hi hy
      exact ⟨z,(hc z).mpr hz,hzy⟩
  rw [← he]
  simp [codes,Index]

end FourCube

end FiniteMath.Boundary.Expansion.Sixth
end
