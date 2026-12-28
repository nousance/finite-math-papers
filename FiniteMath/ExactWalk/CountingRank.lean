module

public import FiniteMath.ExactWalk.Base

@[expose] public section

/-!
# Counting sign pairs with a given product mask

Fixing the mask determines the second pattern from the first. The two affine
conditions give a single stacked system for the first sign vector. A basis
of its columns leaves exactly the complementary coordinates free to vary.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {J N : Type} [Fintype J] {t : ℕ}

/-- On an affine fiber of a matrix, the coordinates outside a column basis
determine all the remaining coordinates. -/
private lemma counting_coordinates (A : Matrix N J ℝ) :
    ∃ T : Set J, Fintype.card T = A.rank ∧
      ∀ x y : J → ℝ, A *ᵥ x = A *ᵥ y → (∀ j ∉ T, x j = y j) → x = y := by
  obtain ⟨κ, f, hf, hspan, hind⟩ := exists_linearIndependent' ℝ A.col
  let T := Set.range f
  let e := Equiv.ofInjective f hf
  have he : A.col ∘ f = (fun j : T => A.col j) ∘ e := rfl
  rw [he, e.surjective.range_comp] at hspan
  rw [he] at hind
  have hi : LinearIndependent ℝ (fun j : T => A.col j) := (linearIndependent_equiv e).mp hind
  refine ⟨T, ?_, ?_⟩
  · rw [← finrank_span_eq_card hi, hspan, Matrix.finrank_span_range_col]
  intro x y hxy hout
  let B : Matrix N T ℝ := A.submatrix id Subtype.val
  have hB : Function.Injective B.mulVec := Matrix.mulVec_injective_iff.mpr hi
  have heq : (fun j : T => x j) = (fun j : T => y j) := by
    apply hB
    funext i
    have h := congrFun hxy i
    change (∑ j, A i j * x j) = ∑ j, A i j * y j at h
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ T) (fun j => A i j * x j),
        ← Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ T) (fun j => A i j * y j)] at h
    have ho : (∑ j : (Tᶜ : Set J), A i j * x j) = ∑ j : (Tᶜ : Set J), A i j * y j :=
      sum_congr rfl fun j _ => by rw [hout j j.property]
    exact add_right_cancel (h.trans (congrArg ((∑ j : T, A i j * y j) + ·) ho.symm))
  funext j
  by_cases hj : j ∈ T
  · exact congrFun heq ⟨j, hj⟩
  · exact hout j hj

/-- Signs of the two words are related by the diagonal mask of their bit sum. -/
lemma counting_mask_vec (x y : J → Bit) : mask (x + y) *ᵥ vec x = vec y := by
  funext j
  rw [mask, Matrix.mulVec_diagonal]
  have h : ∀ u v : Bit, -(sign (u + v)) * sign u = sign v := by decide
  simpa only [vec, Pi.add_apply, Int.cast_mul, Int.cast_neg] using
    congrArg (fun z : ℤ => (z : ℝ)) (h (x j) (y j))

omit [Fintype J] in
private lemma counting_vec_injective : Function.Injective (vec (J := J)) := by
  intro x y h
  funext i
  have hi : (sign (x i) : ℝ) = (sign (y i) : ℝ) := congrFun h i
  exact (show ∀ u v : Bit, sign u = sign v → u = v by decide) _ _ (by exact_mod_cast hi)

/-- An affine system and a fixed bit sum constrain pairs of sign patterns by
the nullity of the stacked matrix. -/
theorem counting_mask_card (C : Matrix (Fin t) J ℝ) (b : Fin t → ℝ)
    (s : J → Bit) (P : Finset ((J → Bit) × (J → Bit)))
    (hP : ∀ z ∈ P, z.1 + z.2 = s ∧ C *ᵥ vec z.1 = b ∧ C *ᵥ vec z.2 = b) :
    P.card ≤ 2 ^ (Fintype.card J - (stack C s).rank) := by
  obtain ⟨T, hcard, hcoord⟩ := counting_coordinates (stack C s)
  have he (z : (J → Bit) × (J → Bit)) (hz : z ∈ P) :
      stack C s *ᵥ vec z.1 = Sum.elim b b := by
    obtain ⟨hs, hx, hy⟩ := hP z hz
    rw [stack, fromRows_mulVec, ← Matrix.mulVec_mulVec, ← hs, counting_mask_vec, hx, hy]
  let proj : ((J → Bit) × (J → Bit)) → ((Tᶜ : Set J) → Bit) :=
    fun z j => z.1 j
  have hinj : Set.InjOn proj (P : Set ((J → Bit) × (J → Bit))) := by
    intro z hz w hw h
    have hfirst : z.1 = w.1 := by
      apply counting_vec_injective
      refine hcoord _ _ ((he z hz).trans (he w hw).symm) ?_
      intro j hj
      have hj' : z.1 j = w.1 j := congrFun h ⟨j, hj⟩
      simp only [vec, hj']
    have hsum := (hP z hz).1.trans (hP w hw).1.symm
    rw [hfirst] at hsum
    exact Prod.ext hfirst (add_left_cancel hsum)
  have hc := card_le_card_of_injOn (t := univ) proj (fun _ _ => mem_univ _) hinj
  simpa only [card_univ, Fintype.card_fun, Bit, ZMod.card, Fintype.card_compl_set, hcard] using hc

end LazyWalk.Exact
