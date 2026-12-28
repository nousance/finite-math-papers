module

public import Review.ExpansionProof.PlaceSupport
public import Review.ExpansionProof.BiasDefs

@[expose] public section

/-!
# One-zero probabilities under placement

The labels outside the placement are unconstrained. Counting words
after forcing one of the inside labels to zero produces the same factor
as counting the original accepted words.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Place

open Core Finset Function
open scoped Classical

variable {m s : ℕ} {I : Finset (Fin m)} (h : I.card = s) (U : Space s)

/-- Sum over the active labels of an arbitrary placement. -/
theorem sum_active_inflate (f : Fin m → ℝ) :
    ∑ i ∈ active (inflate h U), f i =
      ∑ i ∈ active U, f (labels h (.inl i)) := by
  symm
  refine sum_bij (fun i _ => labels h (.inl i)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact (active_inl (labels h) U ⊤ i).mpr hi
  · exact fun i _ j _ he => Sum.inl.inj ((labels h).injective he)
  · intro j hj
    obtain ⟨a,rfl⟩ := (labels h).surjective j
    cases a with
    | inl i => exact ⟨i,(active_inl (labels h) U ⊤ i).mp hj,rfl⟩
    | inr i => rw [inflate,active_inr] at hj; simp at hj

theorem forcedZero_card_inflate (i : Fin s) :
    (forcedZero (inflate h U) (labels h (.inl i))).card =
      (forcedZero U i).card * 2^(m-s) := by
  rw [← card_top (m-s),← card_product]
  apply card_equiv (signCoords (labels h))
  intro x
  have he : projLeft (labels h) (update (signs x) (labels h (.inl i)) 0) =
      update (signs (signCoords (labels h) x).1) i 0 := by
    ext j
    by_cases hj : j = i
    · subst j
      simp
    · have hn : labels h (.inl j) ≠ labels h (.inl i) := (labels h).injective.ne
        (fun h => hj (Sum.inl.inj h))
      rw [projLeft_apply,update_of_ne hn,update_of_ne hj]
      rfl
  rw [mem_forcedZero,mem_inflate,he,mem_product,mem_forcedZero,mem_accepted]
  simp

@[simp] theorem zeroFair_inflate (i : Fin s) :
    zeroFair (inflate h U) (labels h (.inl i)) = zeroFair U i := by
  have he : (2 : ℝ)^m = 2^s * 2^(m-s) := by rw [← pow_add,size (labels h)]
  rw [zeroFair,zeroFair,forcedZero_card_inflate,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,he]
  exact mul_div_mul_right _ _ (by positivity)

@[simp] theorem gain_inflate : gain (inflate h U) = gain U := by
  rw [gain,gain,sum_active_inflate]
  simp only [zeroFair_inflate,fair_inflate]

theorem gain_shrink (V : Space m) (ha : active V ⊆ I) : gain (shrink h V) = gain V := by
  rw [← gain_inflate h,inflate_shrink h V ha]

end FiniteMath.Boundary.Expansion.Place
end
