module

public import Review.MarginTailProof.Lists

@[expose] public section

/-! # A growing moment for a sum over words and odd frequencies -/

noncomputable section
namespace MarginPoly.Tail
open Finset
open scoped Classical ComplexConjugate

abbrev Slots (m : ℕ) := Fin m ⊕ Fin m

variable {m l : ℕ} {A B Ω : Type} [Fintype A] [Fintype B]

def signed (i : Slots m) (z : ℂ) : ℂ := Sum.elim (fun _ => z) (fun _ => conj z) i

def term (f : Ω → A → B → ℂ) (x : Slots m → A) (z : Slots m → B) (w : Ω) : ℂ :=
  ∏ i, signed i (f w (x i) (z i))

omit [Fintype A] [Fintype B] in
lemma norm_term (f : Ω → A → B → ℂ) (hf : ∀ w a b, ‖f w a b‖ = 1)
    (x : Slots m → A) (z : Slots m → B) (w : Ω) : ‖term f x z w‖ = 1 := by
  unfold term
  rw [norm_prod]
  apply prod_eq_one
  intro i _
  cases i <;> simp [signed, hf]

lemma expand (m : ℕ) (f : Ω → A → B → ℂ) (w : Ω) :
    ((‖∑ a, ∑ b, f w a b‖ ^ (2 * m) : ℝ) : ℂ) = ∑ x : Slots m → A, ∑ z : Slots m → B, term f x z w := by
  have eq : (∑ x : Slots m → A, ∑ z : Slots m → B, term f x z w) =
      ∏ i : Slots m, ∑ a, ∑ b, signed i (f w a b) := by
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun x _ => (Fintype.prod_sum (fun i b => signed i (f w (x i) b))).symm
  rw [eq, Fintype.prod_sum_type]
  simp only [signed, Sum.elim_inl, Sum.elim_inr, prod_const, card_univ, Fintype.card_fin,
    ← map_sum, ← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul, Complex.ofReal_pow]

/-- Cancellation is only needed for lists with more than l distinct words. -/
theorem growing_moment (S : Finset Ω) (f : Ω → A → B → ℂ) (hf : ∀ w a b, ‖f w a b‖ = 1)
    (hl : l ≤ 2 * m)
    (cancel : ∀ x : Slots m → A, l < #(univ.image x) → ∀ z : Slots m → B, ∑ w ∈ S, term f x z w = 0) :
    ∑ w ∈ S, ‖∑ a, ∑ b, f w a b‖ ^ (2 * m) ≤
      (2 : ℝ) ^ (2 * m) * ((Fintype.card A : ℝ) ^ l * ((2 * m : ℕ) : ℝ) ^ (2 * m - l)) *
        ((Fintype.card B : ℝ) ^ (2 * m) * #S) := by
  let C := crowded (Slots m) A l
  have sz : Fintype.card (Slots m) = 2 * m := by simp [Slots, two_mul]
  have full : ((∑ w ∈ S, ‖∑ a, ∑ b, f w a b‖ ^ (2 * m) : ℝ) : ℂ) =
      ∑ x ∈ C, ∑ z : Slots m → B, ∑ w ∈ S, term f x z w := by
    rw [Complex.ofReal_sum]
    simp_rw [expand m f]
    rw [sum_comm]
    have cut : (∑ x : Slots m → A, ∑ w ∈ S, ∑ z : Slots m → B, term f x z w) =
        ∑ x ∈ C, ∑ w ∈ S, ∑ z : Slots m → B, term f x z w := by
      symm
      refine Fintype.sum_subset fun x hx => mem_filter.2 ⟨mem_univ _, le_of_not_gt fun h => hx ?_⟩
      rw [sum_comm]; exact sum_eq_zero fun z _ => cancel x h z
    rw [cut]
    exact sum_congr rfl fun _ _ => sum_comm
  have cnt := crowded_count (A := A) (I := Slots m) l (by rw [sz]; exact hl)
  rw [sz] at cnt
  have cnt' : (#C : ℝ) ≤ (2 : ℝ) ^ (2 * m) * ((Fintype.card A : ℝ) ^ l *
      ((2 * m : ℕ) : ℝ) ^ (2 * m - l)) := by exact_mod_cast cnt
  rw [← Complex.norm_of_nonneg (sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _), full]
  calc _ ≤ ∑ _ ∈ C, ∑ _ : Slots m → B, ∑ _ ∈ S, (1 : ℝ) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
          refine (norm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
          exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => (norm_term f hf _ _ _).le)
    _ = (#C : ℝ) * ((Fintype.card B : ℝ) ^ (2 * m) * #S) := by
          simp [sz]
    _ ≤ _ := mul_le_mul_of_nonneg_right cnt' (by positivity)

end MarginPoly.Tail
