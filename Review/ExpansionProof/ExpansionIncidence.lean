module

public import Review.ExpansionProof.ExpansionPairs

@[expose] public section

/-! # Combining the two incidence sums -/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Finset Filter
open scoped Classical

variable {m l : ℕ}

theorem prob_union_inter (r p b : ℝ) (P Q : Sample m l → Prop) :
    prob r p b (fun x => P x ∨ Q x) + prob r p b (fun x => P x ∧ Q x) =
      prob r p b P + prob r p b Q := by
  simp only [prob, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hP : P x <;> by_cases hQ : Q x <;> simp [hP, hQ]

/-- All simultaneous opposite-side occurrences fit into a strict rate
even with the polynomially many choices of the two witnesses. -/
theorem overlap_rate (h a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : h ≤ a+b-1)
    (T : ℝ) (D : Bool) :
    StrictRate D ((1/2)^h) T (fun t ρ δ => prob ρ (pos ρ δ) (neg ρ δ)
      (fun x : Sample (t+a) (t+b) =>
        witnessed D ((1/2)^h) a x ∧ witnessed D ((1/2)^h) b (transpose x))) := by
  obtain ⟨S, hS⟩ := exists_active_bound h
  obtain ⟨c, ε, hpos, hc', hε, hgap⟩ := opposite_gap a b ha hb S
  have hB := hc'.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) hc)
  refine StrictRate.of_poly ((polynomial_witness D h a a).mul (polynomial_witness D h b b))
    hpos hB hε ?_
  filter_upwards [hgap] with t ht ρ δ hρ hρε hδ hp hn _ _
  let B := (1/2:ℝ)^h
  let P := fun (i : Witness D B (t+a) a × Witness D B (t+b) b)
      (x : Sample (t+a) (t+b)) => occurs (space i.1) x ∧ occurs (space i.2) (transpose x)
  rw [← Nat.cast_mul, ← Fintype.card_prod]
  refine le_trans ?_ (prob_exists_le_card hρ hp hn P ?_)
  · apply prob_mono hρ hp hn
    rintro x ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact ⟨(i, j), hi, hj⟩
  · rintro ⟨i, j⟩
    exact ht ρ δ hρ hρε hδ (space i) (space j)
      (hS _ _ (space_listed i).2.2) (hS _ _ (space_listed j).2.2)
      (Nat.le_of_add_le_add_right (space_listed i).2.1)
      (Nat.le_of_add_le_add_right (space_listed j).2.1)

private theorem union_error {u l r d x y : ℝ} (hd : 0 ≤ d) (he : u+d = l+r) :
    |u - (x+y)| ≤ |l-x| + |r-y| + d := by
  rw [show u - (x+y) = (l-x + (r-y)) - d by linarith]
  refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) ?_)
  exact (abs_of_nonneg hd).le

theorem incidence_rate (h a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : h ≤ a+b-1)
    (T : ℝ) (D : Bool) :
    StrictRate D ((1/2)^h) T (fun t ρ δ =>
      |prob ρ (pos ρ δ) (neg ρ δ) (eitherSide D ((1/2)^h) a b (m := t+a) (l := t+b)) -
        sides D ((1/2)^h) (t+a) (t+b) a b ρ δ|) := by
  have hl := incidence_one_rate h a b a T D
  have hr := incidence_one_rate h b a b T D
  refine ((hl.add hr).add (overlap_rate h a b ha hb hc T D)).mono ?_
  intro t _ ρ δ hρ hp hn _
  let L := witnessed D ((1/2)^h) a (m := t+a) (l := t+b)
  let R := witnessed D ((1/2)^h) b (m := t+b) (l := t+a)
  have he := prob_union_inter ρ (pos ρ δ) (neg ρ δ) L (fun x => R (transpose x))
  rw [prob_transpose R] at he
  exact union_error (prob_nonneg hρ hp hn _) he

/-- The union of the two witness events agrees with the incidence sums
at the original cutoff. This needs no localization hypothesis. -/
theorem incidence_tail (h a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : h ≤ a+b-1)
    (T : ℝ) (D : Bool) :
    ∃ γ η : ℝ, 0 < γ ∧ γ < (1/2:ℝ)^h ∧ 0 < η ∧
      ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ η → (t:ℝ)*δ^2 ≤ T →
        (D = true ∨ ρ = 0) →
          |prob ρ (pos ρ δ) (neg ρ δ) (eitherSide D ((1/2)^h) a b (m := t+a) (l := t+b)) -
            sides D ((1/2)^h) (t+a) (t+b) a b ρ δ| ≤ γ^t :=
  incidence_rate h a b ha hb hc T D

end FiniteMath.Boundary.Expansion
end
