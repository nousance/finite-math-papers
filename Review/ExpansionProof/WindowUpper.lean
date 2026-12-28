module

public import Review.ExpansionProof.WindowUpperSplit

@[expose] public section

/-! # A common bound for every discarded family in the transition estimate -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Window

open Finset Filter Real Core Correction
open scoped Classical

namespace UpperBounds

variable {m n d j : ℕ} {ρ δ X e : ℝ} {sharp : Bool}

private theorem FamilyBound.one (h : FamilyBound sharp d n ρ δ X) (hm : m ≤ n)
    (F : Finset (Space m)) (hf : ∀ V ∈ F, eligible sharp d V)
    (k : ℕ) (hk : n-1 ≤ k) (hk' : k ≤ n) : |∑ V ∈ F, power k ρ δ V| ≤ X := by
  have hc : |(1:ℝ)| ≤ coeffCap d := by
    rw [abs_one, coeffCap]
    exact le_add_of_nonneg_right (by positivity)
  simpa only [one_mul] using h hm F (fun _ => 1) (fun V hV => ⟨hf V hV, hc⟩) k hk hk'

/-- The principal orientation has three discarded sums, with multiplicity
at most two. The opposite copies contribute a fourth sum only at gap one. -/
theorem correction_le (hd : 0 < d) (hs : sharp = true → d = 2)
    (h : FamilyBound sharp d n ρ δ X) (he : e = 0 ∨ e = 1) (j : ℕ) :
    |correction d j (n-j) n ρ δ e - approx sharp d j n ρ δ| ≤ 7 * X := by
  have hm := Nat.sub_le n j
  have hk := Nat.sub_le n 1
  have hl := h.one hm (omitted sharp (n-j) d) (fun _ => omitted_eligible hd hs) n hk le_rfl
  have hx := h.one hm (unmarked (n-j) d) (fun _ => unmarked_eligible hd) n hk le_rfl
  have hw := h hm (copies (n-j) d) (copyCoeff e)
    (fun _ hW => ⟨copies_eligible hW, coefficient_le hW he⟩) n hk le_rfl
  have hX := (abs_nonneg _).trans hl
  have ho : |(if j = 1 then ∑ W ∈ copies n d, power (n-j) ρ δ W else 0)| ≤ X := by
    split
    · subst j
      exact h.one le_rfl (copies n d) (fun _ => copies_eligible) _ le_rfl hk
    · rwa [abs_zero]
  have hc : |c j| ≤ 2 := by unfold c; split <;> norm_num
  rw [correction_sub_approx hs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h₁ := (abs_add_le _ _).trans (add_le_add hl hw)
  have h₂ := (abs_add_le _ _).trans (add_le_add h₁ hx)
  exact (add_le_add (mul_le_mul hc h₂ (abs_nonneg _) (by norm_num)) ho).trans_eq (by ring)

end UpperBounds

/-- At every sufficiently large size and admissible law, one discarded
support and gain bound controls the full signed error. The same constants
work for the tail and the point probability. -/
theorem upper : Upper := by
  intro d j hd _ sharp hs T
  obtain ⟨C, w, hC, hw, hf⟩ := UpperBounds.families sharp d T
  refine ⟨7*C, w, by positivity, hw, ?_⟩
  filter_upwards [hf] with n hn ρ δ hρ hρ' hδ e he
  obtain ⟨s, g, hdisc, h⟩ := hn ρ δ hρ hρ' hδ
  exact ⟨s, g, hdisc, (UpperBounds.correction_le hd hs h he j).trans_eq (by ring)⟩

end FiniteMath.Boundary.Expansion.Window
end
