module

public import Review.ExpansionProof.LinkEvent

@[expose] public section

/-!
# Different selections on the two sides of a square

The library compares one family on both sides. The same subtraction works
when the families of row and column systems are chosen separately.
-/

noncomputable section
namespace FiniteMath.Boundary.LinkSteps

open Finset Filter Expansion OneSide Links
open scoped Classical

variable {n k : ℕ} {r p b : ℝ} {F G F' G' : Finset (Core.Space n)}

/-- A member of F occurs on the rows or a member of G on the columns. -/
def either (F G : Finset (Core.Space n)) (x : Sample n n) : Prop :=
  (∃ V ∈ F, occurs V x) ∨ ∃ U ∈ G, occurs U (transpose x)

theorem either_self (x : Sample n n) : either F F x ↔ seen F x := by
  constructor
  · rintro (⟨V, hV, h⟩ | ⟨V, hV, h⟩)
    · exact ⟨V, hV, Or.inl h⟩
    · exact ⟨V, hV, Or.inr h⟩
  · rintro ⟨V, hV, h | h⟩
    · exact Or.inl ⟨V, hV, h⟩
    · exact Or.inr ⟨V, hV, h⟩

theorem either_mono (hF : F ⊆ F') (hG : G ⊆ G') {x : Sample n n} (h : either F G x) :
    either F' G' x :=
  h.imp (fun ⟨V, hV, h⟩ => ⟨V, hF hV, h⟩) (fun ⟨V, hV, h⟩ => ⟨V, hG hV, h⟩)

theorem either_le (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b) (F G : Finset (Core.Space n)) :
    prob r p b (either F G) ≤ ∑ V ∈ F, actual r p b V ^ n + ∑ U ∈ G, actual r p b U ^ n := by
  refine (prob_or_le hr hp hb _ _).trans (add_le_add ?_ ?_)
  · refine (prob_exists_mem_le hr hp hb F (fun V x => occurs V x)).trans_eq ?_
    exact sum_congr rfl fun V _ => prob_occurs ..
  · refine (prob_exists_mem_le hr hp hb G (fun V x => occurs V (transpose x))).trans_eq ?_
    exact sum_congr rfl fun V _ => by rw [prob_transpose (occurs V), prob_occurs]

/-- The loss of a selection is at most that of the full lists. -/
theorem either_loss (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b) (hF : F ⊆ F') (hG : G ⊆ G') :
    ∑ V ∈ F, actual r p b V ^ n + ∑ U ∈ G, actual r p b U ^ n - prob r p b (either F G) ≤
    ∑ V ∈ F', actual r p b V ^ n + ∑ U ∈ G', actual r p b U ^ n - prob r p b (either F' G') := by
  have hcover (x : Sample n n) (hx : either F' G' x) :
      either F G x ∨ either (F' \ F) (G' \ G) x := by
    rcases hx with ⟨V, hV, h⟩ | ⟨V, hV, h⟩
    · by_cases hv : V ∈ F
      · exact Or.inl (Or.inl ⟨V, hv, h⟩)
      · exact Or.inr (Or.inl ⟨V, mem_sdiff.mpr ⟨hV, hv⟩, h⟩)
    · by_cases hv : V ∈ G
      · exact Or.inl (Or.inr ⟨V, hv, h⟩)
      · exact Or.inr (Or.inr ⟨V, mem_sdiff.mpr ⟨hV, hv⟩, h⟩)
  have hu := (prob_mono hr hp hb hcover).trans (prob_or_le hr hp hb _ _)
  have h₁ := sum_sdiff hF (f := fun V => actual r p b V ^ n)
  have h₂ := sum_sdiff hG (f := fun V => actual r p b V ^ n)
  linarith only [hu, h₁, h₂, either_le hr hp hb (F' \ F) (G' \ G)]

theorem rank_either (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b) (point : Bool)
    (hF : F ⊆ Partition.family n k) (hG : G ⊆ Partition.family n k) :
    |prob r p b (fun x => rankEvent point k x ∧ either F G x) -
      (∑ V ∈ F, actual r p b V ^ n + ∑ U ∈ G, actual r p b U ^ n)| ≤
      |prob r p b (seen (Partition.family n k)) -
        2 * (∑ V ∈ Partition.family n k, actual r p b V ^ n)| +
      (prob r p b (rankEvent (m := n) (n := n) false k) -
        prob r p b (rankEvent (m := n) (n := n) point k)) := by
  let R := rankEvent (m := n) (n := n) point k
  let U := rankEvent (m := n) (n := n) false k
  have hsub (x : Sample n n) (hx : R x ∨ either F G x) : U x := by
    rcases hx with h | h
    · change (realMat x).rank + k ≤ n
      unfold R rankEvent at h
      split at h
      · exact h.le
      · exact h
    · exact seen_tail (Subset.refl _) ((either_self x).mp (either_mono hF hG h))
  have h₀ := prob_mono hr hp hb hsub
  have h₁ := prob_union_inter r p b R (either F G)
  have h₂ : prob r p b (fun x => R x ∧ either F G x) ≤ prob r p b (either F G) :=
    prob_mono hr hp hb (fun _ h => h.2)
  have h₃ := either_le hr hp hb F G
  have h₄ := either_loss hr hp hb hF hG
  rw [prob_congr (fun x => either_self (F := Partition.family n k) x), ← two_mul] at h₄
  rw [abs_of_nonpos (sub_nonpos.mpr (h₂.trans h₃)),
    abs_of_nonpos (sub_nonpos.mpr (seen_le hr hp hb _))]
  change -(prob r p b (fun x => R x ∧ either F G x) - _) ≤ _ + (prob r p b U - prob r p b R)
  linarith only [h₀, h₁, h₄]

/-- One error bound for every pair of selections. -/
theorem selection_rate (k : ℕ) (hk : 2 ≤ k) (T : ℝ) :
    ∃ γ ε : ℝ, 0 < γ ∧ γ < (1/2 : ℝ)^k ∧ 0 < ε ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → (n : ℝ)*δ^2 ≤ T → ∀ point : Bool,
      ∀ F G : Finset (Core.Space n), F ⊆ Partition.family n k → G ⊆ Partition.family n k →
        |prob ρ (pos ρ δ) (neg ρ δ) (fun x => rankEvent point k x ∧ either F G x) -
          (∑ V ∈ F, actual ρ (pos ρ δ) (neg ρ δ) V ^ n +
            ∑ U ∈ G, actual ρ (pos ρ δ) (neg ρ δ) U ^ n)| ≤ γ^n := by
  obtain ⟨a, u, ha, ha', hu, hu', hR⟩ := rank_errors k hk T
  obtain ⟨b, v, hb, hb', hv, hS⟩ := seen_errors k (by omega) T
  obtain ⟨d, hd, hd', hdouble⟩ := double_cost ha ha ha' ha'
  obtain ⟨γ, hγ, hγ', hmerge⟩ := double_cost hb hd hb' hd'
  refine ⟨γ, min u v, hγ, hγ', lt_min hu hv, ?_⟩
  filter_upwards [hR, hS, hdouble, hmerge, Square.eventually_bias_small T]
    with n hr hs he hm hsmall ρ δ hρ hρ' hδ point F G hF hG
  obtain ⟨hρu, hρv⟩ := le_min_iff.mp hρ'
  have hp := pos_nonneg (hρu.trans hu') (hsmall δ hδ)
  have hn := neg_nonneg (hρu.trans hu') (hsmall δ hδ)
  have hpoint := hr ρ δ hρ hρu hδ point
  have htail := hr ρ δ hρ hρu hδ false
  have hdiff :
      prob ρ (pos ρ δ) (neg ρ δ) (rankEvent (m := n) (n := n) false k) -
        prob ρ (pos ρ δ) (neg ρ δ) (rankEvent (m := n) (n := n) point k) ≤ d^n := by
    linarith only [(abs_le.mp htail).2, (abs_le.mp hpoint).1, he]
  exact (rank_either hρ hp hn point hF hG).trans
    ((add_le_add (hs ρ δ hρ hρv hδ) hdiff).trans hm)

end FiniteMath.Boundary.LinkSteps
end
