module

public import Review.ExpansionProof.FreshStripsLaw
public import Review.ExpansionProof.TwoSideBridge

@[expose] public section

/-! # Two-sided testing after exposure of a spanning square -/

noncomputable section
namespace FiniteMath.Boundary

open Finset
open scoped Classical

variable {m l n t s : ℕ} {ρ δ d : ℝ}

/-- A single qualifying normal chosen on the exposed square supplies all
the column tests on this strip. Their joint cost is one for an empty strip. -/
theorem prob_fresh_normal_strip_le (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    (Y : Sample n n) (k : ℕ) (hex : ∃ u, normal Y u ∧ s < twoSupport u)
    (hbad : ¬ twoBad ρ δ d s Y) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun W : Sample n k => ∀ u, normal Y u → normal W u) ≤
      d ^ k := by
  obtain ⟨u, hu, hs⟩ := hex
  have hatom := le_of_not_gt (fun h => hbad ⟨u, hu, hs, h⟩)
  rw [← Input_atom] at hatom
  have hp := pos_nonneg hρ' hδ
  have hb := neg_nonneg hρ' hδ
  refine (prob_mono hρ hp hb (F := fun W => normal W u) (fun _ h => h u hu)).trans ?_
  refine (prob_all_col k (fun y => (∑ i, (vector y i : ℝ) * u i) = 0)).trans_le ?_
  apply pow_le_pow_left₀ _ _ k
  · refine sum_nonneg fun y _ => ?_
    split
    · exact colMass_nonneg hρ hp hb _
    · exact le_rfl
  · refine le_trans (le_of_eq ?_) hatom
    refine sum_congr rfl fun y _ => ?_
    by_cases h : (∑ i, (vector y i : ℝ) * u i) = 0 <;> simp [h]

private theorem order_ne_compl (I : Finset (Fin m)) {k : ℕ}
    (hi : I.card = n) (hk : Iᶜ.card = k) (i : Fin n) (j : Fin k) :
    I.orderEmbOfFin hi i ≠ Iᶜ.orderEmbOfFin hk j := by
  intro he
  exact (mem_compl.mp (Iᶜ.orderEmbOfFin_mem hk j)) (he ▸ I.orderEmbOfFin_mem hi i)

/-- Charge the two exceptional square events without conditioning on either
strip. Away from both exceptions the square supplies one normal per side.
The strips occupy disjoint entries and the missing corner is unrestricted. -/
theorem twoSquare_le (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (hd : 0 ≤ d)
    (I : Finset (Fin m)) (J : Finset (Fin l)) (hi : I.card = t + 1) (hj : J.card = t + 1) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun x => twoSquare t s x I J) ≤
      2 * prob ρ (pos ρ δ) (neg ρ δ) (twoBad (n := t + 1) ρ δ d s) +
      prob ρ (pos ρ δ) (neg ρ δ)
        (fun Y : Sample (t + 1) (t + 1) => ¬ full (mat Y) ∧ pairFree Y) *
        d ^ ((m - (t + 1)) + (l - (t + 1))) := by
  have hp := pos_nonneg hρ' hδ
  have hb := neg_nonneg hρ' hδ
  have hsum := pos_neg_sum ρ δ
  have hi' : Iᶜ.card = m - (t + 1) := by rw [card_compl, Fintype.card_fin, hi]
  have hj' : Jᶜ.card = l - (t + 1) := by rw [card_compl, Fintype.card_fin, hj]
  let r := I.orderEmbOfFin hi
  let c := J.orderEmbOfFin hj
  let r' := Iᶜ.orderEmbOfFin hi'
  let c' := Jᶜ.orderEmbOfFin hj'
  let sq (x : Sample m l) := subSample r c x
  let left (x : Sample m l) := twoBad ρ δ d s (sq x)
  let right (x : Sample m l) := twoBad ρ δ d s (transpose (sq x))
  let P (Y : Sample (t + 1) (t + 1)) :=
    (¬ full (mat Y) ∧ pairFree Y) ∧
    (∃ u, normal Y u ∧ s < twoSupport u) ∧ ¬ twoBad ρ δ d s Y ∧
    (∃ v, normal (transpose Y) v ∧ s < twoSupport v) ∧ ¬ twoBad ρ δ d s (transpose Y)
  let Q (Y : Sample (t + 1) (t + 1)) (W : Sample (t + 1) (l - (t + 1))) :=
    ∀ u, normal Y u → normal W u
  let R (Y : Sample (t + 1) (t + 1)) (W : Sample (t + 1) (m - (t + 1))) :=
    ∀ v, normal (transpose Y) v → normal W v
  let good (x : Sample m l) := P (sq x) ∧
    Q (sq x) (subSample r c' x) ∧ R (sq x) (subSample c r' (transpose x))
  have hcost (Y : Sample (t + 1) (t + 1)) (hy : P Y) :
      prob ρ (pos ρ δ) (neg ρ δ) (Q Y) * prob ρ (pos ρ δ) (neg ρ δ) (R Y) ≤
        d ^ ((m - (t + 1)) + (l - (t + 1))) := by
    obtain ⟨_, hu, h₁, hv, h₂⟩ := hy
    rw [pow_add, mul_comm]
    exact mul_le_mul
      (prob_fresh_normal_strip_le hρ hρ' hδ (transpose Y) _ hv h₂)
      (prob_fresh_normal_strip_le hρ hρ' hδ Y _ hu h₁)
      (prob_nonneg hρ hp hb _) (pow_nonneg hd _)
  have hgood : prob ρ (pos ρ δ) (neg ρ δ) good ≤
      prob ρ (pos ρ δ) (neg ρ δ)
        (fun Y : Sample (t + 1) (t + 1) => ¬ full (mat Y) ∧ pairFree Y) *
        d ^ ((m - (t + 1)) + (l - (t + 1))) := by
    refine (prob_fresh_strips_le hρ hp hb hsum r.injective c.injective r'.injective c'.injective
      (order_ne_compl I hi hi') (order_ne_compl J hj hj') P Q R hcost).trans ?_
    exact mul_le_mul_of_nonneg_right (prob_mono hρ hp hb (fun _ h => h.1)) (pow_nonneg hd _)
  have hcover : ∀ x, twoSquare t s x I J → (left x ∨ right x) ∨ good x := by
    rintro x ⟨_, _, hsq, hu, hv, hleft, hright⟩
    by_cases h₁ : left x
    · exact Or.inl (Or.inl h₁)
    by_cases h₂ : right x
    · exact Or.inl (Or.inr h₂)
    exact Or.inr ⟨⟨hsq, hu, h₁, hv, h₂⟩, fun u h j => hleft u h (c' j),
      fun v h i => hright v h (r' i)⟩
  refine ((prob_mono hρ hp hb hcover).trans
    (prob_or_le hρ hp hb (fun x => left x ∨ right x) good)).trans ?_
  refine add_le_add ((prob_or_le hρ hp hb left right).trans_eq ?_) hgood
  rw [two_mul]
  exact congrArg₂ (· + ·)
    (prob_subSample hsum r.injective c.injective (twoBad ρ δ d s))
    ((prob_subSample hsum r.injective c.injective
      (fun Y => twoBad ρ δ d s (transpose Y))).trans (prob_transpose (twoBad ρ δ d s)))

end FiniteMath.Boundary
end
