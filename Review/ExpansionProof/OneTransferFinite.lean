module

public import Review.ExpansionProof.OneLongDefs
public import Review.ExpansionProof.FreshStrips

@[expose] public section

/-!
# A spanning square carrying a long relation

Keep the long left relation in the charged square event. The resulting
bound can use either a pair-free square gap or a long-relation estimate
for a single fresh column. The latter works without a strict square gap.
-/

noncomputable section
namespace FiniteMath.Boundary.OneSide.CoreTransfer

open Finset
open scoped Classical

variable {m l n t s s₀ a b : ℕ} {ρ δ d β γ : ℝ}

/-- The event retained after taking the two unconditional atom exceptions. -/
def retained (t s : ℕ) (Y : Sample (t+1) (t+1)) : Prop :=
  (¬ full (mat Y) ∧ pairFree Y) ∧ ∃ u, normal Y u ∧ s < twoSupport u

theorem retained.long {Y : Sample (t+1) (t+1)} (h : retained t s Y) :
    longEvent t s Y := by
  obtain ⟨⟨hn, _⟩, u, hu, hs⟩ := h
  refine ⟨?_, u, (normal_iff_vecMul_eq_zero Y u).mp hu, hs⟩
  have hne : (realMat Y).rank ≠ t+1 := mt (full_iff_real_rank_eq _).mpr hn
  have hle := Matrix.rank_le_height (realMat Y)
  omega

theorem retained.anti (h : s₀ ≤ s) {Y : Sample (t+1) (t+1)} (hy : retained t s Y) :
    retained t s₀ Y := by
  obtain ⟨hY, u, hu, hs⟩ := hy
  exact ⟨hY, u, hu, h.trans_lt hs⟩

/-- The two independent strips use the same square. Every relation of the
square persists on the corresponding strip, so after fixing the square
we may select any one of its long relations on each side. -/
theorem fixed_le (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (hd : 0 ≤ d)
    (I : Finset (Fin m)) (J : Finset (Fin l)) (hi : I.card = t+1) (hj : J.card = t+1) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun x => twoSquare t s x I J) ≤
      2 * prob ρ (pos ρ δ) (neg ρ δ) (twoBad (n := t+1) ρ δ d s) +
      prob ρ (pos ρ δ) (neg ρ δ) (retained t s) * d^((m-(t+1))+(l-(t+1))) := by
  have hp := pos_nonneg hρ' hδ
  have hn := neg_nonneg hρ' hδ
  have hsum := pos_neg_sum ρ δ
  have hi' : Iᶜ.card = m-(t+1) := by rw [card_compl, Fintype.card_fin, hi]
  have hj' : Jᶜ.card = l-(t+1) := by rw [card_compl, Fintype.card_fin, hj]
  let r := I.orderEmbOfFin hi
  let c := J.orderEmbOfFin hj
  let r' := Iᶜ.orderEmbOfFin hi'
  let c' := Jᶜ.orderEmbOfFin hj'
  have hrr (i j) : r i ≠ r' j := fun h =>
    mem_compl.mp (Iᶜ.orderEmbOfFin_mem hi' j) (h ▸ I.orderEmbOfFin_mem hi i)
  have hcc (i j) : c i ≠ c' j := fun h =>
    mem_compl.mp (Jᶜ.orderEmbOfFin_mem hj' j) (h ▸ J.orderEmbOfFin_mem hj i)
  let sq (x : Sample m l) := subSample r c x
  let bad := twoBad (n := t+1) ρ δ d s
  let E (Y : Sample (t+1) (t+1)) := bad Y ∨ bad (transpose Y)
  let P (Y : Sample (t+1) (t+1)) := retained t s Y ∧
    (∃ v, normal (transpose Y) v ∧ s < twoSupport v) ∧ ¬E Y
  let Q (Y : Sample (t+1) (t+1)) (W : Sample (t+1) (l-(t+1))) :=
    ∀ u, normal Y u → normal W u
  let R (Y : Sample (t+1) (t+1)) (W : Sample (t+1) (m-(t+1))) :=
    ∀ v, normal (transpose Y) v → normal W v
  let G (x : Sample m l) := P (sq x) ∧
    Q (sq x) (subSample r c' x) ∧ R (sq x) (subSample c r' (transpose x))
  have he : prob ρ (pos ρ δ) (neg ρ δ) (fun x => E (sq x)) ≤
      2 * prob ρ (pos ρ δ) (neg ρ δ) bad := by
    refine (prob_subSample hsum r.injective c.injective E).trans_le
      ((prob_or_le hρ hp hn bad (fun y => bad (transpose y))).trans_eq ?_)
    rw [prob_transpose bad, two_mul]
  have hcost (Y : Sample (t+1) (t+1)) (hY : P Y) :
      prob ρ (pos ρ δ) (neg ρ δ) (Q Y) * prob ρ (pos ρ δ) (neg ρ δ) (R Y) ≤
        d^((m-(t+1))+(l-(t+1))) := by
    obtain ⟨hleft, hright⟩ := not_or.mp hY.2.2
    rw [pow_add, mul_comm]
    exact mul_le_mul
      (prob_fresh_normal_strip_le hρ hρ' hδ (transpose Y) _ hY.2.1 hright)
      (prob_fresh_normal_strip_le hρ hρ' hδ Y _ hY.1.2 hleft)
      (prob_nonneg hρ hp hn _) (pow_nonneg hd _)
  have hg : prob ρ (pos ρ δ) (neg ρ δ) G ≤
      prob ρ (pos ρ δ) (neg ρ δ) (retained t s) * d^((m-(t+1))+(l-(t+1))) := by
    refine (prob_fresh_strips_le hρ hp hn hsum r.injective c.injective r'.injective c'.injective
      hrr hcc P Q R hcost).trans ?_
    exact mul_le_mul_of_nonneg_right (prob_mono hρ hp hn (fun _ h => h.1)) (pow_nonneg hd _)
  refine le_trans ?_ ((prob_or_le hρ hp hn (fun x => E (sq x)) G).trans (add_le_add he hg))
  apply prob_mono hρ hp hn
  rintro x ⟨_, _, hsq, hu, hv, hl, hr⟩
  by_cases h : E (sq x)
  · exact Or.inl h
  exact Or.inr ⟨⟨⟨hsq, hu⟩, hv, h⟩, fun u h j => hl u h (c' j),
    fun v h i => hr v h (r' i)⟩

/-- Sum over all choices of t+1 rows and t+1 columns. No union over
witness spaces, deletion histories or coefficient vectors is needed. -/
theorem union_le (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (hd : 0 ≤ d)
    {E : Sample m l → Prop} (hcore : ∀ x, E x → ∃ I J, twoSquare t s x I J) :
    prob ρ (pos ρ δ) (neg ρ δ) E ≤
      ((Nat.choose m (t+1) : ℝ) * Nat.choose l (t+1)) *
        (2 * prob ρ (pos ρ δ) (neg ρ δ) (twoBad (n := t+1) ρ δ d s) +
          prob ρ (pos ρ δ) (neg ρ δ) (retained t s) * d^((m-(t+1))+(l-(t+1)))) := by
  let S := powersetCard (t+1) (univ : Finset (Fin m)) ×ˢ
    powersetCard (t+1) (univ : Finset (Fin l))
  let P (p : Finset (Fin m) × Finset (Fin l)) (x : Sample m l) := twoSquare t s x p.1 p.2
  have hcover (x : Sample m l) (hx : E x) : ∃ p ∈ S, P p x := by
    obtain ⟨I, J, h⟩ := hcore x hx
    refine ⟨(I,J), ?_, h⟩
    obtain ⟨hi, hj, _⟩ := h
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hi⟩,
      mem_powersetCard.mpr ⟨subset_univ _, hj⟩⟩
  have hp := pos_nonneg hρ' hδ
  have hn := neg_nonneg hρ' hδ
  refine (prob_mono hρ hp hn hcover).trans ((prob_exists_mem_le hρ hp hn S P).trans ?_)
  have hS : (S.card : ℝ) = (Nat.choose m (t+1) : ℝ) * Nat.choose l (t+1) := by
    simp only [S, card_product, card_powersetCard, card_univ, Fintype.card_fin, Nat.cast_mul]
  rw [← hS, ← nsmul_eq_mul]
  refine sum_le_card_nsmul S _ _ ?_
  intro p h
  obtain ⟨hi, hj⟩ := mem_product.mp h
  exact fixed_le hρ hρ' hδ hd p.1 p.2 (mem_powersetCard.mp hi).2 (mem_powersetCard.mp hj).2

/-- Each of the two exceptional probabilities is paid at the combined
base of the square and all missing tests. -/
theorem joint_le (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (hβ : 0 ≤ β)
    {E : Sample (t+a) (t+b) → Prop} (hcore : ∀ x, E x → ∃ I J, twoSquare t s x I J)
    (hbad : prob ρ (pos ρ δ) (neg ρ δ) (twoBad (n := t+1) ρ δ (β^(t+1)) s) ≤
      (γ * β^((a-1)+(b-1)))^(t+1))
    (hsq : prob ρ (pos ρ δ) (neg ρ δ) (retained t s) ≤ γ^(t+1)) :
    prob ρ (pos ρ δ) (neg ρ δ) E ≤
      ((Nat.choose (t+a) (t+1) : ℝ) * Nat.choose (t+b) (t+1)) *
        (3 * (γ * β^((a-1)+(b-1)))^(t+1)) := by
  refine (union_le hρ hρ' hδ (pow_nonneg hβ (t+1)) hcore).trans ?_
  rw [Nat.add_sub_add_left, Nat.add_sub_add_left]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (add_le_add (mul_le_mul_of_nonneg_left hbad (by norm_num))
    (mul_le_mul_of_nonneg_right hsq (by positivity))).trans_eq ?_
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (t+1)]
  ring

end FiniteMath.Boundary.OneSide.CoreTransfer
end
