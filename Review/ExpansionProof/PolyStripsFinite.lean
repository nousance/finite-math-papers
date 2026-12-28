module

public import Review.ExpansionProof.PolyStripsDefs
public import Review.ExpansionProof.FreshStrips
public import Review.ExpansionProof.Span

@[expose] public section

/-!
# Testing two fresh strips at two atom thresholds

Discard the unconditional exceptional squares for the exponential atom
threshold. For the remaining squares that fail the polynomial threshold,
charge the weaker exponential strip bound. For squares passing both tests,
charge the polynomial strip bound times the pair-free singular probability.
-/

noncomputable section
namespace FiniteMath.Boundary.Converse.PolyStrips

open Finset
open scoped Classical

variable {m l t s n : ℕ} {d e : ℝ}

def failure (x : Sample n n) : Prop := ¬full (mat x) ∧ pairFree x

def bad (d : ℝ) (s : ℕ) (x : Sample n n) : Prop :=
  failure x ∧ twoBad 0 0 d s x

private theorem failure.transposed {x : Sample n n} (h : failure x) : failure (transpose x) :=
  ⟨mt (full_iff_full_transpose x).mpr h.1, h.2.2, h.2.1⟩

theorem sigma_eq (n : ℕ) : sigma n 0 0 = prob 0 (1/2) (1/2) (failure (n := n)) := by
  simp only [sigma, pos, neg, sub_zero, add_zero, one_mul]
  rfl

private def either (P : Sample n n → Prop) (x : Sample n n) : Prop :=
  P x ∨ P (transpose x)

private theorem either_le (P : Sample n n → Prop) :
    prob 0 (1/2) (1/2) (either P) ≤ 2 * prob 0 (1/2) (1/2) P := by
  refine (prob_or_le le_rfl (by norm_num) (by norm_num) P (fun x => P (transpose x))).trans_eq ?_
  rw [prob_transpose P, two_mul]

private def pass (P : Sample (t+1) (t+1) → Prop) (d : ℝ) (s : ℕ)
    (Y : Sample (t+1) (t+1)) : Prop :=
  P Y ∧ (∃ u, normal Y u ∧ s < twoSupport u) ∧ ¬ twoBad 0 0 d s Y ∧
    (∃ v, normal (transpose Y) v ∧ s < twoSupport v) ∧ ¬ twoBad 0 0 d s (transpose Y)

private theorem strip {k : ℕ}
    (Y : Sample n n) (hex : ∃ u, normal Y u ∧ s < twoSupport u)
    (hgood : ¬twoBad 0 0 d s Y) :
    prob 0 (1/2) (1/2) (fun W : Sample n k => ∀ u, normal Y u → normal W u) ≤ d^k := by
  simpa only [pos, neg, sub_zero, add_zero, one_mul] using
    prob_fresh_normal_strip_le (δ := 0) (d := d) le_rfl (by norm_num) (by norm_num) Y k hex hgood

private theorem branch (hd : 0 ≤ d)
    (I : Finset (Fin m)) (J : Finset (Fin l)) (hi : I.card = t+1) (hj : J.card = t+1)
    (P : Sample (t+1) (t+1) → Prop) :
    prob 0 (1/2) (1/2) (fun x => twoSquare t s x I J ∧
      let Y := subSample (I.orderEmbOfFin hi) (J.orderEmbOfFin hj) x
      P Y ∧ ¬twoBad 0 0 d s Y ∧ ¬twoBad 0 0 d s (transpose Y)) ≤
      prob 0 (1/2) (1/2) P * d^((m-(t+1))+(l-(t+1))) := by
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
  let Q (Y : Sample (t+1) (t+1)) (W : Sample (t+1) (l-(t+1))) :=
    ∀ u, normal Y u → normal W u
  let R (Y : Sample (t+1) (t+1)) (W : Sample (t+1) (m-(t+1))) :=
    ∀ v, normal (transpose Y) v → normal W v
  have hp : (0 : ℝ) ≤ 1/2 := by norm_num
  have hcost (Y : Sample (t+1) (t+1)) (h : pass P d s Y) :
      prob 0 (1/2) (1/2) (Q Y) * prob 0 (1/2) (1/2) (R Y) ≤ d^((m-(t+1))+(l-(t+1))) := by
    obtain ⟨_, hu, hu', hv, hv'⟩ := h
    rw [pow_add, mul_comm]
    exact mul_le_mul (strip (transpose Y) hv hv') (strip Y hu hu')
      (prob_nonneg le_rfl hp hp _) (pow_nonneg hd _)
  refine le_trans ?_ ((prob_fresh_strips_le le_rfl hp hp (by norm_num)
    r.injective c.injective r'.injective c'.injective hrr hcc (pass P d s) Q R hcost).trans
      (mul_le_mul_of_nonneg_right (prob_mono le_rfl hp hp (fun _ h => h.1)) (pow_nonneg hd _)))
  apply prob_mono le_rfl hp hp
  rintro x ⟨⟨_, _, _, hu, hv, hl, hr⟩, hP, hn, hn'⟩
  exact ⟨⟨hP, hu, hn, hv, hn'⟩, fun u h j => hl u h (c' j), fun v h i => hr v h (r' i)⟩

/-- For one fixed square charge both orientations of the unconditional
atom exception. The first charged branch then requires failure of the
smaller threshold and the second requires only pair-free singularity. -/
theorem fixed_le (he : 0 ≤ e) (hd : 0 ≤ d) (I : Finset (Fin m)) (J : Finset (Fin l))
    (hi : I.card = t+1) (hj : J.card = t+1) :
    prob 0 (1/2) (1/2) (fun x => twoSquare t s x I J) ≤
      2 * prob 0 (1/2) (1/2) (twoBad (n := t+1) 0 0 e s) +
        (2 * prob 0 (1/2) (1/2) (bad (n := t+1) d s) * e^((m-(t+1))+(l-(t+1))) +
          sigma (t+1) 0 0 * d^((m-(t+1))+(l-(t+1)))) := by
  let sq (x : Sample m l) := subSample (I.orderEmbOfFin hi) (J.orderEmbOfFin hj) x
  let E := either (twoBad (n := t+1) 0 0 e s)
  let M (x : Sample m l) := twoSquare t s x I J ∧ either (bad d s) (sq x) ∧
    ¬ twoBad 0 0 e s (sq x) ∧ ¬ twoBad 0 0 e s (transpose (sq x))
  let G (x : Sample m l) := twoSquare t s x I J ∧ failure (sq x) ∧
    ¬ twoBad 0 0 d s (sq x) ∧ ¬ twoBad 0 0 d s (transpose (sq x))
  have hcover (x : Sample m l) (hx : twoSquare t s x I J) : E (sq x) ∨ M x ∨ G x := by
    by_cases h : E (sq x)
    · exact Or.inl h
    have hfail : failure (sq x) := by
      obtain ⟨_, _, hY, _⟩ := hx
      exact hY
    by_cases hm : either (bad d s) (sq x)
    · exact Or.inr (Or.inl ⟨hx, hm, not_or.mp h⟩)
    exact Or.inr (Or.inr ⟨hx, hfail, fun h => hm (Or.inl ⟨hfail, h⟩),
      fun h => hm (Or.inr ⟨hfail.transposed, h⟩)⟩)
  have hp : (0 : ℝ) ≤ 1/2 := by norm_num
  refine (prob_mono le_rfl hp hp hcover).trans ?_
  refine (prob_or_le le_rfl hp hp (fun x => E (sq x)) (fun x => M x ∨ G x)).trans ?_
  refine add_le_add ?_ ((prob_or_le le_rfl hp hp M G).trans ?_)
  · exact (prob_subSample (by norm_num) (I.orderEmbOfFin hi).injective
      (J.orderEmbOfFin hj).injective E).trans_le (either_le _)
  · rw [sigma_eq]
    exact add_le_add ((branch he I J hi hj (either (bad d s))).trans
      (mul_le_mul_of_nonneg_right (either_le _) (pow_nonneg he _))) (branch hd I J hi hj failure)

/-- The same two choices of spanning sets serve all three costs. -/
theorem union_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : 2 ≤ s) (he : 0 ≤ e) (hd : 0 ≤ d)
    (t : ℕ) :
    prob 0 (1/2) (1/2) (unbordered (m := t+a) (l := t+b) t s) ≤
      ((Nat.choose (t+a) (t+1) : ℝ) * Nat.choose (t+b) (t+1)) *
      (2 * prob 0 (1/2) (1/2) (twoBad (n := t+1) 0 0 e s) +
        (2 * prob 0 (1/2) (1/2) (bad (n := t+1) d s) * e^((a-1)+(b-1)) +
          sigma (t+1) 0 0 * d^((a-1)+(b-1)))) := by
  let S := powersetCard (t+1) (univ : Finset (Fin (t+a))) ×ˢ
    powersetCard (t+1) (univ : Finset (Fin (t+b)))
  let P (p : Finset (Fin (t+a)) × Finset (Fin (t+b))) (x : Sample (t+a) (t+b)) :=
    twoSquare t s x p.1 p.2
  have hcover (x : Sample (t+a) (t+b)) (hx : unbordered t s x) : ∃ p ∈ S, P p x := by
    obtain ⟨I, J, h⟩ := exists_twoSquare (by omega) (by omega) hs x hx
    refine ⟨(I,J), ?_, h⟩
    obtain ⟨hi, hj, _⟩ := h
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hi⟩,
      mem_powersetCard.mpr ⟨subset_univ _, hj⟩⟩
  have hp : (0 : ℝ) ≤ 1/2 := by norm_num
  refine (prob_mono le_rfl hp hp hcover).trans ((prob_exists_mem_le le_rfl hp hp S P).trans ?_)
  have hS : (S.card : ℝ) = (Nat.choose (t+a) (t+1) : ℝ) * Nat.choose (t+b) (t+1) := by
    simp only [S, card_product, card_powersetCard, card_univ, Fintype.card_fin, Nat.cast_mul]
  rw [← hS, ← nsmul_eq_mul]
  refine sum_le_card_nsmul S _ _ ?_
  intro p h
  obtain ⟨hi, hj⟩ := mem_product.mp h
  simpa only [Nat.add_sub_add_left] using!
    fixed_le (s := s) he hd p.1 p.2 (mem_powersetCard.mp hi).2 (mem_powersetCard.mp hj).2

end FiniteMath.Boundary.Converse.PolyStrips
end
