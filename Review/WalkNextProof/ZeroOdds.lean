module

public import Review.WalkNextProof.Equal

@[expose] public section

/-!
# Equality in the variable probability bound with zero odds

The retained labels still give a correlated pair when the normalised minimum is
strictly above one. At or below one, the all-stay word already forces the maximal
fair mass. The maximal affine fibers then determine all equality cases.
-/

noncomputable section
namespace FiniteMath.WalkNext

open Finset
open scoped Classical
open LazyWalk LazyWalk.Exact

variable {I N : Type} [Fintype I] [Fintype N] {u : I → ℝ}

/-- A version of `forced` allowing zeros. If the parity rank is full, paying
for a singleton from the spare labels forces each retained log cost to vanish.
This contradicts a normalised minimum greater than one. -/
theorem forced_of_one_lt_low (A : Matrix N I ℚ) (b : N → ℚ)
    (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1/30) (hk : 0 < A.rank)
    (ha : A.rank < Fintype.card I) (hm : 0 < signMass A b)
    (hrev : oddsW u A.col ≤ 2^A.rank * signMass A b * low u (Fintype.card I - A.rank))
    (hcost : 1 < low u (Fintype.card I - A.rank)) :
    ∃ i j, i ≠ j ∧ 14/100 < |condPair A b i j| := by
  obtain ⟨a, r, n, e, D, hrel, hr, hE, hF, hD, _⟩ := relative_blocks A
  have hl := exchange_rank_le a e hF D hD
  have hd := parityRank_le_residual_rank hrel e
  obtain ⟨S, hS, hrest, hvis⟩ := fair_visible A a e hrel hE hF D hD
  have hcard : Fintype.card I = A.rank + r + n := by
    rw [← Fintype.card_congr e]; simp [add_assoc]
  have hB : 0 < 2^A.rank * signMass A b := by positivity
  have hvis := hvis b u h0 h1
  have hSL : ∏ i ∈ S, (1 + 2 * u i) ≤ low u (Fintype.card I - A.rank) :=
    le_of_mul_le_mul_left (hvis.trans hrev) hB
  by_contra! hsmall
  obtain ⟨T, hT, hatom⟩ := visible_atom A b e h0 h1 hm hrev
  have hinj : Function.Injective (rest e) :=
    e.injective.comp (Sum.inr_injective.comp Sum.inr_injective)
  let σ : I → ℝ := fun i => Real.log (1 + 2 * u i)
  let X := S \ T.image (rest e)
  have hTS : T.image (rest e) ⊆ S := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact hrest j
  have hX : X.card ≤ (A.rank - (r - parityRank a e)) * 3 +
      2 * ((residual A e).rank - parityRank a e) := by
    have : X.card = S.card - T.card := by
      rw [card_sdiff_of_subset hTS, card_image_of_injective _ hinj]
    omega
  have hSa : S.card + (r - parityRank a e) = Fintype.card I - A.rank := by omega
  have hlow := low_pos h0 (a := Fintype.card I - A.rank) (Nat.sub_le _ _)
  have hSlog : ∑ i ∈ S, σ i ≤ Real.log (low u (Fintype.card I - A.rank)) := by
    rw [← log_prod_cost h0]
    exact Real.log_le_log (prod_pos fun i _ => by have := h0 i; positivity) hSL
  have pay (J : Finset I) (hJ : J ⊆ S) (hc : J.card ≤ A.rank - (r - parityRank a e)) :
      Real.log (low u (Fintype.card I - A.rank)) ≤ ∑ i ∈ S, σ i - (∑ i ∈ J, σ i) / 2 +
        ((r - parityRank a e : ℕ) : ℝ) / 450 := by
    rw [← hSa]
    exact pay_log h0 h1 hJ (by omega) (by omega)
  have hzero := pay ∅ (empty_subset _) (Nat.zero_le _)
  rw [sum_empty] at hzero
  have hlt : parityRank a e < r := by
    by_contra! hge
    have he : r - parityRank a e = 0 := by omega
    have hz (i : I) (hi : i ∈ S) : σ i = 0 := by
      have hi' := pay {i} (singleton_subset_iff.mpr hi) (by rw [card_singleton]; omega)
      rw [sum_singleton, he, Nat.cast_zero] at hi'
      have hn : 0 ≤ σ i := (log_cost (h0 i) (h1 i)).1
      linarith
    rw [sum_eq_zero hz, he, Nat.cast_zero] at hzero
    linarith [Real.log_pos hcost]
  have hcover := cover_sum (S := S) (g := σ) (m := A.rank - (r - parityRank a e))
    (δ := ((r - parityRank a e : ℕ) : ℝ) / 225)
    (fun i => (log_cost (h0 i) (h1 i)).2.1)
    (fun J hJ hc => by have := pay J hJ hc; linarith)
    (2 * ((residual A e).rank - parityRank a e)) 3 X sdiff_subset hX
  have hP : 0 < ∏ j ∈ T, (1 + 2 * u (rest e j)) :=
    prod_pos fun j _ => by have := h0 (rest e j); positivity
  refine weak_pairs_false A b a e hrel hE hF hm (div_pos hlow hP) hatom hlt ?_ hsmall
  rw [Real.log_div hlow.ne' hP.ne', Real.log_prod fun j _ => by
    have := h0 (rest e j); positivity]
  have hsum : ∑ i ∈ X, σ i + ∑ j ∈ T, σ (rest e j) = ∑ i ∈ S, σ i := by
    rw [← sum_image hinj.injOn]
    exact sum_sdiff hTS
  push_cast [Nat.cast_sub hl, Nat.cast_sub hd] at hcover hzero
  have hsum' : ∑ j ∈ T, Real.log (1 + 2 * u (rest e j)) = ∑ i ∈ S, σ i - ∑ i ∈ X, σ i := by
    rw [← hsum]; simp only [σ]; ring
  rw [hsum']
  linarith

/-- Induction on the number of columns. A rank-preserving merge would be too
expensive in fair mass. A rank drop preserves the scaled fair mass. -/
theorem maximal_of_reverse (b : N → ℚ) (n : ℕ) :
    ∀ {I : Type} [Fintype I] (A : Matrix N I ℚ) (u : I → ℝ),
    (∀ i, 0 ≤ u i) → (∀ i, u i ≤ 1/30) → Fintype.card I = n →
    oddsW u A.col ≤ 2^A.rank * signMass A b * low u (Fintype.card I - A.rank) →
    2^A.rank * signMass A b = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro I _ A u h0 h1 hn hrev
    have hbase := (one_le_odds h0 A).trans hrev
    refine le_antisymm (fair_le_one A b) ?_
    have hm : 0 < signMass A b := by
      refine (signMass_nonneg A b).lt_of_ne fun h => ?_
      rw [← h, mul_zero, zero_mul] at hbase
      exact one_pos.not_ge hbase
    rcases le_or_gt (low u (Fintype.card I - A.rank)) 1 with h | hcost
    · exact hbase.trans (mul_le_of_le_one_right (by positivity) h)
    have ha : A.rank < Fintype.card I := by
      by_contra! h
      rw [Nat.sub_eq_zero_of_le h, low_zero] at hcost
      exact lt_irrefl _ hcost
    rcases Nat.eq_zero_or_pos A.rank with hz | hk
    · exact (le_mul_iff_one_le_left (zero_lt_one.trans hcost)).mp
        ((rank_zero_low A u hz).trans hrev)
    obtain ⟨i, j, hij, hc⟩ := forced_of_one_lt_low A b h0 h1 hk ha hm hrev hcost
    obtain ⟨R, inst, q, hi, hj⟩ := Merge.order_exists hij
    obtain ⟨same, hg⟩ := oriented A b hm q (by rw [hi, hj]; exact hc)
    let B := Merge.combine A q (Merge.direction same)
    have hcard := Merge.card_formula q
    have hW : oddsW (merged u q) B.col ≤ oddsW u A.col := odds_combine h0 A q same
    have h2 := merged_nonneg h0 q
    have h3 := merged_le h0 h1 q
    rcases Merge.rank_cases A q (Merge.direction same) with hr | hr
    · exfalso
      change B.rank = A.rank at hr
      have hs := low_split h0 h1 q (a := Fintype.card (Option R) - B.rank) (Nat.sub_le _ _)
      rw [show Fintype.card (Option R) - B.rank + 1 = Fintype.card I - A.rank by omega] at hs
      have ht := ((bound B b h2 h3).trans hW).trans (hrev.trans
        (mul_le_mul_of_nonneg_left hs (by positivity)))
      rw [← hr, ← mul_assoc, mul_assoc (2^B.rank) (signMass A b)] at ht
      have hl := low_pos h2 (a := Fintype.card (Option R) - B.rank) (Nat.sub_le _ _)
      have hu := le_of_mul_le_mul_left (le_of_mul_le_mul_right ht hl) (by positivity)
      linarith
    · change A.rank = B.rank + 1 at hr
      have hd : signMass B b = 2 * signMass A b :=
        Merge.double_of_drop A q same b (by change B.rank < A.rank; omega)
          (lt_trans (by positivity) hg)
      have hM : 2^B.rank * signMass B b = 2^A.rank * signMass A b := by
        rw [hd, hr, pow_succ]; ring
      have hl := low_join (u := u) q (a := Fintype.card (Option R) - B.rank) (Nat.sub_le _ _)
      rw [show Fintype.card (Option R) - B.rank = Fintype.card I - A.rank by omega] at hl
      rw [← hM]
      refine (ih (Fintype.card (Option R)) (by omega) B _ h2 h3 rfl ?_).ge
      rw [hM, show Fintype.card (Option R) - B.rank = Fintype.card I - A.rank by omega]
      exact hW.trans (hrev.trans (mul_le_mul_of_nonneg_left hl (by positivity)))

/-- Equality forces maximal fair mass for every rank, even with zero probabilities. -/
theorem maximal_fair_of_equality {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hle : ∀ i, p i ≤ 1/32)
    (A : Matrix N I ℚ) (b : N → ℝ)
    (he : 2^A.rank * fairMass A b * least p (Fintype.card I - A.rank) = lazyMassv p A) :
    2^A.rank * fairMass A b = 1 := by
  rw [equality_iff_odds hle] at he
  have h0 : ∀ i, 0 ≤ ratio (p i) := fun i => ratio_nonneg (hp i) (hle i)
  have hm : 0 < fairMass A b := by
    refine (fairMass_nonneg A b).lt_of_ne fun h => ?_
    rw [← h, mul_zero, zero_mul] at he
    linarith [one_le_odds h0 A]
  obtain ⟨c, _, hc⟩ := fairMass_real hm
  rw [hc] at he ⊢
  exact maximal_of_reverse c _ A _ h0 (fun i => ratio_le (hle i)) rfl he.ge

/-! ### Classification of the affine fibers -/

section Pins

variable {B : Type} [Fintype B] {f : I → Option B} {e : I → Bool}
  {A : Matrix N I ℚ} {b : N → ℝ} {p : I → ℝ}

omit [Fintype N] in
/-- Assign all pins to a chosen block. If its odds product were positive,
the resulting partition would have strictly smaller cost. -/
theorem fib_zero_of_pin (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1/30)
    (hf : Fills f) {j : I} (hj : f j = none)
    (hmin : low u (Fintype.card B) = ∏ d, (1 + 2 * fib u f (some d))) (c : B) :
    fib u f (some c) = 0 := by
  by_contra hne
  have hpos := (fib_nonneg h0 f (some c)).lt_of_ne (Ne.symm hne)
  have hpin : fib u f none < 1 :=
    (fib_le h0 h1 hj).trans_lt ((h1 j).trans_lt (by norm_num))
  let g : I → B := fun i => (f i).getD c
  have hg : Function.Surjective g := fun d => by
    obtain ⟨i, hi⟩ := hf d
    exact ⟨i, by simp [g, hi]⟩
  have he (d : B) : fib u g d =
      fib u f (some d) * (if d = c then fib u f none else 1) := by
    by_cases hd : d = c
    · subst d
      rw [ite_eq_left rfl, fib, fib, fib, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      cases hi : f i <;> simp [g, hi]
    · rw [ite_eq_right hd, mul_one, fib, fib]
      refine prod_congr rfl fun i _ => ?_
      cases hi : f i <;> simp [g, hi, Ne.symm hd]
  have hlt : fib u g c < fib u f (some c) := by
    rw [he, ite_eq_left rfl]
    exact mul_lt_of_lt_one_right hpos hpin
  have hl := low_le (u := u) hg rfl (Fintype.card_pos_iff.mpr ⟨c⟩)
  rw [hmin, lab] at hl
  refine hl.not_gt (prod_lt_prod₀ (fun d _ => ?_) (fun d _ => ?_) ⟨c, mem_univ c, ?_⟩)
  · have := fib_nonneg h0 g d
    positivity
  · by_cases hd : d = c
    · subst d; linarith
    · rw [he, ite_eq_right hd, mul_one]
  · linarith

omit [Fintype N] in
theorem one_le_low (h0 : ∀ i, 0 ≤ u i) {a : ℕ} (hn : a ≤ Fintype.card I) :
    1 ≤ low u a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [low_zero]
  obtain ⟨g, _, hg⟩ := low_exists u ha hn
  rw [← hg, lab]
  calc
    1 = ∏ _ : Fin a, (1 : ℝ) := prod_const_one.symm
    _ ≤ _ := prod_le_prod₀ (fun _ _ => zero_le_one) fun c _ => by
      linarith [fib_nonneg h0 g c]

omit [Fintype N] in
/-- A fiber without pins contains zero and is a kernel of signed copies. -/
theorem copies_of_no_pin (hf : Fills f) (hb : ∀ x, Solves A b x ↔ Obeys f e x)
    (hnp : ∀ i, f i ≠ none) :
    b = 0 ∧ ∃ P, KernelCopies A P e := by
  have h0 : Solves A b (fun _ => 0) := (hb _).mpr
    ⟨fun i hi => (hnp i hi).elim, fun _ _ _ _ => by simp⟩
  have hz : b = 0 := funext fun j => by simpa using (h0 j).symm
  subst b
  choose g hg using fun i => Option.ne_none_iff_exists'.mp (hnp i)
  have hfg : f = fun i => some (g i) := funext hg
  subst f
  have hgs : Function.Surjective g := fun c => by
    obtain ⟨i, hi⟩ := hf c
    exact ⟨i, Option.some.inj hi⟩
  refine ⟨rfl, ofLabel g hgs, fun x => ?_⟩
  rw [hb]
  constructor
  · rintro ⟨_, hx⟩ C hC i hi j hj
    obtain ⟨c, _, rfl⟩ := mem_image.mp (ofLabel_parts hgs ▸ hC)
    exact hx i j (congrArg some ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
      (Option.some_ne_none _)
  · intro hx
    refine ⟨fun _ hi => absurd hi (Option.some_ne_none _), fun i j hij _ => ?_⟩
    refine hx (univ.filter fun l => g l = g i) ?_ i (by simp) j ?_
    · rw [ofLabel_parts]; exact mem_image_of_mem _ (mem_univ _)
    · exact mem_filter.mpr ⟨mem_univ _, (Option.some.inj hij).symm⟩

/-- The full real affine fiber has at least one pin, labelled `none`. Each
of the n − rank signed blocks has a coordinate of probability zero. -/
def PinnedZeroBlocks (p : I → ℝ) (A : Matrix N I ℚ) (b : N → ℝ) : Prop :=
  ∃ (f : I → Option (Fin (Fintype.card I - A.rank))) (e : I → Bool),
    (∀ x, Solves A b x ↔ Obeys f e x) ∧
    (∃ j, f j = none) ∧ ∀ c, ∃ i, f i = some c ∧ p i = 0

/-- At equality, the presence of a pin forces a zero in every block. -/
theorem pinned_of_minimum (hp : ∀ i, 0 ≤ p i) (hle : ∀ i, p i ≤ 1/32)
    (hf : Fills f) (hb : ∀ x, Solves A b x ↔ Obeys f e x)
    {j : I} (hj : f j = none) (hm : least p (Fintype.card I - A.rank) = lazyMassv p A) :
    PinnedZeroBlocks p A b := by
  have hk := rank_blocks hf hb
  have hcard : Fintype.card B = Fintype.card I - A.rank := by omega
  rw [← hcard, least_odds hle (by omega), lazyMassv_odds hle, odds_blocks hf hb] at hm
  have hmin := mul_left_cancel₀ (stay_pos hle).ne' hm
  let E : B ≃ Fin (Fintype.card I - A.rank) := Fintype.equivFinOfCardEq hcard
  refine ⟨fun i => (f i).map E, e, fun x => ?_, ⟨j, by simp [hj]⟩, fun d => ?_⟩
  · rw [hb]
    simp only [Obeys, Copies, Option.map_eq_none_iff, (Option.map_injective E.injective).eq_iff,
      ne_eq]
  · obtain ⟨c, rfl⟩ := E.surjective d
    have hz := fib_zero_of_pin (fun i => ratio_nonneg (hp i) (hle i))
      (fun i => ratio_le (hle i)) hf hj hmin c
    obtain ⟨i, _, hi⟩ := prod_eq_zero_iff.mp hz
    split at hi
    · next hi' =>
      change ratio (p i) = 0 at hi
      exact ⟨i, by simp [hi'], by rw [← ratio_mul (hle i), hi, mul_zero]⟩
    · exact one_ne_zero hi |>.elim

/-- Conversely, each block contributes one in odds, and so does the minimum. -/
theorem equality_of_pinned (hp : ∀ i, 0 ≤ p i) (hle : ∀ i, p i ≤ 1/32)
    (h : PinnedZeroBlocks p A b) :
    2^A.rank * fairMass A b * least p (Fintype.card I - A.rank) = lazyMassv p A := by
  obtain ⟨g, e, hb, _, hz⟩ := h
  have hf : Fills g := fun c => by
    obtain ⟨i, hi, _⟩ := hz c
    exact ⟨i, hi⟩
  have hW : oddsW (fun i => ratio (p i)) A.col = 1 := by
    rw [odds_blocks hf hb]
    refine prod_eq_one fun c _ => ?_
    obtain ⟨i, hi, hpi⟩ := hz c
    have hzero : fib (fun i => ratio (p i)) g (some c) = 0 :=
      prod_eq_zero (mem_univ i) (by simp [hi, hpi, ratio])
    rw [hzero, mul_zero, add_zero]
  have h0 : ∀ i, 0 ≤ ratio (p i) := fun i => ratio_nonneg (hp i) (hle i)
  have hle' := odds_real A b h0 (fun i => ratio_le (hle i))
  rw [equality_iff_odds hle]
  refine le_antisymm hle' ?_
  rw [fair_blocks hf hb, one_mul, hW]
  exact one_le_low h0 (Nat.sub_le _ _)

end Pins

/-- For positive kernel dimension, the complete equality classification at
probabilities in [0, 1/32], including any number of zero entries. -/
theorem variable_equality_nonneg {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hle : ∀ i, p i ≤ 1/32)
    (A : Matrix N I ℚ) (b : N → ℝ) (ha : A.rank < Fintype.card I) :
    2^A.rank * fairMass A b * least p (Fintype.card I - A.rank) = lazyMassv p A ↔
      (b = 0 ∧ ∃ P e, (P.parts.card = Fintype.card I - A.rank ∧
        total p P = least p (Fintype.card I - A.rank)) ∧ KernelCopies A P e) ∨
      PinnedZeroBlocks p A b := by
  constructor
  · intro he
    have hm := maximal_fair_of_equality hp hle A b he
    rw [hm, one_mul] at he
    have hpos : 0 < fairMass A b := by
      refine (fairMass_nonneg A b).lt_of_ne fun h => ?_
      rw [← h, mul_zero] at hm
      exact zero_ne_one hm
    obtain ⟨c, rfl, hc⟩ := fairMass_real hpos
    rw [hc] at hm
    obtain ⟨B, _, f, e, hf, hb⟩ := blocks_of_full A c hm
    by_cases hj : ∃ j, f j = none
    · obtain ⟨j, hj⟩ := hj
      exact Or.inr (pinned_of_minimum hp hle hf hb hj he)
    · obtain ⟨hz, P, hK⟩ := copies_of_no_pin hf hb (not_exists.mp hj)
      obtain ⟨hk, _, hT⟩ := copies_values hle hK
      exact Or.inl ⟨hz, P, e, ⟨by omega, hT.symm.trans he.symm⟩, hK⟩
  · rintro (⟨rfl, P, e, ⟨_, hT⟩, hK⟩ | h)
    · obtain ⟨_, hm, hZ⟩ := copies_values hle hK
      rw [hm, one_mul, hZ, hT]
    · exact equality_of_pinned hp hle h

end FiniteMath.WalkNext
