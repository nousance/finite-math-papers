module

public import Review.WalkNextProof.Rank

@[expose] public section

/-!
# The next values

At the largest fair mass the score is a product with a factor c for each pin and a factor
t_j = α^(j−1)/(q^j + 2p^j) for a block of size j. The inequalities between these factors
leave three shapes with a score of at least c.
-/

noncomputable section
namespace FiniteMath.WalkNext

open Finset Matrix
open scoped Classical
open LazyWalk LazyWalk.Exact
open WalkExtra (unit unit_sq unit_ne)

variable {I N B : Type} [Fintype I] {p : ℝ}

def score (p : ℝ) (A : Matrix N I ℚ) (b : N → ℝ) : ℝ :=
  (2 * alpha p)^A.rank * fairMass A b / lazyMassv (fun _ => p) A

def pinScore (p : ℝ) : ℝ := alpha p / (1 - 2*p)

/-- The factor of a block of size j. -/
def blockScore (p : ℝ) (j : ℕ) : ℝ := alpha p ^ (j-1) / same p j

theorem pinScore_bounds (hp : 0 < p) (hle : p ≤ 1/32) : 0 < pinScore p ∧ pinScore p < 1 := by
  have hq : 0 < 1 - 2*p := by linarith
  refine ⟨div_pos (alpha_pos p) hq, ?_⟩
  rw [pinScore, div_lt_one hq]
  unfold alpha; nlinarith

theorem blockScore_pos (hp : 0 < p) (hle : p ≤ 1/32) (j : ℕ) : 0 < blockScore p j :=
  div_pos (pow_pos (alpha_pos p) _) (same_pos hp.le hle j)

theorem blockScore_one (p : ℝ) : blockScore p 1 = 1 := by
  rw [blockScore, same_one]; simp

theorem blockScore_two (p : ℝ) : blockScore p 2 = 1 := by
  rw [blockScore, same_two]; simp [(alpha_pos p).ne']

theorem blockScore_le_one (hp : 0 < p) (hle : p ≤ 1/32) {j : ℕ} (hj : 1 ≤ j) :
    blockScore p j ≤ 1 ∧ (3 ≤ j → blockScore p j < 1) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h := alpha_pow_le hp.le hle i
  have hs := same_pos hp.le hle (i+1)
  rw [blockScore, div_le_one hs, div_lt_one hs, Nat.add_sub_cancel]
  exact ⟨h.1, fun h3 => h.2 hp (by omega)⟩

theorem blockScore_anti (hp : 0 < p) (hle : p ≤ 1/32) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    blockScore p j ≤ blockScore p i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    refine le_trans ?_ ih
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (hi.trans hj)
    have h := (same_step hp.le hle l).1
    have h1 := same_pos hp.le hle (l+1)
    have h2 := same_pos hp.le hle (l+2)
    have ha := alpha_pos p
    rw [blockScore, blockScore, Nat.add_sub_cancel, Nat.add_sub_cancel,
      div_le_div_iff₀ h2 h1, pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)

theorem triple_gt_pin (hp : 0 < p) (hle : p ≤ 1/32) : pinScore p < blockScore p 3 := by
  have hq : 0 < 1 - 2*p := by linarith
  have ha := alpha_pos p
  rw [pinScore, blockScore, div_lt_div_iff₀ hq (same_pos hp.le hle 3), pow_succ, pow_one,
    mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ ha
  have key : alpha p * (1 - 2*p) - same p 3 = 2 * p^2 * (1 - 3*p) := by unfold same alpha; ring
  have : 0 < 2 * p^2 * (1 - 3*p) := by
    have : 0 < 1 - 3*p := by linarith
    positivity
  linarith

theorem four_lt_pin (hp : 0 < p) (hle : p ≤ 1/32) : blockScore p 4 < pinScore p := by
  have hq : 0 < 1 - 2*p := by linarith
  have ha := alpha_pos p
  rw [pinScore, blockScore, div_lt_div_iff₀ (same_pos hp.le hle 4) hq,
    show alpha p^(4-1) * (1 - 2*p) = alpha p * (alpha p^2 * (1 - 2*p)) by ring]
  refine mul_lt_mul_of_pos_left ?_ ha
  have key : same p 4 - alpha p^2 * (1 - 2*p) =
      2*p*((1 - 2*p)^3 * (1 - 4*p) - p^3 * (1 - 4*p)) := by unfold same alpha; ring
  have h1 : p^3 < (1 - 2*p)^3 := pow_lt_pow_left₀ (by linarith) hp.le (by norm_num)
  have h2 : 0 < 1 - 4*p := by linarith
  have h3 := mul_lt_mul_of_pos_right h1 h2
  have : 0 < 2*p*((1 - 2*p)^3 * (1 - 4*p) - p^3 * (1 - 4*p)) :=
    mul_pos (by positivity) (by linarith)
  linarith

theorem two_triples_lt_pin (hp : 0 < p) (hle : p ≤ 1/32) :
    blockScore p 3 * blockScore p 3 < pinScore p := by
  have hq : 0 < 1 - 2*p := by linarith
  have ha := alpha_pos p
  have hs := same_pos hp.le hle 3
  rw [pinScore, blockScore, div_mul_div_comm, div_lt_div_iff₀ (mul_pos hs hs) hq,
    show alpha p^(3-1) * alpha p^(3-1) * (1 - 2*p) = alpha p * (alpha p^3 * (1 - 2*p)) by ring]
  refine mul_lt_mul_of_pos_left ?_ ha
  have key : same p 3 * same p 3 - alpha p^3 * (1 - 2*p) =
      2*p*(1 - 2*p)^5 * (1 - 5*p) + 4 * p^3 * (1 - 2*p)^3 * (1 - 3*p) +
        4 * p^6 * (1 - 2 * (1 - 2*p)) := by unfold same alpha; ring
  have h1 : 0 < 1 - 5*p := by linarith
  have h2 : 0 < 1 - 3*p := by linarith
  have h3 : p^3 ≤ (1 - 2*p)^3 := pow_le_pow_left₀ hp.le (by linarith) 3
  have h4 : 0 < 2*p*(1 - 2*p)^5 * (1 - 5*p) := by positivity
  have h5 : 4 * p^6 * 1 ≤ 4 * p^3 * (1 - 2*p)^3 * 1 := by
    have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 * p^3)
    calc
      _ = 4 * p^3 * p^3 := by ring
      _ ≤ _ := by linarith
  have h6 : 0 ≤ 4 * p^3 * (1 - 2*p)^3 * (1 - 3*p) - 4 * p^6 * (1 - 4*p) := by
    have h7 : 0 ≤ 4 * p^6 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h5 h2.le, mul_nonneg h7 hp.le]
  nlinarith [mul_nonneg (by positivity : 0 ≤ 4 * p^6) (by linarith : 0 ≤ 1 - 4*p)]

/-! ### The score of a system of blocks -/

def number (f : I → Option B) (c : Option B) : ℕ := (univ.filter fun i => f i = c).card

theorem number_pos {f : I → Option B} (hf : Fills f) (c : B) : 1 ≤ number f (some c) := by
  obtain ⟨i, hi⟩ := hf c
  exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩

theorem number_total [Fintype B] (f : I → Option B) :
    number f none + ∑ c, number f (some c) = Fintype.card I := by
  have h := card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) fun _ _ => mem_univ _
  rw [card_univ, Fintype.sum_option] at h
  exact h.symm

theorem fib_const (v : ℝ) (f : I → Option B) (c : Option B) :
    fib (fun _ => v) f c = v ^ number f c := by
  rw [fib, number, ← prod_const, prod_filter]
  refine prod_congr rfl fun i _ => ?_
  congr

variable [Fintype N] [Fintype B] {A : Matrix N I ℚ} {b : N → ℝ} {f : I → Option B}
  {e : I → Bool}

theorem rank_numbers (hf : Fills f) (h : ∀ x, Solves A b x ↔ Obeys f e x) :
    A.rank = number f none + ∑ c, (number f (some c) - 1) := by
  have h1 := rank_blocks hf h
  have h2 := number_total f
  have h3 : ∑ c, (number f (some c) - 1) + Fintype.card B = ∑ c, number f (some c) := by
    rw [← card_univ, card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl fun c _ => Nat.sub_add_cancel (number_pos hf c)
  omega

omit [Fintype N] in
theorem lazy_numbers (hle : p ≤ 1/32) (hf : Fills f)
    (h : ∀ x, Solves A b x ↔ Obeys f e x) :
    lazyMassv (fun _ => p) A = (1 - 2*p)^number f none * ∏ c, same p (number f (some c)) := by
  rw [lazyMassv_odds fun _ => hle, odds_blocks hf h, prod_const, card_univ, ← number_total f,
    pow_add, mul_assoc]
  congr 1
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun c _ => ?_
  rw [fib_const, mul_add, mul_one, mul_left_comm, ← mul_pow, ratio_mul hle, same]

theorem score_numbers (hle : p ≤ 1/32) (hf : Fills f)
    (h : ∀ x, Solves A b x ↔ Obeys f e x) :
    score p A b = pinScore p ^ number f none * ∏ c, blockScore p (number f (some c)) := by
  have hfair := fair_blocks hf h
  rw [score, mul_pow, mul_right_comm, hfair, one_mul, lazy_numbers hle hf h,
    rank_numbers hf h, pow_add, ← prod_pow_eq_pow_sum, pinScore, div_pow]
  simp only [blockScore]
  rw [prod_div_distrib, div_mul_div_comm]

/-- The numbers of blocks of size 2 and 3 decide the rank and the score. -/
theorem small_blocks (hle : p ≤ 1/32) (hf : Fills f)
    (h : ∀ x, Solves A b x ↔ Obeys f e x) (h3 : ∀ c, number f (some c) ≤ 3) :
    A.rank = number f none + (univ.filter fun c => number f (some c) = 2).card +
        2 * (univ.filter fun c => number f (some c) = 3).card ∧
      score p A b = pinScore p ^ number f none *
        blockScore p 3 ^ (univ.filter fun c => number f (some c) = 3).card := by
  constructor
  · rw [rank_numbers hf h, add_assoc]
    congr 1
    rw [card_filter, card_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    have := h3 c
    have := number_pos hf c
    split <;> split <;> omega
  · rw [score_numbers hle hf h, ← prod_const, prod_filter]
    congr 1
    refine prod_congr rfl fun c _ => ?_
    have := h3 c
    have := number_pos hf c
    split
    · next hc => rw [hc]
    · rcases show number f (some c) = 1 ∨ number f (some c) = 2 by omega with hc | hc
      · rw [hc, blockScore_one]
      · rw [hc, blockScore_two]

/-- A score of at least c leaves few pins and small blocks. -/
theorem large_score_shape (hp : 0 < p) (hle : p ≤ 1/32) (hf : Fills f)
    (h : ∀ x, Solves A b x ↔ Obeys f e x) (hs : pinScore p ≤ score p A b) :
    (∀ c, number f (some c) ≤ 3) ∧
      number f none + (univ.filter fun c => number f (some c) = 3).card ≤ 1 := by
  obtain ⟨hc0, hc1⟩ := pinScore_bounds hp hle
  rw [score_numbers hle hf h] at hs
  have ht0 (c : B) : 0 ≤ blockScore p (number f (some c)) := (blockScore_pos hp hle _).le
  have ht1 (c : B) : blockScore p (number f (some c)) ≤ 1 :=
    (blockScore_le_one hp hle (number_pos hf c)).1
  have hP0 : 0 ≤ ∏ c, blockScore p (number f (some c)) := prod_nonneg fun c _ => ht0 c
  have hP1 : ∏ c, blockScore p (number f (some c)) ≤ 1 :=
    prod_le_one₀ (fun c _ => ht0 c) fun c _ => ht1 c
  have hpow : pinScore p ^ number f none ≤ 1 := pow_le_one₀ hc0.le hc1.le
  have h3 : ∀ c, number f (some c) ≤ 3 := by
    intro c
    by_contra! h4
    have h5 := prod_le_one_entry (g := fun c => blockScore p (number f (some c))) ht0 ht1 c
    have h6 := (blockScore_anti hp hle (by norm_num) h4).trans_lt (four_lt_pin hp hle)
    have h7 := mul_le_of_le_one_left hP0 hpow
    linarith
  refine ⟨h3, ?_⟩
  rw [← score_numbers hle hf h, (small_blocks hle hf h h3).2] at hs
  have hT0 := blockScore_pos hp hle 3
  have hT1 := (blockScore_le_one hp hle (j := 3) (by norm_num)).2 le_rfl
  generalize number f none = s at hs hpow ⊢
  generalize (univ.filter fun c => number f (some c) = 3).card = t at hs ⊢
  have hTpow : blockScore p 3 ^ t ≤ 1 := pow_le_one₀ hT0.le hT1.le
  by_contra! hst
  rcases Nat.eq_zero_or_pos s with rfl | hs1
  · have h5 := pow_le_pow_of_le_one hT0.le hT1.le (show 2 ≤ t by omega)
    have := two_triples_lt_pin hp hle
    rw [pow_zero, one_mul] at hs
    rw [sq] at h5
    linarith
  · have h5 := pow_le_pow_of_le_one hc0.le hc1.le hs1
    rw [pow_one] at h5
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have h6 := pow_le_pow_of_le_one hc0.le hc1.le (show 2 ≤ s by omega)
      rw [pow_zero, mul_one] at hs
      nlinarith
    · have h6 := pow_le_pow_of_le_one hT0.le hT1.le ht
      rw [pow_one] at h6
      have h7 := mul_le_mul h5 h6 (by positivity) hc0.le
      nlinarith

omit [Fintype B] [Fintype N] in
theorem target_zero (h : ∀ x, Solves A b x ↔ Obeys f e x) (h0 : number f none = 0) : b = 0 := by
  have : Obeys f e fun _ => 0 := by
    refine ⟨fun i hi => ?_, fun i j _ _ => by simp⟩
    have := card_eq_zero.mp h0
    exact absurd (mem_filter.mpr ⟨mem_univ i, hi⟩) (by rw [this]; exact notMem_empty i)
  have h2 := (h _).mpr this
  funext j
  rw [← h2 j]; simp

omit [Fintype B] [Fintype N] in
theorem target_ne_zero (h : ∀ x, Solves A b x ↔ Obeys f e x) (h0 : number f none ≠ 0) :
    b ≠ 0 := by
  rintro rfl
  obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
  exact no_pins h i (mem_filter.mp hi).2

omit [Fintype B] [Fintype N] in
theorem lazy_const (hle : p ≤ 1/32) (A : Matrix N I ℚ) :
    lazyMassv (fun _ => p) A = lazyMass p A := by
  rw [lazyMass_odds hle, lazyMassv_odds fun _ => hle, prod_const, card_univ]

omit [Fintype N] [Fintype B] in
theorem lazy_pos (hp : 0 < p) (hle : p ≤ 1/32) (A : Matrix N I ℚ) :
    0 < lazyMassv (fun _ => p) A := by
  rw [lazyMassv_odds fun _ => hle]
  exact mul_pos (stay_pos fun _ => hle)
    (zero_lt_one.trans_le (one_le_odds (fun _ => ratio_nonneg hp.le hle) A))

omit [Fintype N] in
/-- A score of at least c in terms of the rational target. -/
theorem score_reverse (hp : 0 < p) (hle : p ≤ 1/32) (A : Matrix N I ℚ) (b : N → ℝ)
    (hs : pinScore p ≤ score p A b) :
    ∃ c : N → ℚ, (b = fun j => (c j : ℝ)) ∧ 0 < signMass A c ∧ fairMass A b = signMass A c ∧
      mergeAlpha p / (1 - 2*p) * lazyMass p A ≤ (2 * mergeAlpha p)^A.rank * signMass A c := by
  have hZ := lazy_pos hp hle A
  have hm : 0 < fairMass A b := by
    refine (fairMass_nonneg A b).lt_of_ne fun h => ?_
    rw [score, ← h, mul_zero, zero_div] at hs
    exact (pinScore_bounds hp hle).1.not_ge hs
  obtain ⟨c, hc, hM⟩ := fairMass_real hm
  refine ⟨c, hc, hM ▸ hm, hM, ?_⟩
  rw [score, le_div_iff₀ hZ, hM, lazy_const hle] at hs
  exact hs

theorem score_blocks (hp : 0 < p) (hle : p ≤ 1/32) (A : Matrix N I ℚ) (b : N → ℝ)
    (hs : pinScore p ≤ score p A b) :
    ∃ (d : ℕ) (f : I → Option (Fin d)) (e : I → Bool), Fills f ∧
      ∀ x, Solves A b x ↔ Obeys f e x := by
  obtain ⟨c, rfl, hm, _, hrev⟩ := score_reverse hp hle A b hs
  obtain ⟨B, _, f, e, hf, h⟩ := blocks_of_full A c (full_of_score hp hle c _ A rfl hm hrev)
  let E : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
  refine ⟨Fintype.card B, fun i => (f i).map E, e, fun d => ?_, fun x => ?_⟩
  · obtain ⟨i, hi⟩ := hf (E.symm d)
    exact ⟨i, by simp [hi]⟩
  · rw [h]
    simp only [Obeys, Copies, Option.map_eq_none_iff, (Option.map_injective E.injective).eq_iff,
      ne_eq]

end FiniteMath.WalkNext
