module

public import Review.WalkNextProof.Next

@[expose] public section

/-! # The three shapes -/

noncomputable section
namespace FiniteMath.WalkNext

open Finset Matrix
open scoped Classical
open LazyWalk LazyWalk.Exact

variable {I N : Type} [Fintype I] {p : ℝ}

def tripleScore (p : ℝ) : ℝ := alpha p ^ 2 / ((1 - 2*p)^3 + 2*p^3)

theorem tripleScore_eq (p : ℝ) : tripleScore p = blockScore p 3 := rfl

theorem score_order (hp : 0 < p) (hle : p ≤ 1/32) :
    tripleScore p < 1 ∧ pinScore p < tripleScore p :=
  ⟨(blockScore_le_one hp hle (j := 3) (by norm_num)).2 le_rfl, triple_gt_pin hp hle⟩

def Consists (A : Matrix N I ℚ) (b : N → ℝ) (pins pairs triples : ℕ) : Prop :=
  ∃ (d : ℕ) (f : I → Option (Fin d)) (e : I → Bool),
    (∀ x : I → ℝ, Solves A b x ↔ Obeys f e x) ∧
    number f none = pins ∧
    (univ.filter fun c : Fin d => number f (some c) = 2).card = pairs ∧
    (univ.filter fun c : Fin d => number f (some c) = 3).card = triples ∧
    ∀ c : Fin d, 1 ≤ number f (some c) ∧ number f (some c) ≤ 3

variable [Fintype N]

theorem consists_values (hle : p ≤ 1/32) {A : Matrix N I ℚ} {b : N → ℝ} {s j t : ℕ}
    (h : Consists A b s j t) :
    A.rank = s + j + 2*t ∧ (b = 0 ↔ s = 0) ∧
      score p A b = pinScore p ^ s * tripleScore p ^ t := by
  obtain ⟨d, f, e, hb, hs, hj, ht, hn⟩ := h
  have hf : Fills f := fun c => by
    obtain ⟨i, hi⟩ := card_pos.mp (hn c).1
    exact ⟨i, by simpa using hi⟩
  obtain ⟨h1, h2⟩ := small_blocks hle hf hb fun c => (hn c).2
  rw [hs, hj, ht] at h1
  rw [hs, ht] at h2
  refine ⟨h1, ⟨fun h0 => ?_, fun h0 => ?_⟩, h2⟩
  · by_contra hne
    exact target_ne_zero hb (by rw [hs]; exact hne) h0
  · exact target_zero hb (by rw [hs]; exact h0)

theorem next_values (hp : 0 < p) (hle : p ≤ 1/32) (A : Matrix N I ℚ) (b : N → ℝ) :
    pinScore p ≤ score p A b ↔
      Consists A b 0 A.rank 0 ∨
      (∃ j, A.rank = j + 2 ∧ Consists A b 0 j 1) ∨
      (∃ j, A.rank = j + 1 ∧ Consists A b 1 j 0) := by
  constructor
  · intro h
    obtain ⟨d, f, e, hf, hb⟩ := score_blocks hp hle A b h
    obtain ⟨h3, h1⟩ := large_score_shape hp hle hf hb h
    have hr := (small_blocks hle hf hb h3).1
    have hn : ∀ c, 1 ≤ number f (some c) ∧ number f (some c) ≤ 3 :=
      fun c => ⟨number_pos hf c, h3 c⟩
    rcases show (number f none = 0 ∧ (univ.filter fun c => number f (some c) = 3).card = 0) ∨
        (number f none = 0 ∧ (univ.filter fun c => number f (some c) = 3).card = 1) ∨
        (number f none = 1 ∧ (univ.filter fun c => number f (some c) = 3).card = 0) by omega
      with ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact .inl ⟨d, f, e, hb, h4, by omega, h5, hn⟩
    · exact .inr (.inl ⟨_, by omega, d, f, e, hb, h4, rfl, h5, hn⟩)
    · exact .inr (.inr ⟨_, by omega, d, f, e, hb, h4, rfl, h5, hn⟩)
  · obtain ⟨h1, h2⟩ := score_order hp hle
    have h3 := (pinScore_bounds hp hle).2
    rintro (h | ⟨j, _, h⟩ | ⟨j, _, h⟩) <;> rw [(consists_values hle h).2.2]
    · simpa using h3.le
    · simpa using h2.le
    · simp

/-- The conditional mean of a product of two signs, for a real target. -/
def conditionalProduct (A : Matrix N I ℚ) (b : N → ℝ) (i j : I) : ℝ :=
  (∑ x : I → Bit, if Solves A b (signs x) then signs x i * signs x j else 0) /
  (∑ x : I → Bit, if Solves A b (signs x) then 1 else 0)

omit [Fintype N] in
theorem conditional_cast (A : Matrix N I ℚ) (c : N → ℚ) (i j : I) :
    conditionalProduct A (fun l => (c l : ℝ)) i j = condPair A c i j := by
  rw [conditionalProduct, condPair, Merge.products, Merge.hits]
  congr 1
  · refine sum_congr rfl fun x _ => ?_
    have h : Solves A (fun j => (c j : ℝ)) (signs x) ↔ _ := solves_cast A c fun i => sign (x i)
    simp only [h]
    rfl
  · refine sum_congr rfl fun x _ => ?_
    have h : Solves A (fun j => (c j : ℝ)) (signs x) ↔ _ := solves_cast A c fun i => sign (x i)
    simp only [h]

theorem strong_pair_real (hp : 0 < p) (hle : p ≤ 1/32) (A : Matrix N I ℚ) (b : N → ℝ)
    (hk : 0 < A.rank) (h : pinScore p ≤ score p A b) :
    0 < fairMass A b ∧
    ((∃! i, A.col i ≠ 0) ∨ ∃ i j, i ≠ j ∧ 1/4 < |conditionalProduct A b i j|) := by
  obtain ⟨c, rfl, hm, hM, hrev⟩ := score_reverse hp hle A b h
  refine ⟨hM ▸ hm, ?_⟩
  simp only [conditional_cast]
  exact strong_pair hp hle A c hk hm hrev

end FiniteMath.WalkNext
