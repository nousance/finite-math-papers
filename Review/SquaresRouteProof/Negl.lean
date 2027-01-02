module

public import Review.SquaresPatternsProof.Rows

@[expose] public section

/-! # Negligible events on the core -/

noncomputable section
namespace SquaresRt
open Finset MarginCost MarginLowRank MarginGood MarginGain MarginMatch SquaresCt
open scoped Classical

lemma mem_fl {α : Type} {s : Finset α} {q : α → Prop} {d : DecidablePred q} {x : α} : x ∈ @filter α q d s ↔ x ∈ s ∧ q x := mem_filter

abbrev Ev := ∀ n : ℕ, ℝ → ℕ → Table n n → Prop

def Negl (η : ℝ) (E : Ev) : Prop :=
  ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
    prob n a (fun X => Core p X ∧ E n p a X) ≤ Real.exp (-(n * Real.binEntropy p) - c * n)

lemma negl_mono {η : ℝ} {E F : Ev} (hF : Negl η F) (n₁ : ℕ) (h : ∀ n, n₁ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
    ∀ X : Table n n, MarginLowRank.Answer.Regular a a X → Core p X → E n p a X → F n p a X) : Negl η E := by
  obtain ⟨c, c0, n₀, H⟩ := hF
  refine ⟨c, c0, max n₀ n₁, fun n hn p p1 p2 a ha => ?_⟩
  refine le_trans ?_ (H n (by omega) p p1 p2 a ha)
  exact MarginPairs.pr_mono fun X reg hX => ⟨hX.1, h n (by omega) p p1 p2 a ha X reg hX.1 hX.2⟩

lemma negl_or {η : ℝ} {E F : Ev} (hE : Negl η E) (hF : Negl η F) : Negl η fun n p a X => E n p a X ∨ F n p a X := by
  obtain ⟨c₁, c1, n₁, H1⟩ := hE
  obtain ⟨c₂, c2, n₂, H2⟩ := hF
  obtain ⟨c, hc⟩ : ∃ c, c = min c₁ c₂ := ⟨_, rfl⟩
  have c0 : 0 < c := hc ▸ lt_min c1 c2
  refine ⟨c / 2, by positivity, max (max n₁ n₂) ⌈2 / c⌉₊, fun n hn p p1 p2 a ha => ?_⟩
  have h1 := H1 n (by omega) p p1 p2 a ha
  have h2 := H2 n (by omega) p p1 p2 a ha
  have two : (2 : ℝ) ≤ Real.exp (c / 2 * n) := by
    have : (⌈2 / c⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈2 / c⌉₊ ≤ n)
    have := (Nat.le_ceil (2 / c)).trans this
    rw [div_le_iff₀ c0] at this
    linarith [Real.add_one_le_exp (c / 2 * n)]
  have w : ∀ c', c ≤ c' → Real.exp (-(n * Real.binEntropy p) - c' * n) ≤ Real.exp (-(n * Real.binEntropy p) - c * n) := by intro c' h; gcongr
  have w1 := w c₁ (hc ▸ min_le_left _ _)
  have w2 := w c₂ (hc ▸ min_le_right _ _)
  calc _ ≤ prob n a (fun X => Core p X ∧ E n p a X) + prob n a (fun X => Core p X ∧ F n p a X) :=
        pr_or fun X _ hX => hX.2.imp (fun h => ⟨hX.1, h⟩) fun h => ⟨hX.1, h⟩
    _ ≤ 2 * Real.exp (-(n * Real.binEntropy p) - c * n) := by linarith
    _ ≤ Real.exp (c / 2 * n) * Real.exp (-(n * Real.binEntropy p) - c * n) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- A finite family. -/
lemma negl_fin {η : ℝ} (E : ℕ → Ev) (h : ∀ k, Negl η (E k)) : ∀ K : ℕ, Negl η fun n p a X => ∃ k < K, E k n p a X
  | 0 => negl_mono (h 0) 0 fun n _ p _ _ a _ X _ _ hX => by obtain ⟨k, hk, -⟩ := hX; omega
  | K + 1 => negl_mono (negl_or (negl_fin E h K) (h K)) 0 fun n _ p _ _ a _ X _ _ hX => by
      obtain ⟨k, hk, e⟩ := hX
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
      · exact Or.inl ⟨k, h, e⟩
      · exact Or.inr e

lemma entropy_two (p : ℝ) : Real.binEntropy p ≤ 7 / 10 := Real.binEntropy_le_log_two.trans (by linarith [Real.log_two_lt_d9])

/-- Counting all regular tables. -/
lemma negl_count {η : ℝ} (E : Ev) (n₀ : ℕ) (H : ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
    (#{X : Table n n | Reg a a X ∧ E n p a X} : ℝ) ≤ (#{X : Table n n | Reg a a X} : ℝ) * Real.exp (-(4 / 5 * n))) : Negl η E := by
  refine ⟨1 / 10, by norm_num, n₀, fun n hn p p1 p2 a ha => ?_⟩
  apply MarginGain.Answer.pr_bound (Real.exp_pos _).le
  refine le_trans (Nat.cast_le.2 (card_le_card fun X hX => ?_)) ((H n hn p p1 p2 a ha).trans ?_)
  · obtain ⟨-, h1, -, h2⟩ := mem_fl.1 hX
    exact mem_fl.2 ⟨mem_univ _, h1, h2⟩
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _)
    have : (n : ℝ) * Real.binEntropy p ≤ n * (7 / 10) := mul_le_mul_of_nonneg_left (entropy_two p) (Nat.cast_nonneg _)
    linarith

/-- Outside a negligible event the core has a relation with many entries of both parities. -/
lemma negl_long {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) : Negl η fun n _ _ X => ¬ LongRel 1 (⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ + 1) X := by
  obtain ⟨c, c0, n₀, H⟩ := core_reduce hη hη1 one_pos
  refine ⟨c, c0, n₀, fun n hn p p1 p2 a ha => H n hn p p1 p2 a ha _ ?_⟩
  rw [card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun X hX => by
    obtain ⟨-, -, -, h1, h2⟩ := mem_fl.1 hX; exact h2 h1), Nat.cast_zero]
  positivity

lemma negl_patterns {η γ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hγ : 0 < γ) (h : ℕ) : Negl η fun _ p _ X => BadRows h γ p X :=
  patterns_rows hη hη1 hγ h

end SquaresRt
