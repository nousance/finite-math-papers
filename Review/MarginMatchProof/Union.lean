module

public import Review.MarginMatchProof.OneMatch
public import Review.MarginLowerProof.Upper
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section

/-! # The union of the matchings -/

noncomputable section
namespace MarginMatch
open Finset MarginLowRank.Answer MarginPairs
open scoped Classical

/-- Some k pairs of rows, all 2k different, are linked. -/
def Matching {m n : ℕ} (p : ℝ) (k : ℕ) (X : Fin m → Fin n → Bool) : Prop :=
  ∃ ρ : Fin k × Bool ↪ Fin m, ∀ i, Linked p X (ρ (i, false)) (ρ (i, true))

/-- The mean of a function of a regular table. -/
def av (m n a c : ℕ) (f : (Fin m → Fin n → Bool) → ℝ) : ℝ :=
  (∑ X : Fin m → Fin n → Bool with Regular a c X, f X) / #{X : Fin m → Fin n → Bool | Regular a c X}

lemma pr_av {m n a c : ℕ} (E : (Fin m → Fin n → Bool) → Prop) : pr m n a c E = av m n a c fun X => ind (E X) := by
  unfold pr av ind
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_filter]

lemma av_mono {m n a c : ℕ} {f g : (Fin m → Fin n → Bool) → ℝ} (h : ∀ X, Regular a c X → f X ≤ g X) :
    av m n a c f ≤ av m n a c g := by
  unfold av
  gcongr with X hX
  exact h X (mem_filter.1 hX).2

lemma av_mul {m n a c : ℕ} (u : ℝ) (f : (Fin m → Fin n → Bool) → ℝ) : av m n a c (fun X => u * f X) = u * av m n a c f := by
  unfold av; rw [← mul_sum, mul_div_assoc]

lemma av_add {m n a c : ℕ} (f g : (Fin m → Fin n → Bool) → ℝ) :
    av m n a c (fun X => f X + g X) = av m n a c f + av m n a c g := by
  unfold av; rw [sum_add_distrib, add_div]

lemma av_sum {m n a c : ℕ} {ι : Type} (I : Finset ι) (f : ι → (Fin m → Fin n → Bool) → ℝ) :
    av m n a c (fun X => ∑ i ∈ I, f i X) = ∑ i ∈ I, av m n a c (f i) := by
  unfold av; rw [sum_comm, sum_div]

/-- The union bound in the form needed later. -/
lemma pr_or {m n a c : ℕ} {E F G : (Fin m → Fin n → Bool) → Prop} (h : ∀ X, Regular a c X → E X → F X ∨ G X) :
    pr m n a c E ≤ pr m n a c F + pr m n a c G := by
  rw [pr_av, pr_av, pr_av, ← av_add]
  refine av_mono fun X hX => ?_
  by_cases e : E X
  · rw [ind_pos e]
    rcases h X hX e with f | g
    · rw [ind_pos f]; linarith [ind_nonneg (G X)]
    · rw [ind_pos g]; linarith [ind_nonneg (F X)]
  · rw [ind_neg e]; linarith [ind_nonneg (G X), ind_nonneg (F X)]

lemma pr_and {m n a c : ℕ} (E F : (Fin m → Fin n → Bool) → Prop) :
    pr m n a c E + pr m n a c F = pr m n a c (fun X => E X ∨ F X) + pr m n a c (fun X => E X ∧ F X) := by
  rw [pr_av, pr_av, pr_av, pr_av, ← av_add, ← av_add]
  congr 1; funext X
  unfold ind
  by_cases e : E X <;> by_cases f : F X <;> simp [e, f]

/-- The sum over the ordered matchings. -/
def total (m n a c k : ℕ) (p : ℝ) : ℝ := ∑ ρ : Fin k × Bool ↪ Fin m, pr m n a c (fun X => Mat (link p X) k ρ)

lemma total_av {m n a c k : ℕ} (p : ℝ) : total m n a c k p =
    av m n a c fun X => (#{ρ : Fin k × Bool ↪ Fin m | Mat (link p X) k ρ} : ℝ) := by
  unfold total
  simp only [pr_av]
  rw [← av_sum]
  congr 1; funext X
  unfold ind
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

lemma matching_iff {m n k : ℕ} {p : ℝ} {X : Fin m → Fin n → Bool} : Matching p k X ↔ ∃ ρ, Mat (link p X) k ρ := Iff.rfl

lemma matching_deficit {m n a c k : ℕ} {p : ℝ} {X : Fin m → Fin n → Bool} (hX : Regular a c X)
    (hc : (c : ℝ) = p * m) (room : 2 * k + 2 ≤ m) (h : Matching p k X) : k ≤ deficiency X := by
  obtain ⟨ρ, h⟩ := h
  have := mat_cls (link p X) (ρ := ρ) h
  rw [Fintype.card_fin] at this
  exact cls_deficit hX hc this room

lemma union_low (m n a c k : ℕ) (p : ℝ) : ((2 ^ k * k.factorial : ℕ) : ℝ) * pr m n a c (Matching p k) ≤ total m n a c k p := by
  rw [total_av, pr_av, ← av_mul]
  refine av_mono fun X hX => ?_
  by_cases h : Matching p k X
  · rw [ind_pos h, mul_one]; exact_mod_cast mat_many (link p X) h
  · rw [ind_neg h, mul_zero]; positivity

lemma union_high {m n a c k : ℕ} {p : ℝ} (hc : (c : ℝ) = p * m) (room : 2 * k + 4 ≤ m) :
    total m n a c k p ≤ ((2 ^ k * k.factorial : ℕ) : ℝ) * pr m n a c (Matching p k) +
      (m : ℝ) ^ (2 * k) * pr m n a c (fun X => k + 1 ≤ deficiency X) := by
  rw [total_av, pr_av, pr_av, ← av_mul, ← av_mul, ← av_add]
  refine av_mono fun X hX => ?_
  by_cases h : k + 1 ≤ deficiency X
  · rw [ind_pos h, mul_one]
    have h1 : (#{ρ : Fin k × Bool ↪ Fin m | Mat (link p X) k ρ} : ℝ) ≤ (m : ℝ) ^ (2 * k) := by
      have : #{ρ : Fin k × Bool ↪ Fin m | Mat (link p X) k ρ} ≤ m ^ (2 * k) := by
        refine (card_le_univ _).trans ?_
        rw [Fintype.card_embedding_eq]
        refine (Nat.descFactorial_le_pow _ _).trans (le_of_eq ?_)
        simp [mul_comm]
      exact_mod_cast this
    have h2 : 0 ≤ ((2 ^ k * k.factorial : ℕ) : ℝ) * ind (Matching p k X) := mul_nonneg (Nat.cast_nonneg _) (ind_nonneg _)
    linarith
  · rw [ind_neg h, mul_zero, add_zero]
    have big : ¬ cls (link p X) + (k + 1) ≤ Fintype.card (Fin m) := by
      intro h'
      rw [Fintype.card_fin] at h'
      exact h (cls_deficit hX hc h' (by omega))
    by_cases h2 : Matching p k X
    · rw [ind_pos h2, mul_one]; exact_mod_cast mat_few (link p X) big
    · have h4 : ({ρ : Fin k × Bool ↪ Fin m | Mat (link p X) k ρ} : Finset _) = ∅ :=
        filter_eq_empty_iff.2 fun ρ _ h3 => h2 ⟨ρ, h3⟩
      rw [h4, ind_neg h2]; simp

/-- A forest of links that contains no matching of the same size has small probability. -/
theorem overlap (cgm : DenseEnumeration) {k : ℕ} (hk : 1 ≤ k) {L η : ℝ} (hL : 0 < L) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → 2 * k ≤ m → L * n ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
        pr m n a c (fun X => MarginGain.Answer.LinkForest p k X ∧ ¬ Matching p k X) ≤
          C * (m : ℝ) ^ (2 * k - 1) / (n.choose a : ℝ) ^ k := by
  obtain ⟨C, C0, n₀, H⟩ := few_upper cgm (2 * k - 1) hL hη
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = Fintype.card (Finset (Fin (2 * k - 1)) × (Fin (2 * k - 1) → Fin (2 * k - 1)) × (Fin (2 * k - 1) → Bool)) := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; exact Fintype.card_pos_iff.2 ⟨(∅, id, fun _ => false)⟩
  refine ⟨C * K, by positivity, n₀, ?_⟩
  intro m n hn hk2 hm hmn p p1 p2 a c ha hc
  have an : a ≤ n := by
    have : (a : ℝ) ≤ n := by rw [ha]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact_mod_cast this
  have b0 : (0 : ℝ) < n.choose a := by exact_mod_cast Nat.choose_pos an
  have each : ∀ ρ : Fin (2 * k - 1) ↪ Fin m, pr m n a c (fun X => Dep (fun i j => Linked p X (ρ i) (ρ j)) k) ≤
      C * K / (n.choose a : ℝ) ^ k := by
    intro ρ
    refine le_trans (H m n hn hm hmn p p1 p2 a c ha hc ρ fun y => Dep (fun i j => Linked p y i j) k) ?_
    have h1 : ((#{y : Fin (2 * k - 1) → Fin n → Bool | (∀ i, #{j | y i j = true} = a) ∧ Dep (fun i j => Linked p y i j) k} : ℕ) : ℝ) ≤
        K * (n.choose a : ℝ) ^ (2 * k - 1 - k) := by
      rw [hK]; exact_mod_cast dep_count (2 * k - 1) k n a p
    calc _ ≤ C * (K * (n.choose a : ℝ) ^ (2 * k - 1 - k)) / (n.choose a : ℝ) ^ (2 * k - 1) := by gcongr
      _ = C * K * (n.choose a : ℝ) ^ (2 * k - 1 - k) / ((n.choose a : ℝ) ^ (2 * k - 1 - k) * (n.choose a : ℝ) ^ k) := by
          rw [← pow_add, show 2 * k - 1 - k + k = 2 * k - 1 by omega]; ring
      _ = _ := by field_simp
  have un : pr m n a c (fun X => MarginGain.Answer.LinkForest p k X ∧ ¬ Matching p k X) ≤
      ∑ ρ : Fin (2 * k - 1) ↪ Fin m, pr m n a c (fun X => Dep (fun i j => Linked p X (ρ i) (ρ j)) k) := by
    simp only [pr_av]
    rw [← av_sum]
    refine av_mono fun X hX => ?_
    by_cases h : MarginGain.Answer.LinkForest p k X ∧ ¬ Matching p k X
    · rw [ind_pos h]
      obtain ⟨⟨G, g1, g2, g3⟩, h2⟩ := h
      have small := forest_cls (link p X) G g1 g2 g3
      rcases mat_or_dep (link p X) small (by rw [Fintype.card_fin]; omega) with h3 | ⟨ρ, h3⟩
      · exact absurd h3 h2
      · refine le_trans (le_of_eq (ind_pos h3).symm) (single_le_sum (f := fun ρ : Fin (2 * k - 1) ↪ Fin m =>
          ind (Dep (fun i j => Linked p X (ρ i) (ρ j)) k)) (fun _ _ => ind_nonneg _) (mem_univ ρ))
    · rw [ind_neg h]; exact sum_nonneg fun _ _ => ind_nonneg _
  refine un.trans ((sum_le_sum fun ρ _ => each ρ).trans ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have : ((m.descFactorial (2 * k - 1) : ℕ) : ℝ) ≤ (m : ℝ) ^ (2 * k - 1) := by exact_mod_cast Nat.descFactorial_le_pow _ _
  calc _ ≤ (m : ℝ) ^ (2 * k - 1) * (C * K / (n.choose a : ℝ) ^ k) := by gcongr
    _ = _ := by ring

/-- The expected number A_k. -/
def expected (k m n a : ℕ) (p : ℝ) : ℝ :=
  (m.descFactorial (2 * k) : ℝ) / (2 ^ k * k.factorial * (n.choose a : ℝ) ^ k) * lam p m n ^ k

lemma lam_low {L p : ℝ} {m n : ℕ} (hL : 0 < L) (hn : 0 < n) (hm : L * n ≤ m) : Real.exp (-(1 / L)) ≤ lam p m n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have m0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have : (n : ℝ) / m ≤ 1 / L := by rw [div_le_div_iff₀ m0 hL]; linarith
  have h1 : Real.exp (-(1 / L)) ≤ Real.exp (-((n : ℝ) / m)) := Real.exp_le_exp.2 (by linarith)
  unfold lam
  split_ifs
  · linarith [Real.exp_pos ((n : ℝ) / m)]
  · linarith

/-- A_k has at least the order m^(2k) / b^k. -/
lemma expected_low (k : ℕ) {L : ℝ} (hL : 0 < L) : ∃ κ : ℝ, 0 < κ ∧ ∀ m n a : ℕ, ∀ p, 0 < n → a ≤ n → 4 * k ≤ m → L * n ≤ m →
    κ * (m : ℝ) ^ (2 * k) / (n.choose a : ℝ) ^ k ≤ expected k m n a p := by
  refine ⟨(1 / 2) ^ (2 * k) / (2 ^ k * k.factorial) * Real.exp (-(1 / L)) ^ k, by positivity, ?_⟩
  intro m n a p hn han hk hm
  have b0 : (0 : ℝ) < n.choose a := by exact_mod_cast Nat.choose_pos han
  have h1 : (m : ℝ) / 2 ≤ ((m + 1 - 2 * k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast
    have : (4 * k : ℝ) ≤ m := by exact_mod_cast hk
    linarith
  have h2 : ((1 / 2) * (m : ℝ)) ^ (2 * k) ≤ m.descFactorial (2 * k) := by
    calc _ ≤ ((m + 1 - 2 * k : ℕ) : ℝ) ^ (2 * k) := by gcongr; linarith
      _ ≤ _ := by exact_mod_cast Nat.pow_sub_le_descFactorial m (2 * k)
  have h3 := lam_low (p := p) hL hn hm
  unfold expected
  calc _ = ((1 / 2) * (m : ℝ)) ^ (2 * k) / (2 ^ k * k.factorial * (n.choose a : ℝ) ^ k) * Real.exp (-(1 / L)) ^ k := by
        rw [mul_pow]; field_simp
    _ ≤ _ := by gcongr

end MarginMatch
