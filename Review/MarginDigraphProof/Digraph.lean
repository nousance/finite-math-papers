module

public import Review.MarginLoopsProof.Loops
public import Review.MarginLowerProof.Upper

@[expose] public section

/-! # The exponential rate in Corollary 1.2 from Theorem 1.1 at k = 1

By worker margins2, except for the last two statements. -/

noncomputable section
namespace MarginDigraph
open Finset MarginLoops MarginLoops.Answer Filter
open scoped Nat Classical

/-- The matrix is singular. -/
def Singular {n : ℕ} (Y : Fin n → Fin n → Bool) : Prop :=
  (Matrix.of fun i j => if Y i j then (1 : ℝ) else 0).det = 0

/-- The upper bound of Theorem 1.1 at k = 1 for squares. -/
def FirstRate (η : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n a : ℕ, n₀ ≤ n → η * n ≤ a → (a : ℝ) ≤ (1 - η) * n →
  pr n a Singular ≤ (n.choose a : ℝ) ^ (-(1 - ε))

lemma singular_iff {n : ℕ} (Y : Fin n → Fin n → Bool) : Singular Y ↔ 1 ≤ MarginLowRank.Answer.deficiency Y := by
  unfold Singular MarginLowRank.Answer.deficiency
  set A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if Y i j then (1 : ℝ) else 0
  constructor
  · intro h
    have := Matrix.rank_le_height A
    have ne : A.rank ≠ n := by
      intro e
      have u : IsUnit A := by
        rw [← Matrix.linearIndependent_rows_iff_isUnit, linearIndependent_iff_card_eq_finrank_span,
          Fintype.card_fin, Set.finrank, Matrix.finrank_span_range_row, e]
      exact ((Matrix.isUnit_iff_isUnit_det A).1 u).ne_zero h
    omega
  · intro h
    by_contra hd
    have := Matrix.rank_of_isUnit A ((Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 hd))
    rw [Fintype.card_fin] at this
    omega

lemma singular_perm {n : ℕ} (τ : Equiv.Perm (Fin n)) (Y : Fin n → Fin n → Bool) (h : Singular Y) :
    Singular fun i j => Y i (τ j) := by
  unfold Singular at *
  have := Matrix.det_permute' τ (Matrix.of fun i j => if Y i j then (1 : ℝ) else 0)
  rw [h, mul_zero] at this
  exact this

/-- Loops allowed, lower side. -/
theorem singular_lower {η ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n a : ℕ, n₀ ≤ n →
    η * n ≤ a → (a : ℝ) ≤ (1 - η) * n → (n.choose a : ℝ) ^ (-(1 + ε)) ≤ pr n a Singular := by
  obtain ⟨m₀, h⟩ := MarginLower.tail_small hη hη1 hε
  refine ⟨max m₀ 3, fun n a hn h1 h2 => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ha : (a : ℝ) = (a / n) * n := by field_simp
  have := h n n (by omega) le_rfl (a / n) (by rw [le_div_iff₀ n0]; exact h1) (by rw [div_le_iff₀ n0]; exact h2)
    a a ha ha 1 le_rfl (by
      have : (1 : ℝ) ≤ Real.log n := by
        rw [Real.le_log_iff_exp_le n0]
        have e := Real.exp_one_lt_d9
        have : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
        linarith
      push_cast; nlinarith)
  refine le_trans (le_of_eq (by push_cast; rw [mul_one])) (this.trans (le_of_eq ?_))
  unfold MarginLowRank.Answer.pr pr
  congr 1
  refine (num_eq (Q := fun Y => Regular a a Y ∧ Singular Y) fun Y => ?_).trans (num_eq fun Y => Iff.rfl).symm
  rw [singular_iff]; rfl

/-- Exponential rate in Corollary 1.2 with loops allowed or the diagonal fixed (b = false forbids loops). -/
theorem digraphs {η : ℝ} (cited : MatchingBounds) (hη : 0 < η) (hη1 : η ≤ 1 / 2) (first : FirstRate η) :
    ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n a : ℕ, n₀ ≤ n → η * n ≤ a → (a : ℝ) ≤ (1 - η) * n →
      ((n.choose a : ℝ) ^ (-(1 + ε)) ≤ pr n a Singular ∧ pr n a Singular ≤ (n.choose a : ℝ) ^ (-(1 - ε))) ∧
      ∀ b, (n.choose a : ℝ) ^ (-(1 + ε)) ≤ cond n a Singular (Diagonal b) ∧
        cond n a Singular (Diagonal b) ≤ (n.choose a : ℝ) ^ (-(1 - ε)) := by
  intro ε hε
  obtain ⟨C, C0, loops⟩ := Answer.loopless cited hη hη1
  obtain ⟨n₁, lo⟩ := singular_lower hη hη1 (half_pos hε)
  obtain ⟨n₂, up⟩ := first (ε / 2) (half_pos hε)
  obtain ⟨κ, κ0, n₃, grow⟩ := MarginLower.choose_growth hη hη1
  have small : ∀ᶠ n : ℕ in atTop, C * Real.log n ≤ ε / 2 * (κ * n) := by
    have t : Tendsto (fun n : ℕ => Real.log n / n) atTop (nhds 0) := by
      have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop (α := ℕ)
      simpa [Function.comp_def] using this
    have pos : 0 < ε / 2 * κ / C := by positivity
    filter_upwards [t.eventually_lt_const pos, eventually_gt_atTop 0] with n hn h0
    have n0 : (0 : ℝ) < n := by exact_mod_cast h0
    rw [div_lt_div_iff₀ n0 C0] at hn
    linarith
  obtain ⟨n₄, sm⟩ := eventually_atTop.1 small
  refine ⟨max (max n₁ n₂) (max n₃ (max n₄ 1)), fun n a hn h1 h2 => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨b1, b2⟩, b3, b4, b5⟩ := hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast b5
  have ha : (a : ℝ) = (a / n) * n := by field_simp
  have p1 : η ≤ a / n := by rw [le_div_iff₀ n0]; exact h1
  have p2 : (a : ℝ) / n ≤ 1 - η := by rw [div_le_iff₀ n0]; exact h2
  have G := grow n a b3 _ p1 p2 ha
  have L := lo n a b1 h1 h2
  have U := up n a b2 h1 h2
  set B : ℝ := (n.choose a : ℝ)
  have B1 : 1 ≤ B := (Real.one_le_exp (by positivity)).trans G
  have B0 : 0 < B := by linarith
  have poly : (n : ℝ) ^ C ≤ B ^ (ε / 2) := by
    calc (n : ℝ) ^ C = Real.exp (C * Real.log n) := by rw [Real.rpow_def_of_pos n0, mul_comm]
      _ ≤ Real.exp (ε / 2 * (κ * n)) := Real.exp_le_exp.2 (sm n b4)
      _ = Real.exp (κ * n) ^ (ε / 2) := by rw [← Real.exp_mul]; congr 1; ring
      _ ≤ _ := by gcongr
  refine ⟨⟨le_trans (Real.rpow_le_rpow_of_exponent_le B1 (by linarith)) L,
    U.trans (Real.rpow_le_rpow_of_exponent_le B1 (by linarith))⟩, fun b => ?_⟩
  obtain ⟨c1, c2⟩ := loops n a b5 _ p1 p2 ha Singular singular_perm b
  constructor
  · refine le_trans ?_ c1
    calc B ^ (-(1 + ε)) = (B ^ (ε / 2))⁻¹ * B ^ (-(1 + ε / 2)) := by
          rw [← Real.rpow_neg B0.le, ← Real.rpow_add B0]; congr 1; ring
      _ ≤ (n : ℝ) ^ (-C) * pr n a Singular := by
          rw [Real.rpow_neg n0.le]
          gcongr
  · refine c2.trans ?_
    calc (n : ℝ) ^ C * pr n a Singular ≤ B ^ (ε / 2) * B ^ (-(1 - ε / 2)) := by
          have : 0 ≤ pr n a (Singular (n := n)) := le_trans (Real.rpow_nonneg B0.le _) L
          gcongr
      _ = _ := by rw [← Real.rpow_add B0]; congr 1; ring

theorem first_rate {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) : FirstRate η := by
  intro ε hε
  obtain ⟨c₁, c0, m₀, h⟩ := MarginLower.rate_small hη hη1 hε
  refine ⟨max m₀ (max 1 ⌈1 / c₁⌉₊), fun n a hn h1 h2 => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ha : (a : ℝ) = (a / n) * n := by field_simp
  have big : (1 : ℝ) ≤ c₁ * n := by
    have : (⌈1 / c₁⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈1 / c₁⌉₊ ≤ n)
    have := (Nat.le_ceil (1 / c₁)).trans this
    rw [div_le_iff₀ c0] at this; linarith
  have := h n n (by omega) le_rfl (a / n) (by rw [le_div_iff₀ n0]; exact h1) (by rw [div_le_iff₀ n0]; exact h2)
    a a ha ha 1 le_rfl (by push_cast; exact big)
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by push_cast; rw [mul_one])))
  unfold MarginLowRank.Answer.pr pr
  congr 1
  refine (num_eq (Q := fun Y => Regular a a Y ∧ Singular Y) fun Y => Iff.rfl).trans (num_eq fun Y => ?_).symm
  rw [singular_iff]; rfl

lemma quot {x y T x' y' : ℝ} (hx : x = x') (hy : y = y') (h : T = 0 → x' = 0) : x / T / (y / T) = x' / y' := by
  subst hx hy
  by_cases hT : T = 0
  · rw [h hT]; simp
  · rw [div_div_div_cancel_right₀ hT]

/-- The probability for tables with an empty diagonal, as a quotient of numbers of tables. -/
lemma cond_eq (n a : ℕ) (E : (Fin n → Fin n → Bool) → Prop) : cond n a E (Diagonal false) =
    (#{Y : Fin n → Fin n → Bool | (Regular a a Y ∧ Diagonal false Y) ∧ E Y} : ℝ) /
      #{Y : Fin n → Fin n → Bool | Regular a a Y ∧ Diagonal false Y} := by
  refine quot (T := (#{Y : Fin n → Fin n → Bool | Regular a a Y} : ℝ))
    ((num_eq (Q := fun Y => (Regular a a Y ∧ Diagonal false Y) ∧ E Y) fun Y => ?_).trans (num_eq fun Y => Iff.rfl).symm)
    ((num_eq (Q := fun Y => Regular a a Y ∧ Diagonal false Y) fun Y => Iff.rfl).trans (num_eq fun Y => Iff.rfl).symm) ?_
  · tauto
  · intro h
    have h' : #{Y : Fin n → Fin n → Bool | Regular a a Y} = 0 := by exact_mod_cast h
    have : #{Y : Fin n → Fin n → Bool | (Regular a a Y ∧ Diagonal false Y) ∧ E Y} = 0 := by
      refine Nat.eq_zero_of_le_zero (le_trans (card_le_card fun Y hY => ?_) h'.le)
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hY).2.1.1⟩
    exact_mod_cast this

end MarginDigraph
