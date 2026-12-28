module

public import Review.MarginGainProof.OneSide
public import Review.MarginGainProof.SwitchGain

@[expose] public section

/-! # Lemma 14.2 -/

noncomputable section
namespace MarginGain.Answer
open Finset MarginCost MarginLowRank MarginGood
open scoped Classical

/-- All row sums are a and all column sums are c. -/
def Regular {m n : ℕ} (a c : ℕ) (X : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | X i j = true} = a) ∧ ∀ j, #{i | X i j = true} = c

/-- The rank deficiency D = m - rk X, with the rank over the reals. -/
def deficiency {m n : ℕ} (X : Fin m → Fin n → Bool) : ℕ :=
  m - (Matrix.of fun i j => if X i j then (1 : ℝ) else 0).rank

/-- The probability of an event for a uniform regular table. -/
def pr (m n a c : ℕ) (E : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  (#{X : Fin m → Fin n → Bool | Regular a c X ∧ E X} : ℝ) /
    #{X : Fin m → Fin n → Bool | Regular a c X}

/-- Two rows are linked if they are equal or, at density one half, complementary. -/
def Linked {m n : ℕ} (p : ℝ) (X : Fin m → Fin n → Bool) (i i' : Fin m) : Prop :=
  X i = X i' ∨ p = 1 / 2 ∧ ∀ j, X i j = !X i' j

/-- A forest with k edges on the rows, all of them links. -/
def LinkForest {m n : ℕ} (p : ℝ) (k : ℕ) (X : Fin m → Fin n → Bool) : Prop :=
  ∃ G : SimpleGraph (Fin m), G.IsAcyclic ∧ G.edgeSet.ncard = k ∧ ∀ i i', G.Adj i i' → Linked p X i i'

/-- The transposed table. -/
def transposed {m n : ℕ} (X : Fin m → Fin n → Bool) : Fin n → Fin m → Bool := fun j i => X i j

/-- The event S_tau for a square: the row space or the column space of Z = X - p contains a nonzero
vector with entries -1, 0, 1 and at most tau n nonzero entries. -/
def Sparse {n : ℕ} (τ p : ℝ) (X : Fin n → Fin n → Bool) : Prop :=
  ∃ w : Fin n → ℝ, w ≠ 0 ∧ (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧ (#{i | w i ≠ 0} : ℝ) ≤ τ * n ∧
    (w ∈ Submodule.span ℝ (Set.range fun i j => (if X i j then (1 : ℝ) else 0) - p) ∨
      w ∈ Submodule.span ℝ (Set.range fun j i => (if X i j then (1 : ℝ) else 0) - p))

/-- Counts of comparable events, for any instances. -/
lemma count_mono {α : Type} {f g : Fintype α} (P Q : α → Prop) {iP : DecidablePred P} {iQ : DecidablePred Q} (h : ∀ x, P x → Q x) :
    #(@filter α P iP (@univ α f)) ≤ #(@filter α Q iQ (@univ α g)) :=
  card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, h x (mem_filter.1 hx).2⟩

lemma pr_bound {m n a c : ℕ} {E : (Fin m → Fin n → Bool) → Prop} {B : ℝ} (B0 : 0 ≤ B)
    (h : (#{X : Table m n | Reg a c X ∧ E X} : ℝ) ≤ (#{X : Table m n | Reg a c X} : ℝ) * B) : pr m n a c E ≤ B := by
  unfold pr
  have e : ∀ X : Fin m → Fin n → Bool, Regular a c X ↔ Reg a c X := MarginLowRank.Answer.reg_same a c
  simp only [e]
  by_cases h0 : (#{X : Table m n | Reg a c X} : ℝ) = 0
  · rw [h0, div_zero]; exact B0
  · rw [div_le_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0)), mul_comm B]; exact h

theorem rectangle {lam η : ℝ} (hl : 0 < lam) (hη : 0 < η) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m < n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
        pr m n a c (fun X => k ≤ deficiency X ∧ ¬ LinkForest p k X) ≤
          Real.exp (-(k * n * Real.binEntropy p) - C * n) := by
  by_cases hη1 : η ≤ 1 / 2
  swap
  · exact ⟨1, one_pos, 0, fun m n _ _ _ p p1 p2 => absurd (p1.trans p2) (by linarith)⟩
  obtain ⟨c₀, c00, m₀, H⟩ := rows_gain hη hη1 hl hk
  refine ⟨c₀, c00, ⌈m₀ / lam⌉₊, ?_⟩
  intro m n hn lm mn p p1 p2 a c ha hc
  have mm : m₀ ≤ m := by
    have h1 : (⌈m₀ / lam⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
    have h2 := (Nat.le_ceil (m₀ / lam)).trans h1
    rw [div_le_iff₀ hl] at h2
    have : (m₀ : ℝ) ≤ m := by linarith
    exact_mod_cast this
  apply pr_bound (Real.exp_pos _).le
  refine le_trans (Nat.cast_le.2 (count_mono _ _ ?_)) (H m n mm mn.le lm p p1 p2 a c ha hc)
  rintro X ⟨reg, d, f⟩
  exact ⟨reg, d, f, fun h => absurd h.1 mn.ne⟩

lemma rank_real {m n : ℕ} (X : Table m n) : (tab ℝ X).rank ≤ (tab ℚ X).rank := by
  calc (tab ℝ X).rank ≤ (SignRank.bits ℝ (pad X)).rank := by
        rw [← pad_sub]; exact Matrix.rank_submatrix_le _ _ _
    _ ≤ (SignRank.bits ℚ (pad X)).rank := Corner.reduction_le ℝ ℚ _
    _ ≤ _ := by
        rw [pad_mul]
        exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

lemma sparse_col {n : ℕ} {τ p : ℝ} {X : Table n n} (h : Sparse τ p X) : SparseCol τ p X ∨ SparseCol τ p (flip X) := by
  obtain ⟨w, w0, wt, wc, h | h⟩ := h
  · right
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h
    refine ⟨w, c, w0, wt, wc, fun i => ?_⟩
    rw [← congrFun hc i, Finset.sum_apply]
    exact sum_congr rfl fun j _ => mul_comm _ _
  · left
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h
    refine ⟨w, c, w0, wt, wc, fun i => ?_⟩
    rw [← congrFun hc i, Finset.sum_apply]
    exact sum_congr rfl fun j _ => mul_comm _ _

lemma flip_count {n : ℕ} (P : Table n n → Prop) : #{X : Table n n | P (flip X)} ≤ #{X : Table n n | P X} := by
  apply card_le_card_of_injOn flip
  · intro X hX; exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hX)).2⟩)
  · intro X _ Y _ e; funext i j; exact congrFun (congrFun e j) i

lemma flip_reg {n a : ℕ} {X : Table n n} (h : Reg a a X) : Reg a a (flip X) := ⟨h.2, h.1⟩

lemma flip_rank {F : Type} [Field F] {n : ℕ} (X : Table n n) : (tab F (flip X)).rank = (tab F X).rank := by
  rw [← Matrix.rank_transpose (tab F X)]; rfl

/-- An auxiliary value of tau for k ≥ 2. -/
lemma small_tau {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) : ∃ τ : ℝ, 0 < τ ∧ τ < η * (1 - η) ∧
    Real.binEntropy τ + τ * Real.log 2 < Real.binEntropy η := by
  have cont : Continuous fun τ : ℝ => Real.binEntropy τ + τ * Real.log 2 := Real.binEntropy_continuous.add (continuous_id.mul continuous_const)
  have h0 : Real.binEntropy (0 : ℝ) + 0 * Real.log 2 < Real.binEntropy η := by
    rw [Real.binEntropy_zero]; have := Real.binEntropy_pos hη (by linarith); linarith
  have ev := cont.continuousAt.eventually_lt_const h0
  have ev2 : ∀ᶠ τ : ℝ in nhds 0, τ < η * (1 - η) := eventually_lt_nhds (by nlinarith)
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 (ev.and ev2)
  have := hr (y := r / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  exact ⟨r / 2, by positivity, this.2, this.1⟩

theorem square {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) (hτ1 : τ < η * (1 - η))
    (hτ2 : Real.binEntropy τ + τ * Real.log 2 < Real.binEntropy η) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      pr n n a a (fun X => deficiency X = k ∧ (k = 1 → Sparse τ p X) ∧
          ¬ LinkForest p k X ∧ ¬ LinkForest p k (transposed X)) ≤
        Real.exp (-(k * n * Real.binEntropy p) - C * n) := by
  by_cases hη1 : η ≤ 1 / 2
  swap
  · exact ⟨1, one_pos, 0, fun n _ p p1 p2 => absurd (p1.trans p2) (by linarith)⟩
  have τh : ∀ τ, τ < η * (1 - η) → τ < 1 / 2 := fun τ h => by nlinarith
  obtain ⟨σ, σ0, σ1, σ2, σk, sw⟩ : ∃ σ : ℝ, 0 < σ ∧ σ < η * (1 - η) ∧ Real.binEntropy σ + σ * Real.log 2 < Real.binEntropy η ∧
      (k = 1 → σ = τ) ∧ ∃ c₀ > (0 : ℝ), ∃ n₀ : ℕ, 2 ≤ k → ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      (#{X : Table n n | Reg a a X ∧ (n - (tab ℝ X).rank = k ∧ n - (tab ℚ X).rank ≤ k) ∧
          LongRel k (⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ + k) X ∧ ¬ SparseCol σ p X ∧ ¬ SparseCol σ p (flip X)} : ℝ) ≤
        (#{X : Table n n | Reg a a X} : ℝ) * Real.exp (-(k * n * Real.binEntropy p) - c₀ * n) := by
    by_cases h : k = 1
    · exact ⟨τ, hτ, hτ1, hτ2, fun _ => rfl, 1, one_pos, 0, fun h' => by omega⟩
    · obtain ⟨σ, a1, a2, a3⟩ := small_tau hη hη1
      obtain ⟨c₀, c00, n₀, H⟩ := switch_gain hη hη1 a1 a2.le (show 2 ≤ k by omega)
      exact ⟨σ, a1, a2, a3, fun h' => absurd h' h, c₀, c00, n₀, fun _ => H⟩
  obtain ⟨c₁, c10, n₁, H1⟩ := rows_gain hη hη1 one_pos hk
  obtain ⟨c₂, c20, n₂, H2⟩ := sparse_gain hη hη1 σ0 (τh σ σ1) σ2 hk
  obtain ⟨c₃, c30, n₃, H3⟩ := sw
  obtain ⟨c, hc'⟩ : ∃ x, x = min c₁ (min c₂ c₃) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc']; positivity
  refine ⟨c / 2, by positivity, max (max n₁ n₂) (max n₃ ⌈8 / c⌉₊), ?_⟩
  intro n hn p p1 p2 a ha
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  apply pr_bound (Real.exp_pos _).le
  have b1 := H1 n n (by omega) le_rfl (by rw [one_mul]) p p1 p2 a a ha ha
  have b2 := H2 n (by omega) p p1 p2 a ha
  let P1 : Table n n → Prop := fun X => Reg a a X ∧ k ≤ n - (tab ℝ X).rank ∧ ¬ Forest p k X ∧ ¬ (n = n ∧ LongRel k (scaleW k n) X)
  let P2 : Table n n → Prop := fun X => Reg a a X ∧ n - (tab ℚ X).rank ≤ k ∧ LongRel k (⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ + k) X ∧ SparseCol σ p X
  let P3 : Table n n → Prop := fun X => 2 ≤ k ∧ Reg a a X ∧ (n - (tab ℝ X).rank = k ∧ n - (tab ℚ X).rank ≤ k) ∧
          LongRel k (⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ + k) X ∧ ¬ SparseCol σ p X ∧ ¬ SparseCol σ p (flip X)
  have b3 : (#(univ.filter P3) : ℝ) ≤ (#{X : Table n n | Reg a a X} : ℝ) * Real.exp (-(k * n * Real.binEntropy p) - c₃ * n) := by
    by_cases h : 2 ≤ k
    · refine le_trans (Nat.cast_le.2 (card_le_card fun X hX => ?_)) (H3 h n (by omega) p p1 p2 a ha)
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hX).2.2⟩
    · have : univ.filter P3 = ∅ := by rw [filter_eq_empty_iff]; rintro X - h'; exact h h'.1
      rw [this, card_empty, Nat.cast_zero]; positivity
  have b1' : (#(univ.filter P1) : ℝ) ≤ (#{X : Table n n | Reg a a X} : ℝ) * Real.exp (-(k * n * Real.binEntropy p) - c₁ * n) := by
    refine le_trans (Nat.cast_le.2 (card_le_card fun X hX => ?_)) b1
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hX).2⟩
  have b2' : (#(univ.filter P2) : ℝ) ≤ (#{X : Table n n | Reg a a X} : ℝ) * Real.exp (-(k * n * Real.binEntropy p) - c₂ * n) := by
    refine le_trans (Nat.cast_le.2 (card_le_card fun X hX => ?_)) b2
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hX).2⟩
  have f1 : (#(univ.filter fun X => P1 (flip X)) : ℝ) ≤ #(univ.filter P1) := Nat.cast_le.2 (le_trans (count_mono _ _ fun _ h => h) ((flip_count P1).trans (count_mono _ _ fun _ h => h)))
  have f2 : (#(univ.filter fun X => P2 (flip X)) : ℝ) ≤ #(univ.filter P2) := Nat.cast_le.2 (le_trans (count_mono _ _ fun _ h => h) ((flip_count P2).trans (count_mono _ _ fun _ h => h)))
  obtain ⟨Tt, hT⟩ : ∃ x, x = (#{X : Table n n | Reg a a X} : ℝ) := ⟨_, rfl⟩
  have Tt0 : 0 ≤ Tt := by rw [hT]; positivity
  obtain ⟨K, hK⟩ : ∃ x, x = -(k * n * Real.binEntropy p) := ⟨_, rfl⟩
  rw [← hT, ← hK] at b1' b2' b3 ⊢
  have sub : ∀ X : Table n n, (Reg a a X ∧ deficiency X = k ∧ (k = 1 → Sparse τ p X) ∧ ¬ LinkForest p k X ∧ ¬ LinkForest p k (transposed X)) →
      P1 X ∨ P1 (flip X) ∨ P2 X ∨ P2 (flip X) ∨ P3 X := by
    rintro X ⟨reg, d, sp, r1, r2⟩
    have d' : n - (tab ℝ X).rank = k := d
    have dq : n - (tab ℚ X).rank ≤ k := by have := rank_real X; omega
    by_cases l1 : LongRel k (scaleW k n) X
    swap
    · exact Or.inl ⟨reg, d'.ge, r1, fun h => l1 h.2⟩
    by_cases l2 : LongRel k (scaleW k n) (flip X)
    swap
    · exact Or.inr (Or.inl ⟨flip_reg reg, by rw [flip_rank]; exact d'.ge, r2, fun h => l2 h.2⟩)
    by_cases s1 : SparseCol σ p X
    · exact Or.inr (Or.inr (Or.inl ⟨reg, dq, l1, s1⟩))
    by_cases s2 : SparseCol σ p (flip X)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨flip_reg reg, by rw [flip_rank]; exact dq, l2, s2⟩)))
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, reg, ⟨d', dq⟩, l1, s1, s2⟩)))
    by_contra h
    have k1 : k = 1 := by omega
    have := sparse_col (sp k1)
    rw [← σk k1] at this
    exact this.elim s1 s2
  have un : (#{X : Table n n | Reg a a X ∧ deficiency X = k ∧ (k = 1 → Sparse τ p X) ∧ ¬ LinkForest p k X ∧ ¬ LinkForest p k (transposed X)} : ℝ) ≤
      #(univ.filter P1) + (#(univ.filter fun X => P1 (flip X)) + (#(univ.filter P2) + (#(univ.filter fun X => P2 (flip X)) + #(univ.filter P3)))) := by
    have h1 : ({X : Table n n | Reg a a X ∧ deficiency X = k ∧ (k = 1 → Sparse τ p X) ∧ ¬ LinkForest p k X ∧ ¬ LinkForest p k (transposed X)} : Finset _) ⊆
        univ.filter P1 ∪ ((univ.filter fun X => P1 (flip X)) ∪ (univ.filter P2 ∪ ((univ.filter fun X => P2 (flip X)) ∪ univ.filter P3))) := by
      intro X hX
      have := sub X (mem_filter.1 hX).2
      simp only [mem_union, mem_filter, mem_univ, true_and]
      exact this
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) _)) _))
    exact_mod_cast h2
  have w : ∀ c', c ≤ c' → Tt * Real.exp (K - c' * n) ≤ Tt * Real.exp (K - c * n) := by
    intro c' h; gcongr
  have w1 := w c₁ (by rw [hc']; exact min_le_left _ _)
  have w2 := w c₂ (by rw [hc']; exact (min_le_right _ _).trans (min_le_left _ _))
  have w3 := w c₃ (by rw [hc']; exact (min_le_right _ _).trans (min_le_right _ _))
  have five : (5 : ℝ) ≤ Real.exp (c / 2 * n) := by
    have : (⌈8 / c⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈8 / c⌉₊ ≤ n)
    have := (Nat.le_ceil (8 / c)).trans this
    rw [div_le_iff₀ c0] at this
    linarith [Real.add_one_le_exp (c / 2 * n)]
  refine le_trans (Nat.cast_le.2 (count_mono _ _ fun _ h => h)) (le_trans un ?_)
  calc _ ≤ 5 * (Tt * Real.exp (K - c * n)) := by linarith
    _ ≤ Real.exp (c / 2 * n) * (Tt * Real.exp (K - c * n)) := by gcongr
    _ = _ := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

end MarginGain.Answer
