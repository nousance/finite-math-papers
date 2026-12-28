module

public import Review.MarginMatchProof.Facts

@[expose] public section

/-! # Theorem 14.1 -/

noncomputable section
namespace MarginMatch
open Finset MarginLowRank.Answer MarginPairs
open scoped Classical

/-- From bounds relative to A to the statement 1 + o(1). -/
lemma close {A x e δ : ℝ} (A0 : 0 < A) (he : 5 * e ≤ δ) (e0 : 0 < e) (h1 : (1 - 2 * e) * A ≤ x) (h2 : x ≤ (1 + 3 * e) * A) :
    |x / A - 1| ≤ δ := by
  have a1 : 1 - 2 * e ≤ x / A := by rwa [le_div_iff₀ A0]
  have a2 : x / A ≤ 1 + 3 * e := by rwa [div_le_iff₀ A0]
  rw [abs_le]; constructor <;> linarith

lemma share {A x y e δ : ℝ} (A0 : 0 < A) (he : 5 * e ≤ δ) (e0 : 0 < e) (e1 : e ≤ 1 / 10)
    (h1 : (1 - 2 * e) * A ≤ y) (h0 : y ≤ x) (h2 : x ≤ (1 + 3 * e) * A) : 1 - δ ≤ y / x := by
  have x0 : 0 < x := lt_of_lt_of_le (mul_pos (by linarith) A0) (h1.trans h0)
  rw [le_div_iff₀ x0]
  have a1 : (1 - δ) * x ≤ (1 - 5 * e) * x := by gcongr
  have a2 : (1 - 5 * e) * x ≤ (1 - 5 * e) * ((1 + 3 * e) * A) := mul_le_mul_of_nonneg_left h2 (by linarith)
  nlinarith [mul_pos (mul_pos e0 e0) A0]

/-- The four conclusions for a pair of events E at deficiency at least k and exactly k. -/
def Leads (δ A : ℝ) (m n a c k : ℕ) (E M : (Fin m → Fin n → Bool) → Prop) : Prop :=
  |pr m n a c (fun X => k ≤ deficiency X ∧ E X) / A - 1| ≤ δ ∧
  |pr m n a c (fun X => deficiency X = k ∧ E X) / A - 1| ≤ δ ∧
  1 - δ ≤ pr m n a c (fun X => (k ≤ deficiency X ∧ E X) ∧ M X) / pr m n a c (fun X => k ≤ deficiency X ∧ E X) ∧
  1 - δ ≤ pr m n a c (fun X => (deficiency X = k ∧ E X) ∧ M X) / pr m n a c (fun X => deficiency X = k ∧ E X)

/-- The bookkeeping common to all parts: M is the union of the matchings and T the higher tail. -/
lemma leads {m n a c k : ℕ} {E M : (Fin m → Fin n → Bool) → Prop} {A e δ : ℝ} (A0 : 0 < A) (he : 5 * e ≤ δ)
    (e0 : 0 < e) (e1 : e ≤ 1 / 10) (hM : ∀ X, Regular a c X → M X → k ≤ deficiency X)
    (hE : ∀ X, Regular a c X → M X → deficiency X = k → E X)
    (low : (1 - e) * A ≤ pr m n a c M) (tail : pr m n a c (fun X => k + 1 ≤ deficiency X) ≤ e * A)
    (up : pr m n a c (fun X => k ≤ deficiency X ∧ E X) ≤ (1 + 3 * e) * A) : Leads δ A m n a c k E M := by
  have b1 : (1 - 2 * e) * A ≤ pr m n a c (fun X => (deficiency X = k ∧ E X) ∧ M X) := by
    have := pr_or (m := m) (n := n) (a := a) (c := c) (E := M) (F := fun X => (deficiency X = k ∧ E X) ∧ M X)
      (G := fun X => k + 1 ≤ deficiency X) (fun X hX h => by
        have h1 := hM X hX h
        rcases Nat.lt_or_ge k (deficiency X) with h2 | h2
        · exact Or.inr h2
        · have h3 : deficiency X = k := le_antisymm h2 h1
          exact Or.inl ⟨⟨h3, hE X hX h h3⟩, h⟩)
    linarith
  have b2 : pr m n a c (fun X => (deficiency X = k ∧ E X) ∧ M X) ≤ pr m n a c (fun X => deficiency X = k ∧ E X) :=
    pr_mono fun X _ h => h.1
  have b3 : pr m n a c (fun X => deficiency X = k ∧ E X) ≤ pr m n a c (fun X => k ≤ deficiency X ∧ E X) :=
    pr_mono fun X _ h => ⟨h.1.ge, h.2⟩
  have b4 : pr m n a c (fun X => (deficiency X = k ∧ E X) ∧ M X) ≤ pr m n a c (fun X => (k ≤ deficiency X ∧ E X) ∧ M X) :=
    pr_mono fun X _ h => ⟨⟨h.1.1.ge, h.1.2⟩, h.2⟩
  have b5 : pr m n a c (fun X => (k ≤ deficiency X ∧ E X) ∧ M X) ≤ pr m n a c (fun X => k ≤ deficiency X ∧ E X) :=
    pr_mono fun X _ h => h.1
  exact ⟨close A0 he e0 (b1.trans (b2.trans b3)) up, close A0 he e0 (b1.trans b2) (b3.trans up),
    share A0 he e0 e1 (b1.trans b4) b5 up, share A0 he e0 e1 b1 b2 (b3.trans up)⟩

theorem rectangle (cgm : DenseEnumeration) {L η δ : ℝ} (hL : 0 < L) (hη : 0 < η) (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → L * n ≤ m → m < n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
        Leads δ (expected k m n a p) m n a c k (fun _ => True) (Matching p k) := by
  by_cases hη1 : η ≤ 1 / 2
  swap
  · exact ⟨0, fun m n _ _ _ p p1 p2 => absurd (p1.trans p2) (by linarith)⟩
  obtain ⟨e, he⟩ : ∃ e, e = min (δ / 5) (1 / 10) := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  have e1 : 5 * e ≤ δ := by have := min_le_left (δ / 5) (1 / 10); rw [← he] at this; linarith
  have e2 : e ≤ 1 / 10 := by rw [he]; exact min_le_right _ _
  obtain ⟨n₁, h1⟩ := facts cgm hk hL hη hη1 e0
  obtain ⟨C, C0, n₂, h2⟩ := MarginGain.Answer.rectangle hL hη hk
  obtain ⟨n₃, h3⟩ := gain_small k hL hη e0 C0
  refine ⟨max n₁ (max n₂ n₃), ?_⟩
  intro m n hn hm hmn p p1 p2 a c ha hc
  obtain ⟨room, A0, f1, f2, f3, f4, -⟩ := h1 m n (by omega) hm hmn.le p p1 p2 a c ha hc
  have g : pr m n a c (fun X => k ≤ deficiency X ∧ ¬ MarginGain.Answer.LinkForest p k X) ≤ e * expected k m n a p :=
    le_trans (h2 m n (by omega) hm hmn p p1 p2 a c ha hc) (h3 m n (by omega) hm p p1 p2 a ha)
  refine leads A0 e1 e0 e2 (fun X hX h => matching_deficit hX hc (by omega) h) (fun _ _ _ _ => trivial) f1 f3 ?_
  have s1 := pr_or (m := m) (n := n) (a := a) (c := c) (E := fun X => k ≤ deficiency X ∧ True)
    (F := fun X => k ≤ deficiency X ∧ ¬ MarginGain.Answer.LinkForest p k X) (G := fun X => MarginGain.Answer.LinkForest p k X)
    (fun X _ h => by
      by_cases h' : MarginGain.Answer.LinkForest p k X
      · exact Or.inr h'
      · exact Or.inl ⟨h.1, h'⟩)
  have s2 := pr_or (m := m) (n := n) (a := a) (c := c) (E := fun X => MarginGain.Answer.LinkForest p k X)
    (F := fun X => MarginGain.Answer.LinkForest p k X ∧ ¬ Matching p k X) (G := Matching p k)
    (fun X _ h => by
      by_cases h' : Matching p k X
      · exact Or.inr h'
      · exact Or.inl ⟨h, h'⟩)
  linarith

lemma pr_tr {n a : ℕ} (P : (Fin n → Fin n → Bool) → Prop) : pr n n a a (fun X => P (tr X)) = pr n n a a P := by
  unfold pr
  congr 2
  refine card_bij' (fun X _ => tr X) (fun X _ => tr X) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro X hX
    have hX := (mem_filter.1 hX).2
    exact mem_filter.2 ⟨mem_univ _, tr_reg hX.1, hX.2⟩
  · intro X hX
    have hX := (mem_filter.1 hX).2
    exact mem_filter.2 ⟨mem_univ _, tr_reg hX.1, hX.2⟩

/-- A matching of k links between rows or between columns. -/
def Either {n : ℕ} (p : ℝ) (k : ℕ) (X : Fin n → Fin n → Bool) : Prop := Matching p k X ∨ Matching p k (tr X)

/-- Squares, for an event E between the matchings and the event S_tau at deficiency k. -/
theorem square (cgm : DenseEnumeration) {η τ δ : ℝ} (hη : 0 < η) (hτ : 0 < τ) (hτ1 : τ < η * (1 - η))
    (hτ2 : Real.binEntropy τ + τ * Real.log 2 < Real.binEntropy η) (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k)
    (E : ∀ n : ℕ, ℝ → (Fin n → Fin n → Bool) → Prop) (n₅ : ℕ)
    (hE : ∀ n : ℕ, n₅ ≤ n → ∀ (p : ℝ) (a : ℕ), (a : ℝ) = p * n → ∀ X : Fin n → Fin n → Bool, Regular a a X →
      deficiency X = k → (Either p k X → E n p X) ∧ (k = 1 → E n p X → MarginGain.Answer.Sparse τ p X)) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
        Leads δ (2 * expected k n n a p) n n a a k (E n p) (Either p k) := by
  by_cases hη1 : η ≤ 1 / 2
  swap
  · exact ⟨0, fun n _ p p1 p2 => absurd (p1.trans p2) (by linarith)⟩
  obtain ⟨e, he⟩ : ∃ e, e = min (δ / 5) (1 / 10) := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  have e1 : 5 * e ≤ δ := by have := min_le_left (δ / 5) (1 / 10); rw [← he] at this; linarith
  have e2 : e ≤ 1 / 10 := by rw [he]; exact min_le_right _ _
  obtain ⟨n₁, h1⟩ := facts cgm hk one_pos hη hη1 (show 0 < e / 2 by positivity)
  obtain ⟨C, C0, n₂, h2⟩ := MarginGain.Answer.square hη hτ hτ1 hτ2 hk
  obtain ⟨n₃, h3⟩ := gain_small k one_pos hη (show 0 < e / 2 by positivity) C0
  obtain ⟨n₄, h4⟩ := both_small cgm hk hη hη1 (show 0 < e / 2 by positivity)
  refine ⟨max n₁ (max n₂ (max n₃ (max n₄ n₅))), ?_⟩
  intro n hn p p1 p2 a ha
  have hE := hE n (by omega) p a ha
  obtain ⟨room, A0, f1, f2, f3, f4, -⟩ := h1 n n (by omega) (by rw [one_mul]) le_rfl p p1 p2 a a ha ha
  have b := h4 n (by omega) p p1 p2 a ha
  have g : pr n n a a (fun X => deficiency X = k ∧ (k = 1 → MarginGain.Answer.Sparse τ p X) ∧
      ¬ MarginGain.Answer.LinkForest p k X ∧ ¬ MarginGain.Answer.LinkForest p k (tr X)) ≤ e / 2 * expected k n n a p :=
    le_trans (h2 n (by omega) p p1 p2 a ha) (h3 n n (by omega) (by rw [one_mul]) p p1 p2 a ha)
  obtain ⟨A, hA⟩ : ∃ A, A = expected k n n a p := ⟨_, rfl⟩
  rw [← hA] at A0 f1 f2 f3 f4 b g ⊢
  have ie := pr_and (m := n) (n := n) (a := a) (c := a) (Matching p k) (fun X => Matching p k (tr X))
  rw [pr_tr (Matching p k)] at ie
  have ie' : pr n n a a (Matching p k) + pr n n a a (Matching p k) = pr n n a a (Either p k) +
      pr n n a a (fun X => Matching p k X ∧ Matching p k (tr X)) := ie
  have b0 := pr_nonneg (m := n) (n := n) (a := a) (c := a) (fun X => Matching p k X ∧ Matching p k (tr X))
  have f4' : pr n n a a (fun X => MarginGain.Answer.LinkForest p k (tr X) ∧ ¬ Matching p k (tr X)) ≤ e / 2 * A := by
    rw [pr_tr fun X => MarginGain.Answer.LinkForest p k X ∧ ¬ Matching p k X]; exact f4
  refine leads (by positivity) e1 e0 e2 ?_ (fun X hX h d => (hE X hX d).1 h) (by linarith) (by linarith) ?_
  · rintro X hX (h | h)
    · exact matching_deficit hX ha (by omega) h
    · rw [← tr_deficiency]; exact matching_deficit (tr_reg hX) ha (by omega) h
  let P1 : (Fin n → Fin n → Bool) → Prop := fun X => deficiency X = k ∧ (k = 1 → MarginGain.Answer.Sparse τ p X) ∧
      ¬ MarginGain.Answer.LinkForest p k X ∧ ¬ MarginGain.Answer.LinkForest p k (tr X)
  let P2 : (Fin n → Fin n → Bool) → Prop := fun X => MarginGain.Answer.LinkForest p k X ∧ ¬ Matching p k X
  let P3 : (Fin n → Fin n → Bool) → Prop := fun X => MarginGain.Answer.LinkForest p k (tr X) ∧ ¬ Matching p k (tr X)
  have s1 := pr_or (m := n) (n := n) (a := a) (c := a) (E := fun X => k ≤ deficiency X ∧ E n p X)
    (F := fun X => k + 1 ≤ deficiency X) (G := fun X => P1 X ∨ P2 X ∨ P3 X ∨ Either p k X)
    (fun X hX h => by
      rcases Nat.lt_or_ge k (deficiency X) with d | d
      · exact Or.inl d
      right
      have d : deficiency X = k := le_antisymm d h.1
      by_cases u1 : Matching p k X
      · exact Or.inr (Or.inr (Or.inr (Or.inl u1)))
      by_cases u2 : Matching p k (tr X)
      · exact Or.inr (Or.inr (Or.inr (Or.inr u2)))
      by_cases l1 : MarginGain.Answer.LinkForest p k X
      · exact Or.inr (Or.inl ⟨l1, u1⟩)
      by_cases l2 : MarginGain.Answer.LinkForest p k (tr X)
      · exact Or.inr (Or.inr (Or.inl ⟨l2, u2⟩))
      exact Or.inl ⟨d, fun k1 => (hE X hX d).2 k1 h.2, l1, l2⟩)
  have s2 := pr_or (m := n) (n := n) (a := a) (c := a) (E := fun X => P1 X ∨ P2 X ∨ P3 X ∨ Either p k X)
    (F := P1) (G := fun X => P2 X ∨ P3 X ∨ Either p k X) (fun X _ h => h)
  have s3 := pr_or (m := n) (n := n) (a := a) (c := a) (E := fun X => P2 X ∨ P3 X ∨ Either p k X)
    (F := P2) (G := fun X => P3 X ∨ Either p k X) (fun X _ h => h)
  have s4 := pr_or (m := n) (n := n) (a := a) (c := a) (E := fun X => P3 X ∨ Either p k X)
    (F := P3) (G := Either p k) (fun X _ h => h)
  have g' : pr n n a a P1 ≤ e / 2 * A := g
  have f' : pr n n a a P2 ≤ e / 2 * A := f4
  have f'' : pr n n a a P3 ≤ e / 2 * A := f4'
  have eA : 0 < e * A := by positivity
  linarith

/-- Part 2. -/
theorem square_many (cgm : DenseEnumeration) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) {k : ℕ} (hk : 2 ≤ k) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
        Leads δ (2 * expected k n n a p) n n a a k (fun _ => True) (Either p k) := by
  by_cases hη1 : η ≤ 1 / 2
  swap
  · exact ⟨0, fun n _ p p1 p2 => absurd (p1.trans p2) (by linarith)⟩
  obtain ⟨τ, t0, t1, t2⟩ := MarginGain.Answer.small_tau hη hη1
  exact square cgm hη t0 t1 t2 hδ (by omega) (fun _ _ _ => True) 0
    fun n _ p a _ X _ _ => ⟨fun _ => trivial, fun h => by omega⟩

lemma link_of_matching {m n : ℕ} {p : ℝ} {X : Fin m → Fin n → Bool} (h : Matching p 1 X) : ∃ i i', i ≠ i' ∧ Linked p X i i' := by
  obtain ⟨ρ, h⟩ := h
  exact ⟨_, _, fun e => by simpa using ρ.injective e, h 0⟩

/-- Part 3 with a vanishing minor. -/
theorem square_minor (cgm : DenseEnumeration) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
        Leads δ (2 * expected 1 n n a p) n n a a 1 (Minor p) (Either p 1) := by
  by_cases hη1 : η ≤ 1 / 2
  swap
  · exact ⟨0, fun n _ p p1 p2 => absurd (p1.trans p2) (by linarith)⟩
  obtain ⟨τ, t0, t1, t2⟩ := MarginGain.Answer.small_tau hη hη1
  obtain ⟨n₁, h1⟩ := large t0 2
  refine square cgm hη t0 t1 t2 hδ le_rfl (fun _ p X => Minor p X) (max n₁ 4) ?_
  intro n hn p a ha X hX d
  constructor
  · rintro (h | h)
    · obtain ⟨i, i', ne, l⟩ := link_of_matching h
      exact link_minor (by omega) ne l
    · obtain ⟨i, i', ne, l⟩ := link_of_matching h
      exact minor_tr (link_minor (by omega) ne l)
  · intro _ h
    exact minor_sparse (by omega) (h1 n (by omega)) ha hX d.le h

/-- Part 3 with a sparse vector. -/
theorem square_sparse (cgm : DenseEnumeration) {η τ δ : ℝ} (hη : 0 < η) (hτ : 0 < τ) (hτ1 : τ < η * (1 - η))
    (hτ2 : Real.binEntropy τ + τ * Real.log 2 < Real.binEntropy η) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
        Leads δ (2 * expected 1 n n a p) n n a a 1 (MarginGain.Answer.Sparse τ p) (Either p 1) := by
  obtain ⟨n₁, h1⟩ := large hτ 2
  refine square cgm hη hτ hτ1 hτ2 hδ le_rfl (fun _ p X => MarginGain.Answer.Sparse τ p X) (max n₁ 4) ?_
  intro n hn p a ha X hX d
  constructor
  · rintro (h | h)
    · obtain ⟨i, i', ne, l⟩ := link_of_matching h
      exact link_sparse (by omega) (h1 n (by omega)) ha hX d.le ne l
    · obtain ⟨i, i', ne, l⟩ := link_of_matching h
      exact sparse_tr (link_sparse (by omega) (h1 n (by omega)) ha (tr_reg hX) (by rw [tr_deficiency]; exact d.le) ne l)
  · exact fun _ h => h

end MarginMatch
