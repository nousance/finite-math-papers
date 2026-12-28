module

public import Review.SymmRateProof.Lower

@[expose] public section

/-! # The constructions in each case -/

noncomputable section
namespace FiniteMath.SymmRate
open Finset Matrix FiniteMath.SymmBias
open scoped Classical

theorem dense_first {a m h t : ℕ} (hh : 1 ≤ h) (hm : h ≤ m) (ht : h + a = t) (hol : Bool)
    (r : ℕ → ℕ → Bool) (H : Matrix (Fin h) (Fin h) ℝ) (hH : IsUnit H) (hs : ∀ i j, H i j = H j i)
    (l : ℝ) (hl : (allOnes a h) * H⁻¹ * (allOnes h a) = Matrix.of fun _ _ => l)
    (hr : ∀ i j : ℕ, i ≤ j → a ≤ j → ent hol i j (r i j) = if i < a then 1 else
      H ⟨part a h i, Nat.mod_lt _ hh⟩ ⟨part a h j, Nat.mod_lt _ hh⟩)
    (ω : Fin (a+m) → Fin (a+m) → Bool)
    (hω : ∀ i j : Fin (a+m), i ≤ j → a ≤ (j:ℕ) → ω i j = r i j)
    (hd : ((mat (ent hol) (a+m) ω).submatrix (Fin.castAdd m) (Fin.castAdd m) -
          Matrix.of fun _ _ => l).det ≠ 0) : (mat (ent hol) (a+m) ω).rank = t := by
  let f : Fin (a+m) → Fin h ⊕ Fin a := fun i => if hi : (i:ℕ) < a then Sum.inr ⟨i, hi⟩ else
    Sum.inl ⟨part a h i, Nat.mod_lt _ hh⟩
  have f1 : ∀ i : Fin (a+m), ∀ hi : (i:ℕ) < a, f i = Sum.inr ⟨i, hi⟩ := fun i hi => dif_pos hi
  have f2 : ∀ i : Fin (a+m), ¬ (i:ℕ) < a → f i = Sum.inl ⟨part a h i, Nat.mod_lt _ hh⟩ :=
    fun i hi => dif_neg hi
  have ho : ∀ i j : Fin (a+m), i ≤ j → a ≤ (j:ℕ) → mat (ent hol) (a+m) ω i j = if (i:ℕ) < a then 1 else
      H ⟨part a h i, Nat.mod_lt _ hh⟩ ⟨part a h j, Nat.mod_lt _ hh⟩ := by
    intro i j hij hj
    rw [← hr i j hij hj, ← hω i j hij hj]
    exact ite_eq_left hij
  rw [← ht]
  refine merged_rank _ f ?_ H hH ((mat (ent hol) (a+m) ω).submatrix (Fin.castAdd m) (Fin.castAdd m))
    l hl ?_ hd
  · rintro (k | k)
    · have hk : a + (k:ℕ) < a+m := by have := k.2; omega
      refine ⟨⟨a+k, hk⟩, ?_⟩
      rw [f2 _ (by simp)]
      congr 1; ext
      simp [part, Nat.mod_eq_of_lt k.2]
    · exact ⟨Fin.castAdd m k, f1 _ k.2⟩
  · ext i j
    rw [submatrix_apply]
    by_cases hi : (i:ℕ) < a <;> by_cases hj : (j:ℕ) < a
    · rw [f1 i hi, f1 j hj]; rfl
    · rw [f1 i hi, f2 j hj, ho i j (by change (i:ℕ) ≤ j; omega) (by omega), ite_eq_left hi]; rfl
    · rw [f2 i hi, f1 j hj, mat_symm, ho j i (by change (j:ℕ) ≤ i; omega) (by omega), ite_eq_left hj]; rfl
    · rw [f2 i hi, f2 j hj]
      change _ = H _ _
      rcases le_total i j with hij | hij
      · rw [ho i j hij (by omega), ite_eq_right hi]
      · rw [mat_symm, ho j i hij (by omega), ite_eq_right hj, hs]

theorem no_unlikely (j : ℕ) (P : ℕ → Prop) [DecidablePred P] (h : ∀ i, i < j → ¬ P i) :
    (((range j).filter P).card : ℝ) ≤ 0 := by
  rw [filter_eq_empty_iff.2 fun i hi => h i (mem_range.1 hi)]; simp

theorem lik_false {p : ℝ} (h : p ≤ 1/2) : lik p = false := decide_eq_false (not_lt.2 h)
theorem lik_true {p : ℝ} (h : 1/2 < p) : lik p = true := decide_eq_true h

theorem sparse_first {p : ℝ} (h : p ≤ 1/2) (hol : Bool) {n t : ℕ} (ht : 2 ≤ t) :
    Seeds p hol n t 0 0 := by
  refine ⟨0, fun _ _ => false, fun _ => Or.inl ⟨by omega, rfl⟩, ?_, fun j _ =>
    no_unlikely j _ fun i _ h' => h'.2 (lik_false h).symm⟩
  intro ω h1 h2
  refine corner_rank _ (fun i j hi => ?_) ?_
  · rcases le_total i j with hij | hij
    · have := h1 i j hij (hi.trans hij)
      simp [mat, hij, this, ent]
    · have := h1 j i hij hi
      rw [mat_symm]
      simp [mat, hij, this, ent]
  · have e : ∀ M : Matrix (Fin (t-0)) (Fin (t-0)) ℝ, M - (Matrix.of fun _ _ => (0:ℝ)) = M := by
      intro M; ext i j; simp
    rwa [e] at h2

theorem dense_free_first {p : ℝ} (h : 1/2 < p) {n t : ℕ} (ht : 2 ≤ t) (hn : t ≤ n) :
    Seeds p false n t 1 0 := by
  refine ⟨1, fun _ _ => true, fun h => by simp at h, ?_, fun j _ =>
    no_unlikely j _ fun i _ h' => h'.2 (lik_true h).symm⟩
  refine dense_first (a := t-1) (m := n-(t-1)) (h := 1) le_rfl (show 1 ≤ n-(t-1) by omega) (show 1+(t-1) = t by omega) false (fun _ _ => true) 1 isUnit_one (fun i j => by
    rw [Subsingleton.elim i j]) 1 ?_ ?_
  · ext i j; simp [allOnes, Matrix.mul_apply]
  · intro i j _ _
    have e : ∀ a b : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ) a b = 1 := fun a b => by
      rw [Subsingleton.elim a b, Matrix.one_apply_eq]
    rw [e]; simp [ent]

theorem dense_hollow_first {p : ℝ} (h : 1/2 < p) {n t k : ℕ} (hk : 2 ≤ k) (hkt : k ≤ t) (hn : t ≤ n) :
    Seeds p true n t k ((n:ℝ)/k) := by
  have k2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨(k:ℝ)/(k-1), fun i j => decide (i < t-k ∨ part (t-k) k i ≠ part (t-k) k j),
    fun _ => Or.inr ((one_lt_div (by linarith)).2 (by linarith)), ?_, fun j hj => ?_⟩
  · refine dense_first (a := t-k) (m := n-(t-k)) (h := k) (by omega) (show k ≤ n-(t-k) by omega) (show k+(t-k) = t by omega) true
      (fun i j => decide (i < t-k ∨ part (t-k) k i ≠ part (t-k) k j)) (comp k) (comp_unit hk) (fun i j => by
      simp [comp, eq_comm]) _ (comp_shift hk _) ?_
    intro i j hij hj
    by_cases hi : i < t-k
    · have : i ≠ j := by omega
      simp [ent, hi, this]
    · by_cases he : part (t-k) k i = part (t-k) k j
      · simp [ent, hi, he, comp]
      · have : i ≠ j := fun h => he (by rw [h])
        simp [ent, hi, he, comp, this]
        exact fun h => he (congrArg Fin.val h)
  · by_cases hj' : t-k ≤ j
    · have c := class_count (a := t-k) (h := k) (by omega) (j-(t-k))
      rw [Nat.add_sub_cancel' hj'] at c
      have s : ((range j).filter fun i => (i ≤ j ∧ t-k ≤ j) ∧
          decide (i < t-k ∨ part (t-k) k i ≠ part (t-k) k j) ≠ lik p) ⊆
          (range j).filter fun i => t-k ≤ i ∧ part (t-k) k i = part (t-k) k j := by
        intro i hi
        obtain ⟨h1, _, h2⟩ := mem_filter.1 hi
        rw [lik_true h] at h2
        have h3 : ¬ (i < t-k ∨ part (t-k) k i ≠ part (t-k) k j) := fun h' => h2 (decide_eq_true h')
        push Not at h3
        exact mem_filter.2 ⟨h1, h3⟩
      have := (card_le_card s).trans_eq c
      have h2 : (((j-(t-k))/k : ℕ):ℝ) ≤ (n:ℝ)/k := by
        refine Nat.cast_div_le.trans (div_le_div_of_nonneg_right ?_ (by linarith))
        exact_mod_cast (by omega : j-(t-k) ≤ n)
      exact (Nat.cast_le.2 this).trans h2
    · rw [filter_eq_empty_iff.2 fun i _ h' => hj' h'.1.2]
      simp only [card_empty, Nat.cast_zero]; positivity

theorem sparse_even_hubs {p : ℝ} (h : p ≤ 1/2) (hol : Bool) {n a : ℕ} (ha : 2*a ≤ n) :
    Hubs p hol n (2*a) a 0 := by
  have e : (Matrix.of fun i j : Fin (n-a) => ent hol i j false).rank = 0 := by
    have : (Matrix.of fun i j : Fin (n-a) => ent hol i j false) = 0 := by ext i j; simp [ent]
    rw [this, rank_zero]
  refine ⟨by omega, fun _ _ => false, fun _ _ => rfl, by rw [e]; omega, by rw [e]; omega, fun j _ =>
    no_unlikely j _ fun i _ h' => h'.2 (lik_false h).symm⟩

theorem sparse_odd_hubs {p : ℝ} (h : p ≤ 1/2) (hol : Bool) {n a : ℕ} (ha : 2*a+3 ≤ n) :
    Hubs p hol n (2*a+3) a 3 := by
  have e : (Matrix.of fun i j : Fin (n-a) => ent hol i j
      (decide ((i:ℕ) < 3 ∧ (j:ℕ) < 3 ∧ (i:ℕ) ≠ j))).rank = 3 := by
    obtain ⟨m, hm⟩ : ∃ m, n-a = 3+m := ⟨n-a-3, by omega⟩
    rw [hm]
    convert triangle_rank m using 2
    ext i j
    by_cases hc : (i:ℕ) < 3 ∧ (j:ℕ) < 3 ∧ (i:ℕ) ≠ j
    · simp [ent, hc]
    · simp only [of_apply, ent]; rw [decide_eq_false hc]; simp [hc]
  refine ⟨by omega, fun i j => decide (i < 3 ∧ j < 3 ∧ i ≠ j), fun i j => ?_, ?_, ?_, fun j _ => ?_⟩
  · exact decide_eq_decide.2 ⟨fun h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  · rw [e]; omega
  · rw [e]; omega
  · by_cases hj : j ≤ 3
    · refine (Nat.cast_le.2 (card_filter_le _ _)).trans ?_
      rw [card_range]; exact_mod_cast hj
    · refine (no_unlikely j _ fun i _ h' => h'.2 ?_).trans (by norm_num)
      rw [lik_false h]; exact decide_eq_false (by omega)

theorem dense_free_odd_hubs {p : ℝ} (h : 1/2 < p) {n a : ℕ} (ha : 2*a+1 ≤ n) :
    Hubs p false n (2*a+1) a 0 := by
  have e : (Matrix.of fun i j : Fin (n-a) => ent false i j true).rank = 1 := by
    have : (Matrix.of fun i j : Fin (n-a) => ent false i j true) = Matrix.of fun _ _ => 1 := by
      ext i j; simp [ent]
    rw [this, ones_rank (by omega)]
  refine ⟨by omega, fun _ _ => true, fun _ _ => rfl, by rw [e]; omega, by rw [e]; omega, fun j _ =>
    no_unlikely j _ fun i _ h' => h'.2 (lik_true h).symm⟩

theorem dense_free_even_hubs {p : ℝ} (h : 1/2 < p) {n a : ℕ} (ha : 2*a+2 ≤ n) :
    Hubs p false n (2*a+2) a 0 := by
  have e : (Matrix.of fun i j : Fin (n-a) => ent false i j (decide ¬ ((i:ℕ) = 0 ∧ (j:ℕ) = 0))).rank = 2 := by
    have : (Matrix.of fun i j : Fin (n-a) => ent false i j (decide ¬ ((i:ℕ) = 0 ∧ (j:ℕ) = 0))) =
        Matrix.of fun i j : Fin (n-a) => if (i:ℕ) = 0 ∧ (j:ℕ) = 0 then 0 else 1 := by
      ext i j
      by_cases hc : (i:ℕ) = 0 ∧ (j:ℕ) = 0
      · simp [ent, hc]
      · simp only [of_apply, ent]; rw [decide_eq_true hc]; simp [hc]
    rw [this, near_ones_rank (by omega)]
  refine ⟨by omega, fun i j => decide ¬ (i = 0 ∧ j = 0), fun i j => by simp only [and_comm], ?_, ?_,
    fun j _ => no_unlikely j _ fun i hi h' => h'.2 ?_⟩
  · rw [e]; omega
  · rw [e]; omega
  · rw [lik_true h]; exact decide_eq_true (by omega)

theorem dense_hollow_hubs {p : ℝ} (h : 1/2 < p) {n a k : ℕ} (hk : 2 ≤ k) (ha : 2*a+k ≤ n) :
    Hubs p true n (2*a+k) a ((n:ℝ)/k) := by
  have e : (Matrix.of fun i j : Fin (n-a) => ent true i j (decide ((i:ℕ) % k ≠ (j:ℕ) % k))).rank = k := by
    have : (Matrix.of fun i j : Fin (n-a) => ent true i j (decide ((i:ℕ) % k ≠ (j:ℕ) % k))) =
        Matrix.of fun i j : Fin (n-a) => if (i:ℕ) % k = (j:ℕ) % k then 0 else 1 := by
      ext i j
      by_cases hc : (i:ℕ) % k = (j:ℕ) % k
      · simp [ent, hc]
      · have : (i:ℕ) ≠ j := fun h => hc (by rw [h])
        simp [ent, hc, this]
    rw [this, multipartite_rank hk (by omega)]
  refine ⟨by omega, fun i j => decide (i % k ≠ j % k), fun i j => by simp only [ne_comm], ?_, ?_,
    fun j hj => ?_⟩
  · rw [e]; omega
  · rw [e]; omega
  · have s : ((range j).filter fun i => (i ≤ j ∧ j < n-a) ∧ decide (i % k ≠ j % k) ≠ lik p) ⊆
          (range j).filter fun i => i % k = j % k := by
      intro i hi
      obtain ⟨h1, _, h2⟩ := mem_filter.1 hi
      rw [lik_true h] at h2
      exact mem_filter.2 ⟨h1, by by_contra h3; exact h2 (decide_eq_true h3)⟩
    have := (card_le_card s).trans_eq (count_mod k (by omega) j)
    refine (Nat.cast_le.2 this).trans (Nat.cast_div_le.trans ?_)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hj.le) (Nat.cast_nonneg k)

end FiniteMath.SymmRate
