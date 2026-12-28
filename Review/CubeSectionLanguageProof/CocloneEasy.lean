module

public import Review.CubeSectionLanguageProof.CocloneBridge
public import Review.CubeSectionLanguageProof.LangClauses
public import Review.CubeSectionLanguageProof.AsFormulas
public import Review.CubeSectionLanguageProof.Sorting
public import Review.CubeSectionProof.FixedGrowth

@[expose] public section

/-! # Corollary 11.7: clones with `x + y + z` or with `maj`

The solutions of a formula over `Inv C` are preserved by the operations of `C`. With `x + y + z` in `C`
they are empty or a translate of a subspace, so their number is zero or a power of two. With `maj` in
`C` they are determined by their projections to pairs of coordinates, each of which is a system of
clauses with two literals. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionCoclones.Bridge

open Finset Filter
open scoped Classical

variable {C : ∀ m, Set (Operation m)}

theorem mem_solutions {k : ℕ} (φ : Formula k) (x : Fin k → ZMod 2) :
    x ∈ φ.solutions ↔ ∀ j, (fun i => x (φ.var j i)) ∈ (φ.rel j).tuples :=
  mem_filter.trans ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

/-- The solutions of a formula over `Inv C` are preserved by the operations of `C`. -/
theorem solutions_preserved {k : ℕ} {φ : Formula k} (hφ : ∀ j, φ.rel j ∈ Inv C) {m : ℕ}
    {f : Operation m} (hf : f ∈ C m) (t : Fin m → Fin k → ZMod 2) (ht : ∀ i, t i ∈ φ.solutions) :
    (fun l => f fun i => t i l) ∈ φ.solutions := by
  rw [mem_solutions]
  exact fun j => hφ j m f hf (fun i l => t i (φ.var j l)) fun i => (mem_solutions φ _).1 (ht i) j

/-- Corollary 11.7, first item. -/
theorem xor_case_proof (C : ∀ m, Set (Operation m)) (h : minority ∈ C 3) (k : ℕ) :
    ∀ q ∈ counts (Inv C) k, q = 0 ∨ ∃ e : ℕ, q = 2^e := by
  rintro q ⟨φ, hφ, rfl⟩
  rcases φ.solutions.eq_empty_or_nonempty with h0 | hne
  · exact Or.inl (by rw [h0, card_empty])
  right
  have hc : CubeSectionLanguages.Lang.Closed3 (φ.solutions : Set (Fin k → ZMod 2)) := by
    intro x hx y hy z hz
    refine mem_coe.2 (solutions_preserved hφ h ![x, y, z] ?_)
    intro i
    fin_cases i
    · exact mem_coe.1 hx
    · exact mem_coe.1 hy
    · exact mem_coe.1 hz
  obtain ⟨e, he⟩ := CubeSectionLanguages.Lang.closed3_card hc hne
  exact ⟨e, by rw [← he, Set.ncard_coe_finset]⟩

/-! ## The majority operation -/

/-- The majority of three values of which two are equal to `a`. -/
theorem maj_eq {a u v w : ZMod 2} (h : (u = a ∧ v = a) ∨ (u = a ∧ w = a) ∨ (v = a ∧ w = a)) :
    maj ![u, v, w] = a := by
  revert a u v w; decide

/-- A set preserved by `maj` contains each `x` that agrees with one of its elements at any two
coordinates. -/
theorem mem_of_pairs {k : ℕ} (hk : 1 ≤ k) {S : Finset (Fin k → ZMod 2)}
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, (fun l => maj ![a l, b l, c l]) ∈ S) {x : Fin k → ZMod 2}
    (h : ∀ i j, ∃ a ∈ S, a i = x i ∧ a j = x j) : x ∈ S := by
  have key : ∀ (n : ℕ) (I : Finset (Fin k)), #I = n → ∃ a ∈ S, ∀ i ∈ I, a i = x i := by
    intro n
    induction n with
    | zero =>
      intro I hI
      obtain ⟨a, ha, -⟩ := h ⟨0, hk⟩ ⟨0, hk⟩
      exact ⟨a, ha, by simp [card_eq_zero.1 hI]⟩
    | succ n ih =>
      intro I hI
      rcases le_or_gt 3 #I with h3 | h3
      · obtain ⟨i₁, h1, i₂, h2, i₃, h3, h12, h13, h23⟩ := two_lt_card.1 h3
        obtain ⟨a, ha, ha'⟩ := ih (I.erase i₁) (by rw [card_erase_of_mem h1]; omega)
        obtain ⟨b, hb, hb'⟩ := ih (I.erase i₂) (by rw [card_erase_of_mem h2]; omega)
        obtain ⟨c, hc, hc'⟩ := ih (I.erase i₃) (by rw [card_erase_of_mem h3]; omega)
        refine ⟨_, hS a ha b hb c hc, fun i hi => maj_eq ?_⟩
        by_cases e1 : i = i₁
        · subst e1
          exact Or.inr (Or.inr ⟨hb' _ (mem_erase.2 ⟨h12, hi⟩), hc' _ (mem_erase.2 ⟨h13, hi⟩)⟩)
        by_cases e2 : i = i₂
        · subst e2
          exact Or.inr (Or.inl ⟨ha' _ (mem_erase.2 ⟨e1, hi⟩), hc' _ (mem_erase.2 ⟨h23, hi⟩)⟩)
        · exact Or.inl ⟨ha' _ (mem_erase.2 ⟨e1, hi⟩), hb' _ (mem_erase.2 ⟨e2, hi⟩)⟩
      · obtain ⟨i, j, hij⟩ : ∃ i j, I ⊆ {i, j} := by
          have hI12 : #I = 1 ∨ #I = 2 := by omega
          rcases hI12 with h1 | h2
          · obtain ⟨i, rfl⟩ := card_eq_one.1 h1
            exact ⟨i, i, by simp⟩
          · obtain ⟨i, j, -, rfl⟩ := card_eq_two.1 h2
            exact ⟨i, j, subset_rfl⟩
        obtain ⟨a, ha, h1, h2⟩ := h i j
        refine ⟨a, ha, fun l hl => ?_⟩
        rcases mem_insert.1 (hij hl) with rfl | hl'
        · exact h1
        · rw [mem_singleton.1 hl']; exact h2
  obtain ⟨a, ha, hax⟩ := key _ univ rfl
  rwa [← show a = x from funext fun i => hax i (mem_univ i)]

/-- The clause of arity two that excludes the pair `(u, v)`. -/
def pairClause (u v : ZMod 2) : CubeSectionLanguages.Relation := ⟨2, by norm_num, {![u, v]}ᶜ⟩

theorem pairClause_mem (u v : ZMod 2) : pairClause u v ∈ CubeSectionLanguages.clauses2 :=
  ⟨le_rfl, ![u, v], rfl⟩

theorem mem_pairClause {u v a b : ZMod 2} {t : Fin 2 → ZMod 2} (h0 : t 0 = a) (h1 : t 1 = b) :
    t ∈ (pairClause u v).tuples ↔ ¬ (a = u ∧ b = v) := by
  refine not_congr ?_
  show t = ![u, v] ↔ _
  constructor
  · rintro rfl
    exact ⟨h0.symm, h1.symm⟩
  · rintro ⟨rfl, rfl⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1

/-- Corollary 11.7, second item, first sentence. -/
theorem maj_counts (h : maj ∈ C 3) (k : ℕ) : counts (Inv C) k ⊆ counts clauses2 k := by
  rw [counts_eq clauses2, clauses2_eq]
  rintro q ⟨φ, hφ, rfl⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hs : φ.solutions = univ := by
      ext x
      rw [mem_solutions]
      simp only [mem_univ, iff_true]
      exact fun j => (φ.var j ⟨0, (φ.rel j).one_le⟩).elim0
    have := CubeSectionLanguages.Lang.full_mem_counts CubeSectionLanguages.clauses2 0
    rw [hs, card_univ]
    simpa using this
  have hS : ∀ a ∈ φ.solutions, ∀ b ∈ φ.solutions, ∀ c ∈ φ.solutions,
      (fun l => maj ![a l, b l, c l]) ∈ φ.solutions := by
    intro a ha b hb c hc
    have h1 := solutions_preserved hφ h ![a, b, c] (by
      intro i
      fin_cases i
      · exact ha
      · exact hb
      · exact hc)
    convert h1 using 3 with l
    funext i
    fin_cases i <;> rfl
  let ι := {q : (Fin k × Fin k) × (ZMod 2 × ZMod 2) //
    ¬ ∃ a ∈ φ.solutions, a q.1.1 = q.2.1 ∧ a q.1.2 = q.2.2}
  refine CubeSectionLanguages.Lang.counts_of_mem (ι := ι) (Fintype.card_fin k)
    (fun t => pairClause t.1.2.1 t.1.2.2) (fun t => pairClause_mem _ _)
    (fun t => ![t.1.1.1, t.1.1.2]) φ.solutions fun x => ?_
  constructor
  · intro hx t
    refine (mem_pairClause (a := x t.1.1.1) (b := x t.1.1.2) rfl rfl).2 fun hc => ?_
    exact t.2 ⟨x, hx, hc.1, hc.2⟩
  · intro hx
    refine mem_of_pairs hk hS fun i j => ?_
    by_contra hc
    exact (mem_pairClause (a := x i) (b := x j) rfl rfl).1 (hx ⟨((i, j), (x i, x j)), hc⟩) ⟨rfl, rfl⟩

theorem ca_clauses2 : CubeSectionLanguages.CA CubeSectionLanguages.clauses2 :=
  CubeSectionLanguages.Lang.ca_arity_two fun _ hR => hR.1

/-- Corollary 11.7, second item, the sums of powers of two. -/
theorem maj_sums (h : maj ∈ C 3) {α : ℝ} (h0 : 0 < α) (k : ℕ) :
    ∀ q ∈ counts (Inv C) k, α * 2^k ≤ q → IsPowerSum (4^steps α) q := by
  intro q hq hα
  have hq' := maj_counts h k hq
  rw [counts_eq] at hq'
  have := CubeSectionLanguages.Lang.power_counts ca_clauses2 2 (fun R hR _ => hR.1) h0 k q hq' hα
  rwa [pow_mul] at this

/-- Corollary 11.7, second item, the number of the counts. -/
theorem maj_growth (h : maj ∈ C 3) (d : ℕ) (α : ℝ) (lo : 1 < α * 2^(d+1)) (hi : α * 2^d ≤ 1) :
    ∃ K : ℕ, ∀ᶠ k in atTop, {q ∈ counts (Inv C) k | α * 2^k ≤ q}.ncard ≤ K * (k+1)^(2^d-1) := by
  have h0 : 0 < α := by
    by_contra hc
    have : α * 2^(d+1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (by positivity)
    linarith
  obtain ⟨K, -, hK⟩ := (_root_.CubeSections.fixed_growth lo hi).2.1
  refine ⟨K, ?_⟩
  filter_upwards [hK, eventually_ge_atTop 1] with k hk hk1
  refine le_trans (Set.ncard_le_ncard ?_ (_root_.CubeSections.linear_finite k α)) hk.2
  intro q hq
  have hq' := maj_counts h k hq.1
  rw [counts_eq] at hq'
  have h1 := CubeSectionLanguages.Lang.count_sizes
    ((CubeSectionLanguages.Lang.as_formulas_proof k hk1).2.2 hq')
  have hne : q ≠ 0 := by
    rintro rfl
    have h2 := hq.2
    have h3 : 0 < α * 2^k := by positivity
    push_cast at h2
    linarith
  exact ⟨h1.resolve_right hne, hq.2⟩

/-- Corollary 11.7, second item. -/
theorem maj_case_proof (C : ∀ m, Set (Operation m)) (h : maj ∈ C 3) :
    (∀ k, counts (Inv C) k ⊆ counts clauses2 k) ∧
    (∀ α : ℝ, 0 < α → α ≤ 1 → ∀ k, ∀ q ∈ counts (Inv C) k, α * 2^k ≤ q →
      IsPowerSum (4^steps α) q) ∧
    ∀ (d : ℕ) (α : ℝ), 1 < α * 2^(d+1) → α * 2^d ≤ 1 →
      ∃ K : ℕ, ∀ᶠ k in atTop, {q ∈ counts (Inv C) k | α * 2^k ≤ q}.ncard ≤ K * (k+1)^(2^d-1) :=
  ⟨maj_counts h, fun _ h0 _ => maj_sums h h0, maj_growth h⟩

/-- Sums of boundedly many powers of two are polynomially many. -/
theorem polynomial_of_sums {L : Set Relation} {α : ℝ} {T : ℕ}
    (h : ∀ k, ∀ q ∈ counts L k, α * 2^k ≤ q → IsPowerSum T q) :
    ∃ K e : ℕ, ∀ k, {q ∈ counts L k | α * 2^k ≤ q}.ncard ≤ K * (k+1)^e := by
  simp only [counts_eq] at h ⊢
  exact CubeSectionLanguages.Lang.polynomial_of_sums h

/-- A step of Corollary 11.7, last sentence. -/
theorem coclones_of_mem_proof (C : ∀ m, Set (Operation m)) (h : maj ∈ C 3 ∨ minority ∈ C 3) :
    (∀ α : ℝ, 0 < α → ∃ T : ℕ, ∀ k, ∀ q ∈ counts (Inv C) k, α * 2^k ≤ q → IsPowerSum T q) ∧
    ∀ α : ℝ, 0 < α → ∃ K e : ℕ, ∀ k, {q ∈ counts (Inv C) k | α * 2^k ≤ q}.ncard ≤ K * (k+1)^e := by
  have h1 : ∀ α : ℝ, 0 < α →
      ∃ T : ℕ, ∀ k, ∀ q ∈ counts (Inv C) k, α * 2^k ≤ q → IsPowerSum T q := by
    intro α h0
    rcases h with h | h
    · exact ⟨_, fun k => maj_sums h h0 k⟩
    · refine ⟨1, fun k q hq _ => ?_⟩
      rcases xor_case_proof C h k q hq with rfl | ⟨e, rfl⟩
      · exact ⟨[], by simp, rfl⟩
      · exact ⟨[e], by simp, by simp⟩
  refine ⟨h1, fun α h0 => ?_⟩
  obtain ⟨T, hT⟩ := h1 α h0
  exact polynomial_of_sums hT

end FiniteMath.Verification.CubeSectionCoclones.Bridge
