module

public import Review.BallsConcentrateProof.Embed

@[expose] public section

/-! # Balanced patterns: the third and the fourth place -/

noncomputable section
namespace BallsConc
open Finset BallsRect
open scoped Classical

variable {r a b : ℕ}

def tr (H : Finset (Fin a × Fin b)) : Finset (Fin b × Fin a) :=
  H.map (Equiv.prodComm _ _).toEmbedding

lemma mem_tr {H : Finset (Fin a × Fin b)} {i : Fin a} {k : Fin b} : (k, i) ∈ tr H ↔ (i, k) ∈ H := by
  unfold tr
  rw [mem_map_equiv]; rfl

lemma P_tr (H : Finset (Fin a × Fin b)) : P r (tr H) = P r H := P_swap r H

/-- Every row and every column meets as many lines of either sign. -/
def Balanced (H : Finset (Fin a × Fin b)) (s : Fin a → Bool) (t : Fin b → Bool) : Prop :=
  (∀ i, #{k | (i, k) ∈ H ∧ t k = true} = #{k | (i, k) ∈ H ∧ t k = false}) ∧
    ∀ k, #{i | (i, k) ∈ H ∧ s i = true} = #{i | (i, k) ∈ H ∧ s i = false}

def IsRect (j : ℕ) (H : Finset (Fin a × Fin b)) : Prop :=
  ∃ (J : Finset (Fin a)) (w w' : Fin b), #J = j ∧ w ≠ w' ∧ H = J ×ˢ {w, w'}

def Rect (j : ℕ) (H : Finset (Fin a × Fin b)) : Prop := IsRect j H ∨ IsRect j (tr H)

lemma side_of {α β : Type} [Fintype β] {E : α → β → Prop} {t : β → Bool}
    (h : ∀ i, #{k | E i k ∧ t k = true} = #{k | E i k ∧ t k = false}) : Side E t := by
  have h' (i) (e : Bool) : #{k | E i k ∧ t k = e} = #{k | E i k ∧ t k = !e} := by
    cases e
    · exact (h i).symm
    · exact h i
  constructor
  · intro i k hk
    have : 0 < #{k' | E i k' ∧ t k' = !(t k)} := by
      rw [← h' i (t k)]; exact card_pos.mpr ⟨k, by simp [hk]⟩
    obtain ⟨k', hk'⟩ := card_pos.mp this
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hk'
    exact ⟨k', h1, by rw [h2]; cases t k <;> simp⟩
  · intro i k k' h1 h2 hne ht
    have : 1 < #{m | E i m ∧ t m = !(t k)} := by
      rw [← h' i (t k)]
      exact one_lt_card.mpr ⟨k, by simp [h1], k', by simp [h2, ht], hne⟩
    obtain ⟨m, hm, m', hm', hmm⟩ := one_lt_card.mp this
    obtain ⟨-, g1, g2⟩ := mem_filter.mp hm
    obtain ⟨-, g1', g2'⟩ := mem_filter.mp hm'
    exact ⟨m, m', g1, g1', hmm, by rw [g2]; cases t k <;> simp, by rw [g2']; cases t k <;> simp⟩

lemma split_card {γ : Type} (s : γ → Bool) (P : Finset γ) (e : Bool) :
    #{i ∈ P | s i = e} + #{i ∈ P | s i = !e} = #P := by
  rw [← card_filter_add_card_filter_not (s := P) (fun i => s i = e)]
  congr 2; ext i; cases s i <;> cases e <;> simp

/-- Of at most five lines at most two have one of the signs. -/
lemma few_signs {β : Type} (K : Finset β) (hK : #K ≤ 5) (t : β → Bool) :
    ∃ e, #{k ∈ K | t k = e} ≤ 2 := by
  have := split_card t K true
  by_contra hn
  push Not at hn
  have h1 := hn true; have h2 := hn false
  simp only [Bool.not_true] at this; omega

/-- The case of one column of some sign. -/
lemma one_col_rect {H : Finset (Fin a × Fin b)} {s : Fin a → Bool} {t : Fin b → Bool}
    (hB : Balanced H s t) (hrow : #{i | ∃ k, (i, k) ∈ H} ≤ 5) (hne : H.Nonempty)
    {m c : Fin b} (hmc : m ≠ c) (h : ∀ i k, (i, k) ∈ H ↔ ((i, c) ∈ H ∧ (k = c ∨ k = m))) :
    IsRect 2 H ∨ IsRect 4 H := by
  set J : Finset (Fin a) := {i | (i, c) ∈ H} with hJ
  have eH : H = J ×ˢ {c, m} := by
    ext ⟨i, k⟩
    rw [mem_product, mem_insert, mem_singleton, hJ, mem_filter]
    simp only [mem_univ, true_and]; exact h i k
  have c5 : #J ≤ 5 := by
    refine (card_le_card fun i hi => ?_).trans hrow
    exact mem_filter.mpr ⟨mem_univ _, c, (mem_filter.mp hi).2⟩
  have ev : #J = #{i | (i, c) ∈ H ∧ s i = true} + #{i | (i, c) ∈ H ∧ s i = false} := by
    rw [← split_card s J true, hJ, filter_filter, filter_filter]; rfl
  rw [← hB.2 c] at ev
  have pos : 0 < #J := by
    obtain ⟨⟨i, k⟩, hik⟩ := hne
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ((h i k).mp hik).1⟩⟩
  have : #J = 2 ∨ #J = 4 := by omega
  rcases this with h2 | h4
  · exact Or.inl ⟨J, c, m, h2, hmc.symm, eH⟩
  · exact Or.inr ⟨J, c, m, h4, hmc.symm, eH⟩

lemma balanced_tr {H : Finset (Fin a × Fin b)} {s : Fin a → Bool} {t : Fin b → Bool}
    (hB : Balanced H s t) : Balanced (tr H) t s := by
  unfold Balanced; simp only [mem_tr]; exact ⟨hB.2, hB.1⟩

lemma tr_tr (H : Finset (Fin a × Fin b)) : tr (tr H) = H := by
  ext ⟨i, k⟩; rw [mem_tr, mem_tr]

/-- At most five active lines on each side. -/
lemma small_case {H : Finset (Fin a × Fin b)} {s : Fin a → Bool} {t : Fin b → Bool}
    (hB : Balanced H s t) (hne : H.Nonempty) (hrow : #{i | ∃ k, (i, k) ∈ H} ≤ 5)
    (hcol : #{k | ∃ i, (i, k) ∈ H} ≤ 5) (h2 : ¬ Rect 2 H) (h4 : ¬ Rect 4 H) :
    Has (fun i k => (i, k) ∈ H) shared ∨ Has (fun k i => (i, k) ∈ H) shared ∨
      Has (fun i k => (i, k) ∈ H) squares ∨ Has (fun i k => (i, k) ∈ H) eight := by
  have hr : Side (fun i k => (i, k) ∈ H) t := side_of fun i => by convert hB.1 i
  have hc : Side (fun k i => (i, k) ∈ H) s := side_of fun k => by convert hB.2 k
  obtain ⟨⟨i₀, k₀⟩, h0⟩ := hne
  obtain ⟨ε, hε⟩ := few_signs _ hcol t
  obtain ⟨δ, hδ⟩ := few_signs _ hrow s
  set Cp := {k ∈ ({k | ∃ i, (i, k) ∈ H} : Finset (Fin b)) | t k = ε} with hCp
  set Rp := {i ∈ ({i | ∃ k, (i, k) ∈ H} : Finset (Fin a)) | s i = δ} with hRp
  have mC {k} : k ∈ Cp ↔ (∃ i, (i, k) ∈ H) ∧ t k = ε := by simp [Cp]
  have mR {i} : i ∈ Rp ↔ (∃ k, (i, k) ∈ H) ∧ s i = δ := by simp [Rp]
  have C0 : Cp.Nonempty := by
    by_cases h : t k₀ = ε
    · exact ⟨k₀, mC.mpr ⟨⟨i₀, h0⟩, h⟩⟩
    · obtain ⟨k', h1, h2⟩ := hr.one h0
      exact ⟨k', mC.mpr ⟨⟨i₀, h1⟩, bne h2 (Ne.symm h)⟩⟩
  have R0 : Rp.Nonempty := by
    by_cases h : s i₀ = δ
    · exact ⟨i₀, mR.mpr ⟨⟨k₀, h0⟩, h⟩⟩
    · obtain ⟨i', h1, h2⟩ := hc.one h0
      exact ⟨i', mR.mpr ⟨⟨k₀, h1⟩, bne h2 (Ne.symm h)⟩⟩
  have C1 := card_pos.mpr C0
  have R1 := card_pos.mpr R0
  by_cases c1 : #Cp = 1
  · obtain ⟨c, hc1⟩ := card_eq_one.mp c1
    have hu : ∀ i k, (i, k) ∈ H → t k = ε → k = c := fun i k h h' => by
      have : k ∈ Cp := mC.mpr ⟨⟨i, h⟩, h'⟩
      rw [hc1] at this; exact mem_singleton.mp this
    rcases one_col hr hc hu ⟨i₀, k₀, h0⟩ with ⟨m, hm, h⟩ | h
    · rcases one_col_rect hB hrow ⟨_, h0⟩ hm h with h | h
      exacts [absurd (Or.inl h) h2, absurd (Or.inl h) h4]
    · exact Or.inr (Or.inl h)
  by_cases r1 : #Rp = 1
  · obtain ⟨c, hc1⟩ := card_eq_one.mp r1
    have hu : ∀ k i, (i, k) ∈ H → s i = δ → i = c := fun k i h h' => by
      have : i ∈ Rp := mR.mpr ⟨⟨k, h⟩, h'⟩
      rw [hc1] at this; exact mem_singleton.mp this
    rcases one_col (E := fun k i => (i, k) ∈ H) hc hr hu ⟨k₀, i₀, h0⟩ with ⟨m, hm, h⟩ | h
    · have hrow' : #{k | ∃ i, (k, i) ∈ tr H} ≤ 5 := by simpa only [mem_tr] using hcol
      rcases one_col_rect (H := tr H) (balanced_tr hB) hrow' ⟨(k₀, i₀), mem_tr.mpr h0⟩ hm
        (by simpa only [mem_tr] using h) with h | h
      exacts [absurd (Or.inr h) h2, absurd (Or.inr h) h4]
    · exact Or.inl h
  obtain ⟨c₁, c₂, hcc, hC⟩ := card_eq_two.mp (show #Cp = 2 by omega)
  obtain ⟨p₁, p₂, hpp, hR⟩ := card_eq_two.mp (show #Rp = 2 by omega)
  have a1 := mC.mp (show c₁ ∈ Cp by rw [hC]; simp)
  have a2 := mC.mp (show c₂ ∈ Cp by rw [hC]; simp)
  have b1 := mR.mp (show p₁ ∈ Rp by rw [hR]; simp)
  have b2 := mR.mp (show p₂ ∈ Rp by rw [hR]; simp)
  exact two_sided hr hc hcc a1.2 a2.2 (fun i k h h' => by
      have : k ∈ Cp := mC.mpr ⟨⟨i, h⟩, h'⟩
      rw [hC] at this; simpa using this) hpp b1.2 b2.2 (fun i k h h' => by
      have : i ∈ Rp := mR.mpr ⟨⟨k, h⟩, h'⟩
      rw [hR] at this; simpa using this) a1.1 a2.1 b1.1 b2.1

lemma rect_P (hr : 1 ≤ r) {j : ℕ} {H : Finset (Fin a × Fin b)} (h : Rect j H) : P r H = z r j := by
  have key {a b : ℕ} {H : Finset (Fin a × Fin b)} (h : IsRect j H) : P r H = z r j := by
    obtain ⟨J, w, w', hj, hw, rfl⟩ := h
    unfold P; rw [rect_mean (alph_A hr) hw, rect_mean (alph_Q hr) hw, hj, z_mean]
  rcases h with h | h
  · exact key h
  · rw [← P_tr]; exact key h

lemma copy_P (hr : 1 ≤ r) {H : Finset (Fin a × Fin b)} (h : Copy shared H ∨ Copy shared (tr H)) :
    P r H = P r shared := by
  rcases h with ⟨e, f, he, hf, h⟩ | ⟨e, f, he, hf, h⟩
  · rw [h, P_place hr _ he hf]
  · rw [← P_tr, h, P_place hr _ he hf]

/-- Many active rows. -/
lemma six_rows (hr : 1 ≤ r) {H : Finset (Fin a × Fin b)} {s : Fin a → Bool} {t : Fin b → Bool}
    (hB : Balanced H s t) (h : 6 ≤ #{i | ∃ k, (i, k) ∈ H}) :
    P r H ≤ z r 6 ∧ (P r H = z r 6 → IsRect 6 H) := by
  have hr' : Side (fun i k => (i, k) ∈ H) t := side_of fun i => by convert hB.1 i
  have : 6 ≤ #{i | 2 ≤ #{k | (i, k) ∈ H}} := by
    refine h.trans (card_le_card fun i hi => ?_)
    obtain ⟨k, hk⟩ := (mem_filter.mp hi).2
    obtain ⟨k', h1, h2⟩ := hr'.one hk
    refine mem_filter.mpr ⟨mem_univ _, one_lt_card.mpr ⟨k, by simp [hk], k', by simp [h1], ?_⟩⟩
    rintro rfl; exact h2 rfl
  obtain ⟨h1, h2⟩ := rectangle_bound hr (by norm_num) H this
  exact ⟨h1, h2.mp⟩

theorem main_cases (hr : 1 ≤ r) {H : Finset (Fin a × Fin b)} {s : Fin a → Bool} {t : Fin b → Bool}
    (hB : Balanced H s t) (hne : H.Nonempty) (h2 : ¬ Rect 2 H) (h4 : ¬ Rect 4 H) :
    (P r H ≤ z r 6 ∧ (P r H = z r 6 → Rect 6 H)) ∨
      (P r H ≤ P r shared ∧ (P r H = P r shared → Copy shared H ∨ Copy shared (tr H))) := by
  by_cases c1 : 6 ≤ #{i | ∃ k, (i, k) ∈ H}
  · obtain ⟨g1, g2⟩ := six_rows hr hB c1
    exact Or.inl ⟨g1, fun h => Or.inl (g2 h)⟩
  by_cases c2 : 6 ≤ #{k | ∃ i, (i, k) ∈ H}
  · obtain ⟨g1, g2⟩ := six_rows (H := tr H) hr (balanced_tr hB) (by simpa only [mem_tr] using c2)
    rw [P_tr] at g1 g2
    exact Or.inl ⟨g1, fun h => Or.inr (g2 h)⟩
  right
  have sl := shared_larger hr
  rcases small_case hB hne (by omega) (by omega) h2 h4 with h | h | h | h
  · obtain ⟨g1, g2⟩ := has_le hr h
    exact ⟨g1, fun h => Or.inl (g2 h)⟩
  · have h' : Has (fun k i => (k, i) ∈ tr H) shared := by simpa only [mem_tr] using h
    obtain ⟨g1, g2⟩ := has_le hr h'
    rw [P_tr] at g1 g2
    exact ⟨g1, fun h => Or.inr (g2 h)⟩
  · have g := (has_le hr h).1
    rw [squares_value] at g
    exact ⟨by linarith, fun h => by linarith⟩
  · have g := (has_le hr h).1.trans (eight_bound hr)
    exact ⟨by linarith, fun h => by linarith⟩

/-- The shared line stays below the 4 × 2 rectangle. -/
lemma shared_lt (hr : 1 ≤ r) : P r shared < z r 4 := by
  rw [← P_tr]
  have h := rectangle_bound (r := r) hr (j := 4) (by norm_num) (tr shared) (by decide)
  refine lt_of_le_of_ne h.1 fun he => ?_
  obtain ⟨J, w, w', -, hw, hH⟩ := h.2.mp he
  have m (k : Fin 4) (i : Fin 3) (hi : (i, k) ∈ shared) : i = w ∨ i = w' := by
    have := mem_tr.mpr hi
    rw [hH, mem_product] at this; simpa using this.2
  have m0 := m 0 0 (by decide)
  have m1 := m 0 1 (by decide)
  have m2 := m 2 2 (by decide)
  omega

end BallsConc
