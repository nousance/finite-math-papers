module

public import Review.BallsSpectrumProof.Compact
public import Review.BallsWeightsProof.Answer
public import Mathlib.Order.Filter.Cofinite

@[expose] public section

/-! # Both signs on the marks -/

noncomputable section
namespace BallsSpec
open Finset BallsRect BallsConc Filter Topology
open scoped Classical

variable {r a b n : ℕ}

def Signs (σ : Fin a → ℝ) : Prop := ∀ i, σ i = 1 ∨ σ i = -1

def Zero (G : Finset (Fin a × Fin b)) (σ : Fin a → ℝ) (τ : Fin b → ℝ) : Prop :=
  (∀ i, ∑ j with (i, j) ∈ G, τ j = 0) ∧ ∀ j, ∑ i with (i, j) ∈ G, σ i = 0

def Both (σ : Fin a → ℝ) (R : Finset (Fin a)) : Prop := R = ∅ ∨ (∃ i ∈ R, σ i = 1) ∧ ∃ i ∈ R, σ i = -1

/-- x is a probability P(G; R, C) under the two rules, with h ≥ j. -/
def Rep (r j : ℕ) (x : ℝ) : Prop := ∃ (a b : ℕ) (G : Finset (Fin a × Fin b)) (σ : Fin a → ℝ) (τ : Fin b → ℝ)
  (R : Finset (Fin a)) (C : Finset (Fin b)), Signs σ ∧ Signs τ ∧ Zero G σ τ ∧ Both σ R ∧ Both τ C ∧
    j ≤ (#R - 1) + (#C - 1) ∧ x = PP r G R C

lemma zero_swp {G : Finset (Fin a × Fin b)} {σ : Fin a → ℝ} {τ : Fin b → ℝ} (h : Zero G σ τ) : Zero (swp G) τ σ := by
  constructor
  · intro j; simp_rw [mem_swp]; exact h.2 j
  · intro i; simp_rw [mem_swp]; exact h.1 i

lemma both_two {σ : Fin a → ℝ} {R : Finset (Fin a)} (h : Both σ R) (ne : R.Nonempty) : 2 ≤ #R := by
  obtain ⟨⟨i, hi, h1⟩, i', hi', h2⟩ := h.resolve_left ne.ne_empty
  refine one_lt_card.mpr ⟨i, hi, i', hi', fun e => ?_⟩
  rw [e, h2] at h1; norm_num at h1

/-- The columns which meet marked rows only. -/
def clean (G : Finset (Fin a × Fin b)) (R : Finset (Fin a)) (C : Finset (Fin b)) : Finset (Fin b) :=
  {j | j ∉ C ∧ ∀ i, (i, j) ∈ G → i ∈ R}

lemma dirty {G : Finset (Fin a × Fin b)} {R : Finset (Fin a)} {C : Finset (Fin b)} {E : ℕ} (h1 : #C ≤ E)
    (h2 : #(rest G R C) ≤ E) : #(clean G R C)ᶜ ≤ 2 * E := by
  have : (clean G R C)ᶜ ⊆ C ∪ (rest G R C).image Prod.snd := by
    intro j hj
    by_cases c : j ∈ C
    · exact mem_union_left _ c
    · refine mem_union_right _ ?_
      rw [mem_compl, clean, mem_filter] at hj
      push Not at hj
      obtain ⟨i, h1, h2⟩ := hj (mem_univ _) c
      exact mem_image.mpr ⟨(i, j), mem_rest.mpr ⟨h1, h2, c⟩, rfl⟩
  have h3 := (card_le_card this).trans (card_union_le _ _)
  have h4 := card_image_le (s := rest G R C) (f := Prod.snd)
  omega

/-- A new mark meets a clean column, whose neighbours balance. -/
lemma both_new {G : Finset (Fin a × Fin b)} {σ : Fin a → ℝ} (sσ : Signs σ) (z : ∀ j, ∑ i with (i, j) ∈ G, σ i = 0)
    {R : Finset (Fin a)} {C : Finset (Fin b)} {E : ℕ} (h1 : #C ≤ E) (h2 : #(rest G R C) ≤ E) {i : Fin a}
    (hi : 2 * E + 1 ≤ dR G i) : Both σ R := by
  obtain ⟨j, hj, hj'⟩ : ∃ j ∈ ({j | (i, j) ∈ G} : Finset (Fin b)), j ∉ (clean G R C)ᶜ := by
    by_contra c; push Not at c
    have := (card_le_card (fun j hj => c j hj)).trans (dirty h1 h2)
    unfold dR at hi; omega
  have hj := (mem_filter.mp hj).2
  have cl := (mem_filter.mp (not_not.mp fun h => hj' (mem_compl.mpr h))).2.2
  have zj := z j
  refine .inr ⟨?_, ?_⟩
  · by_contra c; push Not at c
    have : ∀ i ∈ univ.filter fun i => (i, j) ∈ G, σ i = -1 := fun i hi =>
      (sσ i).resolve_left (c i (cl i (mem_filter.mp hi).2))
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_neg_one, neg_eq_zero, Nat.cast_eq_zero, card_eq_zero] at zj
    exact absurd (mem_filter.mpr ⟨mem_univ i, hj⟩) (by rw [zj]; simp)
  · by_contra c; push Not at c
    have : ∀ i ∈ univ.filter fun i => (i, j) ∈ G, σ i = 1 := fun i hi =>
      (sσ i).resolve_right (c i (cl i (mem_filter.mp hi).2))
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_zero, card_eq_zero] at zj
    exact absurd (mem_filter.mpr ⟨mem_univ i, hj⟩) (by rw [zj]; simp)

lemma dR_rest (G : Finset (Fin a × Fin b)) (R : Finset (Fin a)) (C : Finset (Fin b)) (i : Fin a) :
    dR (rest G R C) i ≤ dR G i := card_le_card fun j hj =>
  mem_filter.mpr ⟨mem_univ _, (mem_rest.mp (mem_filter.mp hj).2).1⟩

/-- A positive limit of distinct values has at least one more mark. -/
theorem adding (hr : 1 ≤ r) {j : ℕ} {u : ℕ → ℝ} (inj : Function.Injective u) (hu : ∀ k, Rep r j (u k)) {x : ℝ}
    (x0 : 0 < x) (ht : Tendsto u atTop (𝓝 x)) : Rep r (j + 1) x := by
  choose a b G σ τ R₀ C₀ sσ sτ z b1 b2 hj e using hu
  have ht' : Tendsto (fun k => PP r (G k) (R₀ k) (C₀ k)) (hyperfilter ℕ) (𝓝 x) := by
    simp_rw [← e]; exact ht.mono_left Nat.hyperfilter_le_atTop
  have ne : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), u k ≠ x := by
    refine Filter.Eventually.filter_mono (hyperfilter_le_cofinite (α := ℕ)) ?_
    have : {k | ¬ u k ≠ x}.Subsingleton := fun k hk k' hk' => inj (by
      simp only [Set.mem_setOf_eq, not_not] at hk hk'; rw [hk, hk'])
    exact this.finite
  obtain ⟨R, C, E, h1, h2, h3⟩ := compact hr (hyperfilter ℕ) G R₀ C₀ x0 ht'
  obtain ⟨k, ⟨p1, p2, p3, p4⟩, p5, p6, p7⟩ := (h1.and (ne.and (h3 (2 * E + 1)))).exists
  have rows : (R k).Nonempty → Both (σ k) (R₀ k ∪ R k) := fun ⟨i, hi⟩ =>
    both_new (sσ k) (z k).2 p3 p4 ((p6 i hi).trans (dR_rest _ _ _ i))
  have cols : (C k).Nonempty → Both (τ k) (C₀ k ∪ C k) := fun ⟨i, hi⟩ => by
    refine both_new (G := swp (G k)) (sτ k) (zero_swp (z k)).2 p2 (by rw [← swp_rest, swp, card_map]; exact p4) (i := i) ?_
    refine (p7 i hi).trans ?_
    rw [← swp_dR, swp_rest]; exact dR_rest _ _ _ i
  have gain {m : ℕ} {σ : Fin m → ℝ} {R₀ R : Finset (Fin m)} (d : Disjoint R₀ R) (b0 : Both σ R₀)
      (h : R.Nonempty → Both σ (R₀ ∪ R)) : Both σ (R₀ ∪ R) ∧ #R₀ - 1 ≤ #(R₀ ∪ R) - 1 ∧
        (R.Nonempty → #R₀ - 1 + 1 ≤ #(R₀ ∪ R) - 1) := by
    rcases R.eq_empty_or_nonempty with rfl | hR
    · simpa using b0
    · have h2 := both_two (h hR) (hR.mono subset_union_right)
      have h3 := card_pos.mpr hR
      rw [card_union_of_disjoint d] at *
      exact ⟨h hR, by omega, fun _ => by omega⟩
  obtain ⟨r1, r2, r3⟩ := gain (h2 k).1 (b1 k) rows
  obtain ⟨c1, c2, c3⟩ := gain (h2 k).2 (b2 k) cols
  refine ⟨a k, b k, G k, σ k, τ k, _, _, sσ k, sτ k, z k, r1, c1, ?_, p1.symm⟩
  have hj := hj k
  rcases (R k).eq_empty_or_nonempty with q | q
  · rcases (C k).eq_empty_or_nonempty with q' | q'
    · exact absurd (by rw [e k, ← p1, q, q', union_empty, union_empty]) p5
    · have := c3 q'; omega
  · have := r3 q; omega

/-! The errors of a half-full table. -/

open BallsSigns (Table signs errors Minimizing)

def flipT (X : Table n) : Table n := fun i j => X j i

lemma errors_swp (X : Table n) (σ τ : Fin n → ℝ) : errors (flipT X) τ σ = swp (errors X σ τ) := by
  ext ⟨j, i⟩; rw [mem_swp]
  unfold errors
  rw [mem_filter, mem_filter, mul_comm]
  exact ⟨fun h => ⟨mem_univ _, h.2⟩, fun h => ⟨mem_univ _, h.2⟩⟩

lemma half_flip {X : Table n} (h : BallsWeights.Half X) : BallsWeights.Half (flipT X) := ⟨h.2, h.1⟩

lemma signs_or (X : Table n) (i j : Fin n) : signs X i j = 1 ∨ signs X i j = -1 := by
  simp only [signs, Matrix.of_apply]; split_ifs <;> norm_num

lemma col_zero {X : Table n} (h : BallsWeights.Half X) (j : Fin n) : ∑ i, signs X i j = 0 := by
  simp only [signs, Matrix.of_apply, sum_sub_distrib, ← mul_sum, sum_boole]
  have := h.2 j
  have : (2 : ℝ) * #{i | X i j = true} = n := by exact_mod_cast this
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; linarith

lemma err_col {X : Table n} (h : BallsWeights.Half X) {σ τ : Fin n → ℝ} (sσ : Signs σ) (sτ : Signs τ) (j : Fin n) :
    ∑ i with (i, j) ∈ errors X σ τ, σ i = (∑ i, σ i) / 2 := by
  have e : ∀ i, (if (i, j) ∈ errors X σ τ then σ i else 0) = (σ i - τ j * signs X i j) / 2 := by
    intro i
    simp only [errors, mem_filter, mem_univ, true_and]
    rcases sσ i with h1 | h1 <;> rcases sτ j with h2 | h2 <;> rcases signs_or X i j with h3 | h3 <;>
      simp [h1, h2, h3] <;> norm_num
  rw [sum_filter]; simp_rw [e]
  rw [← sum_div, sum_sub_distrib, ← mul_sum, col_zero h, mul_zero, sub_zero]

lemma row_half {X : Table n} {σ τ : Fin n → ℝ} (m : Minimizing X σ τ) (i : Fin n) : 2 * dR (errors X σ τ) i ≤ n := by
  let bit (σ : Fin n → ℝ) (i : Fin n) : Bool := decide (σ i = -1)
  let sg (s : Fin n → Bool) (i : Fin n) : ℝ := if s i then -1 else 1
  have sgs s : BallsSigns.Signs (sg s) := fun i => by simp only [sg]; split_ifs <;> simp
  have er (s t : Fin n → Bool) : errs X s t = errors X (sg s) (sg t) := by
    ext ⟨i, k⟩
    rw [mem_errs]
    simp only [errors, mem_filter, mem_univ, true_and, signs, Matrix.of_apply, sg]
    rcases Bool.eq_false_or_eq_true (X i k) with h1 | h1 <;> rcases Bool.eq_false_or_eq_true (s i) with h2 | h2 <;>
      rcases Bool.eq_false_or_eq_true (t k) with h3 | h3 <;> simp [h1, h2, h3] <;> norm_num
  have back {σ : Fin n → ℝ} (h : BallsSigns.Signs σ) : sg (bit σ) = σ := by
    funext i; rcases h i with h | h <;> simp only [sg, bit, h] <;> norm_num
  have hb : Best X (bit σ) (bit τ) := by
    intro s' t'; rw [er, er, back m.1, back m.2.1]; exact m.2.2 _ _ (sgs _) (sgs _)
  have := best_col (best_tr hb) i
  rw [← tr_errs, er, back m.1, back m.2.1] at this
  unfold dR
  convert this using 4
  simp [tr]

/-- Changing signs on the marks only balances the whole list and leaves both signs among them. -/
lemma rebalance {X : Table n} (h : BallsWeights.Half X) {σ τ : Fin n → ℝ} (m : Minimizing X σ τ) {R C : Finset (Fin n)}
    {E : ℕ} (h1 : #C ≤ E) (h2 : #(rest (errors X σ τ) R C) ≤ E) (hR : ∀ i ∈ R, 2 * E + 1 ≤ dR (errors X σ τ) i)
    (hn : 4 * E < n) : ∃ σ' : Fin n → ℝ, Signs σ' ∧ (∀ i ∉ R, σ' i = σ i) ∧ ∑ i, σ' i = 0 ∧ Both σ' R := by
  set G := errors X σ τ
  have sσ : Signs σ := m.1
  have dz := dirty h1 h2
  have cc := card_compl (clean G R C)
  rw [Fintype.card_fin] at cc
  have clle := card_le_univ (clean G R C)
  rw [Fintype.card_fin] at clle
  let Rp := R.filter fun i => σ i = 1
  let Rm := R.filter fun i => ¬ σ i = 1
  have cR : #Rp + #Rm = #R := card_filter_add_card_filter_not _
  let u j := #{i ∈ Rp | (i, j) ∈ G}
  let v j := #{i ∈ Rm | (i, j) ∈ G}
  have neg {i} (h : ¬ σ i = 1) : σ i = -1 := (sσ i).resolve_left h
  have key : ∀ j ∈ clean G R C, (u j : ℝ) - v j = (∑ i, σ i) / 2 := by
    intro j hj
    rw [← err_col h m.1 m.2.1 j, ← sum_filter_add_sum_filter_not _ fun i => σ i = 1,
      sum_congr rfl fun i hi => (mem_filter.mp hi).2,
      sum_congr (g := fun _ => (-1 : ℝ)) rfl fun i hi => neg (mem_filter.mp hi).2]
    simp only [sum_const, nsmul_eq_mul, mul_one, mul_neg_one, ← sub_eq_add_neg]
    have cl := (mem_filter.mp hj).2.2
    have e1 : Rp.filter (fun i => (i, j) ∈ G) = (univ.filter fun i => (i, j) ∈ G).filter fun i => σ i = 1 := by
      ext i; simp only [Rp, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨⟨_, y⟩, z⟩ => ⟨z, y⟩, fun ⟨z, y⟩ => ⟨⟨cl i z, y⟩, z⟩⟩
    have e2 : Rm.filter (fun i => (i, j) ∈ G) = (univ.filter fun i => (i, j) ∈ G).filter fun i => ¬ σ i = 1 := by
      ext i; simp only [Rm, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨⟨_, y⟩, z⟩ => ⟨z, y⟩, fun ⟨z, y⟩ => ⟨⟨cl i z, y⟩, z⟩⟩
    simp only [u, v]; rw [e1, e2]
  have total : ∑ i, σ i = ∑ i with i ∉ R, σ i + (#Rp - #Rm) := by
    rw [← sum_filter_not_add_sum_filter _ fun i => i ∈ R]
    congr 1
    have : univ.filter (fun i => i ∈ R) = R := by ext; simp
    rw [this, ← sum_filter_add_sum_filter_not _ fun i => σ i = 1,
      sum_congr rfl fun i hi => (mem_filter.mp hi).2,
      sum_congr (g := fun _ => (-1 : ℝ)) rfl fun i hi => neg (mem_filter.mp hi).2]
    simp only [sum_const, nsmul_eq_mul, mul_one, mul_neg_one, ← sub_eq_add_neg]; rfl
  obtain ⟨j₀, hj₀⟩ : (clean G R C).Nonempty := card_pos.mp (by omega)
  have ule j : u j ≤ #Rp := card_filter_le _ _
  have vle j : v j ≤ #Rm := card_filter_le _ _
  have same : ∀ j ∈ clean G R C, u j + v j₀ = u j₀ + v j := fun j hj => by
    have := (key j hj).trans (key j₀ hj₀).symm
    have : (u j : ℝ) + v j₀ = u j₀ + v j := by linarith
    exact_mod_cast this
  rcases R.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · refine ⟨σ, sσ, fun _ _ => rfl, ?_, .inl rfl⟩
    have h3 := key j₀ hj₀
    have h4 : u j₀ = 0 := by have := ule j₀; simpa [Rp] using this
    have h5 : v j₀ = 0 := by have := vle j₀; simpa [Rm] using this
    rw [h4, h5] at h3; norm_num at h3; linarith
  -- all or no clean columns at the row i₀
  have some : ∃ j ∈ clean G R C, (i₀, j) ∈ G := by
    by_contra c; push Not at c
    have : #{j | (i₀, j) ∈ G} ≤ #(clean G R C)ᶜ := card_le_card fun j hj =>
      mem_compl.mpr fun h => c j h (mem_filter.mp hj).2
    have := hR i₀ hi₀; unfold dR at this; omega
  have miss : ∃ j ∈ clean G R C, (i₀, j) ∉ G := by
    by_contra c; push Not at c
    have : #(clean G R C) ≤ #{j | (i₀, j) ∈ G} := card_le_card fun j hj => mem_filter.mpr ⟨mem_univ _, c j hj⟩
    have : 2 * dR G i₀ ≤ n := row_half m i₀
    unfold dR at this; omega
  obtain ⟨j₁, k1, k1'⟩ := some
  obtain ⟨j₂, k2, k2'⟩ := miss
  have strict : u j₀ < #Rp + v j₀ ∧ v j₀ < #Rm + u j₀ := by
    have s1 := same _ k1; have s2 := same _ k2
    have := ule j₁; have := ule j₂; have := vle j₁; have := vle j₂
    by_cases c : σ i₀ = 1
    · have m0 : i₀ ∈ Rp := mem_filter.mpr ⟨hi₀, c⟩
      have l1 : u j₂ < #Rp := card_lt_card (filter_ssubset.mpr ⟨i₀, m0, k2'⟩)
      have l2 : 0 < u j₁ := card_pos.mpr ⟨i₀, mem_filter.mpr ⟨m0, k1'⟩⟩
      omega
    · have m0 : i₀ ∈ Rm := mem_filter.mpr ⟨hi₀, c⟩
      have l1 : v j₂ < #Rm := card_lt_card (filter_ssubset.mpr ⟨i₀, m0, k2'⟩)
      have l2 : 0 < v j₁ := card_pos.mpr ⟨i₀, mem_filter.mpr ⟨m0, k1'⟩⟩
      omega
  obtain ⟨R', sub, cR'⟩ := exists_subset_card_eq (s := R) (n := #Rp + v j₀ - u j₀) (by omega)
  refine ⟨fun i => if i ∈ R then (if i ∈ R' then 1 else -1) else σ i, fun i => ?_, fun i hi => by simp [hi], ?_, .inr ⟨?_, ?_⟩⟩
  · dsimp only; split_ifs
    · exact .inl rfl
    · exact .inr rfl
    · exact sσ i
  · rw [← sum_filter_not_add_sum_filter _ fun i => i ∈ R, sum_congr (g := σ) rfl fun i hi => if_neg (mem_filter.mp hi).2,
      sum_congr (g := fun i => if i ∈ R' then (1 : ℝ) else -1) rfl fun i hi => if_pos (mem_filter.mp hi).2]
    have e1 : univ.filter (fun i => i ∈ R) = R := by ext; simp
    have e2 : ∑ i ∈ R, (if i ∈ R' then (1 : ℝ) else -1) = 2 * #R' - #R := by
      have : ∀ i ∈ R, (if i ∈ R' then (1 : ℝ) else -1) = 2 * (if i ∈ R' then 1 else 0) - 1 := fun i _ => by split_ifs <;> norm_num
      rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, sum_boole, filter_mem_eq_inter, inter_eq_right.mpr sub]; simp
    rw [e1, e2]
    have h3 := key j₀ hj₀
    have h4 : (#R' : ℝ) + u j₀ = #Rp + v j₀ := by exact_mod_cast (by omega : #R' + u j₀ = #Rp + v j₀)
    have h5 : (#Rp : ℝ) + #Rm = #R := by exact_mod_cast cR
    linarith
  · obtain ⟨i, hi⟩ : R'.Nonempty := card_pos.mp (by omega)
    exact ⟨i, sub hi, by simp [hi, sub hi]⟩
  · obtain ⟨i, hi, hi'⟩ := exists_mem_notMem_of_card_lt_card (s := R') (t := R) (by omega)
    exact ⟨i, hi, by simp [hi, hi']⟩

end BallsSpec
