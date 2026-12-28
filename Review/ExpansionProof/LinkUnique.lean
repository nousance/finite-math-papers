module

public import Review.ExpansionProof.LinkUniqueFinite
public import Review.ExpansionProof.LinkRatioRank

@[expose] public section

/-! # Conditional distribution of the unique signed copy space and its side

Each row witness counts once. The square law also counts each column
witness once, with a separate tag even if it defines the same subspace.
A single bound applies to arbitrary selections on the two sides.
-/

noncomputable section
namespace FiniteMath.Boundary.Links

open Expansion Finset Filter OneSide
open scoped Classical

variable {m n k : ℕ}

def number (m n k : ℕ) : ℝ :=
  ((Partition.family m k).card : ℝ) + (colList m n k).card

theorem price (m n k : ℕ) :
    cost (Partition.family m k) (colList m n k) =
      number m n k * ((1/2:ℝ)^k)^n :=
  cost_eq (k := k) (Subset.refl _) (Subset.refl _)

theorem number_eq (m n k : ℕ) :
    number m n k = multiplicity m n * (Partition.family m k).card := by
  by_cases h : m = n
  · subst m
    simp [number, multiplicity, colList, two_mul]
  · simp [number, multiplicity, colList, h]

theorem some_square (x : Sample n n) :
    0 < countBoth (Partition.family n k) (colList n n k) x ↔
      seen (Partition.family n k) x := by
  unfold countBoth
  rw [Nat.add_pos_iff_pos_or_pos, rowCount_pos, rowCount_pos, colList, ite_eq_left rfl]
  unfold seen
  constructor
  · rintro (⟨V,hV,h⟩ | ⟨V,hV,h⟩)
    · exact ⟨V,hV,Or.inl h⟩
    · exact ⟨V,hV,Or.inr h⟩
  · rintro ⟨V,hV,h|h⟩
    · exact Or.inl ⟨V,hV,h⟩
    · exact Or.inr ⟨V,hV,h⟩

theorem some_proper (hmn : m < n) (x : Sample m n) :
    0 < countBoth (Partition.family m k) (colList m n k) x ↔
      ∃ V ∈ Partition.family m k, occurs V x := by
  simp only [countBoth,colList,ite_eq_right hmn.ne,
    show rowCount ∅ (transpose x) = 0 by simp [rowCount],add_zero,rowCount_pos]

/-- One common absolute error bound for the rank event and the exact
rank event with a signed copy system. -/
theorem cost_errors (through : Bool) (hgap : through = true → SquareGap)
    (k : ℕ) (hk : 0 < k) :
    ∃ γ : ℝ, 0 < γ ∧ γ < (1/2:ℝ)^k ∧ ∀ᶠ n : ℕ in atTop, ∀ m, k < m → m ≤ n →
      (through = true ∨ 2 ≤ k ∨ m < n) → ∀ point : Bool,
      |prob 0 (1/2) (1/2) (rankEvent (m := m) (n := n) point k) -
        number m n k * ((1/2:ℝ)^k)^n| ≤ γ^n ∧
      |prob 0 (1/2) (1/2) (fun x : Sample m n => rankEvent true k x ∧
        0 < countBoth (Partition.family m k) (colList m n k) x) -
        number m n k * ((1/2:ℝ)^k)^n| ≤ γ^n := by
  obtain ⟨a, ε, ha, ha', hε, hD⟩ := all_top through hgap k hk 0
  obtain ⟨b, hb, hb', hR⟩ := row_errors k hk
  obtain ⟨c, _, hc, hc', hw, hS⟩ := seen_errors k hk 0
  obtain ⟨u,hu,hu',hd⟩ := double_cost ha ha ha' ha'
  obtain ⟨v,hv,hv',he⟩ := double_cost hc hu hc' hu'
  refine ⟨max a (max b v), ha.trans_le (le_max_left _ _), max_lt ha' (max_lt hb' hv'), ?_⟩
  filter_upwards [hD,hR,hS,hd,he] with n hn hr hs hu₁ hv₁ m hkm hmn hcut point
  have h := hn 0 0 le_rfl hε.le (by simp) m hkm.le hmn hcut
  have hp : pos 0 0 = 1/2 := by norm_num [pos]
  have hq : neg 0 0 = 1/2 := by norm_num [neg]
  rw [hp,hq,fair_Z_all,← Partition.card_family,pow_mul,← mul_assoc,← number_eq] at h
  refine ⟨(h point).trans (pow_le_pow_left₀ ha.le (le_max_left _ _) _),?_⟩
  rcases hmn.eq_or_lt with rfl|hlt
  · have hs' := hs 0 0 le_rfl hw.le (by simp)
    rw [hp,hq] at hs'
    have hz := (rank_seen_error le_rfl (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) true (Subset.refl (Partition.family m k))).trans
        (add_le_add hs' (le_refl _))
    rw [fair_row_sum m (Subset.refl _), pow_mul, ← mul_assoc,
      show (2:ℝ)*(Partition.family m k).card = number m m k by simp [number_eq,multiplicity]] at hz
    rw [prob_congr (fun x => and_congr_right fun _ => some_square x)]
    refine hz.trans (le_trans ?_ (pow_le_pow_left₀ hv.le
      ((le_max_right b v).trans (le_max_right a _)) _))
    linarith only [(abs_le.mp (h true)).1,(abs_le.mp (h false)).2,hu₁,hv₁]
  · rw [prob_congr (fun x => and_congr_right fun _ => some_proper hlt x), number_eq,
        multiplicity, ite_eq_right hlt.ne, one_mul, ← pow_mul]
    exact (hr m hkm hlt true _ (Subset.refl _)).trans (pow_le_pow_left₀ hb.le
      ((le_max_left b v).trans (le_max_right a _)) _)

/-- With exponentially small error, the exact rank has a unique
oriented witness and that witness is uniform on the labelled list.
No factor depending on the number of possible subsets is lost. -/
theorem uniform_unique (through : Bool) (hgap : through = true → SquareGap)
    (k : ℕ) (hk : 0 < k) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ m, k < m → m ≤ n →
      (through = true ∨ 2 ≤ k ∨ m < n) → ∀ point : Bool,
      0 < prob 0 (1/2) (1/2) (rankEvent (m := m) (n := n) point k) ∧
      ∀ F G, F ⊆ Partition.family m k → G ⊆ colList m n k →
        |givenRowRank point k (onlyOne k F G) -
          ((F.card : ℝ) + G.card) / number m n k| ≤ r^n := by
  obtain ⟨a,ha,ha',h⟩ := cost_errors through hgap k hk
  obtain ⟨c,hc,hc',hd⟩ := double_cost ha ha ha' ha'
  obtain ⟨r,hr,hr',he⟩ := ratio_errors hc hc'
  refine ⟨r,hr,hr',?_⟩
  filter_upwards [h,hd,he] with n hn hdouble hratio m hkm hmn hcut point
  obtain ⟨hD,hN⟩ := hn m hkm hmn hcut point
  refine ⟨rank_event_pos point hkm (by omega),?_⟩
  intro F G hf hg
  have hl := unique_loss point hf hg
  rw [cost_eq hf hg,price] at hl
  have hs : (F.card:ℝ) + G.card ≤ number m n k :=
    add_le_add (Nat.cast_le.mpr (card_le_card hf)) (Nat.cast_le.mpr (card_le_card hg))
  have hn1 : 1 ≤ number m n k :=
    (family_pos hkm).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  apply (hratio _ _ _ _ (by positivity) hs hn1
    (hD.trans (by linarith only [hdouble,pow_nonneg ha.le n])) (hl.trans ?_)).2
  linarith only [(abs_le.mp hN).1,hdouble]

end FiniteMath.Boundary.Links
end
