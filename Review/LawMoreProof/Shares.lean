module

public import Review.LawExtraProof.HistClose
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! Zero lines, proportional lines and their shares in the event of corank at least `k`, for one fixed law. -/

noncomputable section
namespace FiniteMath.LawExamples
open Finset Filter Matrix
open scoped Classical Topology

variable {n k : ℕ} {ι : Type} [Fintype ι]

def prob (a : ι → ℂ) (w : ι → ℝ) (E : Matrix (Fin n) (Fin n) ℂ → Prop) : ℝ :=
  ∑ X : Matrix (Fin n) (Fin n) ι, if E (X.map a) then ∏ i, ∏ j, w (X i j) else 0

def atLeast (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop := M.rank + k ≤ n

def exactly (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop := M.rank + k = n

def zeroRows (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ S : Finset (Fin n), #S = k ∧ ∀ i ∈ S, ∀ j, M i j = 0

def copies (G : Set ℂ) (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ S : Finset (Fin n), #S = k + 1 ∧ ∀ i ∈ S, ∀ i' ∈ S, ∃ g ∈ G, ∀ j, M i j = g * M i' j

def zeroShare (a : ι → ℂ) (w : ι → ℝ) (k n : ℕ) : ℝ :=
  prob (n := n) a w (fun M => atLeast k M ∧ (zeroRows k M ∨ zeroRows k Mᵀ)) / prob (n := n) a w (atLeast k)

def copyShare (G : Set ℂ) (a : ι → ℂ) (w : ι → ℝ) (k n : ℕ) : ℝ :=
  prob (n := n) a w (fun M => atLeast k M ∧ (copies G k M ∨ copies G k Mᵀ)) / prob (n := n) a w (atLeast k)

/-- The probability of zero. -/
abbrev zmass (a : ι → ℂ) (w : ι → ℝ) : ℝ := ∑ x, if a x = 0 then w x else 0

/-- The probability that `k+1` letters agree. -/
abbrev coll (w : ι → ℝ) (k : ℕ) : ℝ := ∑ x, w x ^ (k + 1)

variable {a : ι → ℂ} {w : ι → ℝ}

theorem prob_mass (E : Matrix (Fin n) (Fin n) ℂ → Prop) :
    prob a w E = JSS.Sparse.mass w (fun X : Matrix (Fin n) (Fin n) ι => E (X.map a)) := rfl

theorem prob_mono (hw : ∀ x, 0 < w x) {E E' : Matrix (Fin n) (Fin n) ℂ → Prop} (h : ∀ M, E M → E' M) :
    prob a w E ≤ prob a w E' := by
  refine sum_le_sum fun X _ => ?_
  by_cases hE : E (X.map a)
  · rw [ite_eq_left hE, ite_eq_left (h _ hE)]
  · rw [ite_eq_right hE]
    split_ifs
    · exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => (hw _).le
    · exact le_rfl

theorem prob_tail (a : ι → ℂ) (w : ι → ℝ) (k n : ℕ) : prob (n := n) a w (atLeast k) = JSS.Exact.tail a w k n := by
  refine sum_congr rfl fun X _ => ?_
  by_cases h : (X.map a).rank + k ≤ n <;> simp [atLeast, h]

theorem prob_exact (a : ι → ℂ) (w : ι → ℝ) (k n : ℕ) : prob (n := n) a w (exactly k) = JSS.Exact.mass a w k n := by
  refine sum_congr rfl fun X _ => ?_
  by_cases h : (X.map a).rank + k = n <;> simp [exactly, h]

theorem union_le {Ω L : Type*} [Fintype Ω] [Fintype L] {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) (E : L → Ω → Prop) :
    (∑ x, if ∃ l, E l x then μ x else 0) ≤ ∑ l, ∑ x, if E l x then μ x else 0 := by
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have h0 (l : L) : 0 ≤ if E l x then μ x else 0 := by split_ifs; exacts [hμ x, le_rfl]
  by_cases h : ∃ l, E l x
  · rw [ite_eq_left h]
    obtain ⟨l, hl⟩ := h
    have := single_le_sum (f := fun l => if E l x then μ x else 0) (fun l _ => h0 l) (mem_univ l)
    simpa [hl] using this
  · rw [ite_eq_right h]
    exact sum_nonneg fun l _ => h0 l

omit [Fintype ι] in
theorem weight_nonneg (hw : ∀ x, 0 < w x) (X : Matrix (Fin n) (Fin n) ι) : 0 ≤ ∏ i, ∏ j, w (X i j) :=
  prod_nonneg fun _ _ => prod_nonneg fun _ _ => (hw _).le

/-- The probability of `k` zero rows or columns is at most the number of choices times the cost of one. -/
theorem prob_zero_le (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (k n : ℕ) :
    prob (n := n) a w (fun M => zeroRows k M ∨ zeroRows k Mᵀ) ≤ 2 * n.choose k * zmass a w ^ (k * n) := by
  let G : Finset ℂ := ∅
  let E (l : Bool × JSS.Multiplicity.ZeroLabel n k) (X : Matrix (Fin n) (Fin n) ι) : Prop :=
    JSS.Multiplicity.labelEvent (G := G) (l.1, .inl l.2) (X.map a)
  have h1 : prob (n := n) a w (fun M => zeroRows k M ∨ zeroRows k Mᵀ) ≤
      ∑ X : Matrix (Fin n) (Fin n) ι, if ∃ l, E l X then ∏ i, ∏ j, w (X i j) else 0 := by
    refine sum_le_sum fun X _ => ?_
    by_cases h : zeroRows k (X.map a) ∨ zeroRows k (X.map a)ᵀ
    · have h' : ∃ l, E l X := by
        rcases h with ⟨S, hS, h⟩ | ⟨S, hS, h⟩
        · exact ⟨(false, ⟨S, hS⟩), fun j i hi => h i hi j⟩
        · exact ⟨(true, ⟨S, hS⟩), fun j i hi => h i hi j⟩
      rw [ite_eq_left h, ite_eq_left h']
    · rw [ite_eq_right h]
      split_ifs
      · exact weight_nonneg hw X
      · exact le_rfl
  refine h1.trans ((union_le (weight_nonneg hw) E).trans_eq ?_)
  have h2 (l : Bool × JSS.Multiplicity.ZeroLabel n k) :
      (∑ X : Matrix (Fin n) (Fin n) ι, if E l X then ∏ i, ∏ j, w (X i j) else 0) = zmass a w ^ (k * n) :=
    (JSS.Shannon.Counting.label_mass_eq_row (w := w) (a := a) (G := G) (l.1, .inl l.2)).trans
      (JSS.Shannon.Counting.zeroLabel_mass hw hs l.2)
  rw [sum_congr rfl fun l _ => h2 l, sum_const, card_univ, Fintype.card_prod, Fintype.card_bool,
    JSS.Multiplicity.card_zeroLabel, nsmul_eq_mul]
  push_cast
  ring

/-- The same bound for proportional lines. -/
theorem prob_prop_le (ha : Function.Injective a) (hnz : ∃ x, a x ≠ 0) (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1)
    (k n : ℕ) :
    prob (n := n) a w (fun M =>
      JSS.Multiplicity.proportionalRows {t | JSS.Multipliers.IsLawMultiplier w a t} k M ∨
        JSS.Multiplicity.proportionalRows {t | JSS.Multipliers.IsLawMultiplier w a t} k Mᵀ) ≤
      2 * (JSS.Multiplicity.symmetryCount w a : ℝ) ^ k * n.choose (k + 1) * coll w k ^ n := by
  let G := JSS.Shannon.Counting.lawScalars w a hnz
  have hG : ∀ t ∈ G, JSS.Multipliers.IsLawMultiplier w a t :=
    fun t ht => (JSS.Shannon.Counting.mem_lawScalars hnz t).mp ht
  let E (l : Bool × JSS.Multiplicity.PropLabel G n k) (X : Matrix (Fin n) (Fin n) ι) : Prop :=
    JSS.Multiplicity.labelEvent (G := G) (l.1, .inr l.2) (X.map a)
  refine le_trans (sum_le_sum fun X _ => ?_) ((union_le (weight_nonneg hw) E).trans_eq ?_)
  · by_cases h : JSS.Multiplicity.proportionalRows {t | JSS.Multipliers.IsLawMultiplier w a t} k (X.map a) ∨
        JSS.Multiplicity.proportionalRows {t | JSS.Multipliers.IsLawMultiplier w a t} k (X.map a)ᵀ
    · have h' : ∃ l, E l X := by
        rcases h with h | h
        · obtain ⟨P, hP⟩ := JSS.Shannon.Counting.proportionalRows_label hnz h
          exact ⟨(false, P), hP⟩
        · obtain ⟨P, hP⟩ := JSS.Shannon.Counting.proportionalRows_label hnz h
          exact ⟨(true, P), hP⟩
      rw [ite_eq_left h, ite_eq_left h']
    · rw [ite_eq_right h]
      split_ifs
      · exact weight_nonneg hw X
      · exact le_rfl
  · have h2 (l : Bool × JSS.Multiplicity.PropLabel G n k) :
        (∑ X : Matrix (Fin n) (Fin n) ι, if E l X then ∏ i, ∏ j, w (X i j) else 0) = coll w k ^ n :=
      (JSS.Shannon.Counting.label_mass_eq_row (w := w) (a := a) (G := G) (l.1, .inr l.2)).trans
        (JSS.Shannon.Counting.propLabel_mass hw hs ha hG l.2)
    rw [sum_congr rfl fun l _ => h2 l, sum_const, card_univ, Fintype.card_prod, Fintype.card_bool,
      JSS.Multiplicity.card_propLabel, JSS.Multiplicity.lawScalars_card, nsmul_eq_mul]
    push_cast
    ring

/-- Outside both mechanisms the event has a smaller base. -/
theorem tail_cover (ha : Function.Injective a) (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1)
    (hn : ∃ x y, w x ≠ w y) (hk : 0 < k) :
    ∃ T : ℝ, 0 < T ∧ T < max (zmass a w ^ k) (coll w k) ∧ ∀ᶠ n : ℕ in atTop,
      prob (n := n) a w (atLeast k) ≤ prob (n := n) a w (fun M => zeroRows k M ∨ zeroRows k Mᵀ) +
        prob (n := n) a w (fun M =>
          JSS.Multiplicity.proportionalRows {t | JSS.Multipliers.IsLawMultiplier w a t} k M ∨
            JSS.Multiplicity.proportionalRows {t | JSS.Multipliers.IsLawMultiplier w a t} k Mᵀ) + T ^ n := by
  obtain ⟨x, y, hxy⟩ := hn
  have : Nontrivial ι := ⟨x, y, fun h => hxy (congrArg w h)⟩
  obtain ⟨T, hT, hTM, h⟩ := JSS.Shannon.off_dominant_exponential a ha w hw hs ⟨x, y, hxy⟩ k hk
  refine ⟨T, hT, hTM, ?_⟩
  filter_upwards [h] with n hn
  refine le_trans ?_ (add_le_add le_rfl hn)
  unfold prob
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun X _ => ?_
  have h0 := weight_nonneg hw X
  by_cases ht : atLeast k (X.map a)
  · rw [ite_eq_left ht]
    by_cases h1 : zeroRows k (X.map a) ∨ zeroRows k (X.map a)ᵀ
    · rw [ite_eq_left h1]
      split_ifs <;> linarith
    by_cases h2 : JSS.Multiplicity.proportionalRows {t | JSS.Multipliers.IsLawMultiplier w a t} k (X.map a) ∨
        JSS.Multiplicity.proportionalRows {t | JSS.Multipliers.IsLawMultiplier w a t} k (X.map a)ᵀ
    · rw [ite_eq_left h2]
      split_ifs <;> linarith
    · have h3 : (X.map a).rank + k ≤ n ∧
          ¬JSS.Multiplicity.dominant {t | JSS.Multipliers.IsLawMultiplier w a t} k (X.map a) := by
        refine ⟨ht, ?_⟩
        rintro ((h | h) | (h | h))
        exacts [h1 (.inl h), h2 (.inl h), h1 (.inr h), h2 (.inr h)]
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
      linarith
  · rw [ite_eq_right ht]
    split_ifs <;> linarith

end FiniteMath.LawExamples
