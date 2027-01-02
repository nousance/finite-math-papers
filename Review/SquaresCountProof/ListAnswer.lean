module

public import Review.SquaresCountProof.ListTest

@[expose] public section

/-! # The list test for the uniform regular square -/

noncomputable section
namespace SquaresCt
open Finset MarginCost MarginLowRank MarginGood MarginGain Module MarginMatch
open scoped Classical

abbrev defi {n : ℕ} (X : Table n n) : ℕ := MarginLowRank.Answer.deficiency X
abbrev prob (n a : ℕ) (E : Table n n → Prop) : ℝ := MarginLowRank.Answer.pr n n a a E

/-- Deficiency one and no vanishing minor of order n - 2. -/
def Core {n : ℕ} (p : ℝ) (X : Table n n) : Prop := defi X = 1 ∧ ¬ Minor p X

lemma core_tr {n : ℕ} {p : ℝ} {X : Table n n} (h : Core p X) : Core p (tr X) :=
  ⟨(tr_deficiency X).trans h.1, fun h' => h.2 (minor_tr h')⟩

lemma core_link {n : ℕ} {p : ℝ} (hn : 4 ≤ n) {X : Table n n} (h : Core p X) {i i' : Fin n} (ne : i ≠ i') :
    ¬ MarginGain.Answer.Linked p X i i' := fun l => h.2 (link_minor hn ne l)

lemma core_forest {n : ℕ} {p : ℝ} (hn : 4 ≤ n) {X : Table n n} (h : Core p X) : ¬ Forest p 1 X := by
  rintro ⟨G, -, c, hG⟩
  obtain ⟨e, he⟩ := Set.ncard_eq_one.1 c
  induction e using Sym2.ind with
  | _ x y =>
    have : G.Adj x y := by
      have : s(x, y) ∈ G.edgeSet := by rw [he]; rfl
      exact this
    exact core_link hn h this.ne (hG x y this)

/-- An event that is rare among the tables with a long relation is negligible on the core. -/
theorem core_reduce {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) {c₁ : ℝ} (c1 : 0 < c₁) :
    ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      ∀ F : Table n n → Prop,
        (#{X : Table n n | Reg a a X ∧ n - (tab ℚ X).rank ≤ 1 ∧ LongRel 1 (⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ + 1) X ∧ F X} : ℝ) ≤
            (#{X : Table n n | Reg a a X} : ℝ) * Real.exp (-(n * Real.binEntropy p) - c₁ * n) →
          prob n a (fun X => Core p X ∧ F X) ≤ Real.exp (-(n * Real.binEntropy p) - c * n) := by
  obtain ⟨c₂, c2, n₁, H1⟩ := rows_gain hη hη1 one_pos (k := 1) le_rfl
  obtain ⟨c, hc'⟩ : ∃ x, x = min c₁ c₂ := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc']; positivity
  refine ⟨c / 2, by positivity, max n₁ (max 4 ⌈2 / c⌉₊), ?_⟩
  intro n hn p p1 p2 a ha F hF
  apply MarginGain.Answer.pr_bound (Real.exp_pos _).le
  have b1 := H1 n n (by omega) le_rfl (by rw [one_mul]) p p1 p2 a a ha ha
  obtain ⟨Tt, hT⟩ : ∃ x, x = (#{X : Table n n | Reg a a X} : ℝ) := ⟨_, rfl⟩
  have Tt0 : 0 ≤ Tt := by rw [hT]; positivity
  obtain ⟨K, hK⟩ : ∃ x, x = -(n * Real.binEntropy p) := ⟨_, rfl⟩
  rw [Nat.cast_one, one_mul] at b1
  rw [← hT, ← hK] at b1 hF ⊢
  let P1 : Table n n → Prop := fun X => Reg a a X ∧ 1 ≤ n - (tab ℝ X).rank ∧ ¬ Forest p 1 X ∧ ¬ (n = n ∧ LongRel 1 (scaleW 1 n) X)
  let P2 : Table n n → Prop := fun X => Reg a a X ∧ n - (tab ℚ X).rank ≤ 1 ∧ LongRel 1 (⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ + 1) X ∧ F X
  have b1' : (#(univ.filter P1) : ℝ) ≤ Tt * Real.exp (K - c₂ * n) :=
    le_trans (Nat.cast_le.2 (MarginGain.Answer.count_mono _ _ fun _ h => h)) b1
  have b2' : (#(univ.filter P2) : ℝ) ≤ Tt * Real.exp (K - c₁ * n) :=
    le_trans (Nat.cast_le.2 (MarginGain.Answer.count_mono _ _ fun _ h => h)) hF
  have un : (#{X : Table n n | Reg a a X ∧ Core p X ∧ F X} : ℝ) ≤ #(univ.filter P1) + #(univ.filter P2) := by
    have : ({X : Table n n | Reg a a X ∧ Core p X ∧ F X} : Finset _) ⊆ univ.filter P1 ∪ univ.filter P2 := by
      intro X hX
      obtain ⟨-, reg, core, f⟩ := mem_filter.1 hX
      have d : n - (tab ℝ X).rank = 1 := core.1
      have dq := MarginGain.Answer.rank_real X
      by_cases l : LongRel 1 (scaleW 1 n) X
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, reg, by omega, l, f⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, reg, d.ge, core_forest (by omega) core, fun h => l h.2⟩)
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
  have w : ∀ c', c ≤ c' → Tt * Real.exp (K - c' * n) ≤ Tt * Real.exp (K - c * n) := by
    intro c' h; gcongr
  have w1 := w c₁ (by rw [hc']; exact min_le_left _ _)
  have w2 := w c₂ (by rw [hc']; exact min_le_right _ _)
  have two : (2 : ℝ) ≤ Real.exp (c / 2 * n) := by
    have : (⌈2 / c⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈2 / c⌉₊ ≤ n)
    have := (Nat.le_ceil (2 / c)).trans this
    rw [div_le_iff₀ c0] at this
    linarith [Real.add_one_le_exp (c / 2 * n)]
  refine le_trans (Nat.cast_le.2 (MarginGain.Answer.count_mono _ _ fun _ h => h)) (le_trans un ?_)
  calc _ ≤ 2 * (Tt * Real.exp (K - c * n)) := by linarith
    _ ≤ Real.exp (c / 2 * n) * (Tt * Real.exp (K - c * n)) := by gcongr
    _ = _ := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

def Rows {n j : ℕ} (p : ℝ) (L : Finset (Fin j → Fin n → ℚ)) (X : Table n n) : Prop :=
  ∃ w ∈ L, ∀ l, (fun i => (w l i : ℝ)) ∈ Submodule.span ℝ (Set.range fun i k => (if X i k then (1 : ℝ) else 0) - p)

def Cols {n j : ℕ} (p : ℝ) (L : Finset (Fin j → Fin n → ℚ)) (X : Table n n) : Prop :=
  ∃ w ∈ L, ∀ l, (fun i => (w l i : ℝ)) ∈ Submodule.span ℝ (Set.range fun k i => (if X i k then (1 : ℝ) else 0) - p)

theorem list_columns {η ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hε : 0 < ε) (j : ℕ) :
    ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      ∀ L : Finset (Fin j → Fin n → ℚ), (#L : ℝ) ≤ Real.exp ((j * Real.binEntropy p - ε) * n) →
        (∀ w ∈ L, LinearIndependent ℚ w ∧ ∀ l, ∑ i, w l i = 0) →
          prob n a (fun X => Core p X ∧ Cols p L X) ≤ Real.exp (-(n * Real.binEntropy p) - c * n) := by
  obtain ⟨n₁, H⟩ := list_count hη hη1 hε j
  obtain ⟨c, c0, n₂, R⟩ := core_reduce hη hη1 (show 0 < ε / 2 by positivity)
  refine ⟨c, c0, max n₁ n₂, ?_⟩
  intro n hn p p1 p2 a ha L hL good
  refine R n (by omega) p p1 p2 a ha _ (le_trans (Nat.cast_le.2 (MarginGain.Answer.count_mono _ _ ?_)) (H n (by omega) p p1 p2 a ha L hL good))
  rintro X ⟨h1, h2, h3, w, hw, h4⟩
  refine ⟨h1, h2, h3, w, hw, fun l => ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (h4 l)
  refine ⟨c, fun i => ?_⟩
  rw [← congrFun hc i, Finset.sum_apply]
  exact sum_congr rfl fun k _ => mul_comm _ _

theorem list_rows {η ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hε : 0 < ε) (j : ℕ) :
    ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      ∀ L : Finset (Fin j → Fin n → ℚ), (#L : ℝ) ≤ Real.exp ((j * Real.binEntropy p - ε) * n) →
        (∀ w ∈ L, LinearIndependent ℚ w ∧ ∀ l, ∑ i, w l i = 0) →
          prob n a (fun X => Core p X ∧ Rows p L X) ≤ Real.exp (-(n * Real.binEntropy p) - c * n) := by
  obtain ⟨c, c0, n₁, H⟩ := list_columns hη hη1 hε j
  refine ⟨c, c0, n₁, fun n hn p p1 p2 a ha L hL good => ?_⟩
  refine le_trans ?_ (H n hn p p1 p2 a ha L hL good)
  show MarginLowRank.Answer.pr n n a a _ ≤ MarginLowRank.Answer.pr n n a a _
  rw [← pr_tr fun X => Core p X ∧ Cols p L X]
  exact MarginPairs.pr_mono fun X _ h => ⟨core_tr h.1, h.2⟩

end SquaresCt
