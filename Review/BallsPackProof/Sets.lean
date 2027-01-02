module

public import Review.BallsBothProof.Upper
public import Review.BallsTypicalProof.Winner
public import Review.BallsFillingProof.Average

@[expose] public section

/-! Kept families: the greedy choice, the disjoint fibers, and the scores in one fiber. -/

noncomputable section
namespace BallsPack
open Finset
open BallsRows (Table Regular tables cnt)
open scoped Classical

variable {n d h : ℕ}

/-- The size of the largest subset of the tables with the property P, as a fraction. -/
def largest (n d : ℕ) (P : Finset (Table n) → Prop) : ℝ := ((((tables n d).powerset.filter P).sup card : ℕ) : ℝ) / #(tables n d)

lemma largest_ge {P : Finset (Table n) → Prop} {K : Finset (Table n)} (hK : K ⊆ tables n d) (hP : P K) : (#K : ℝ) / #(tables n d) ≤ largest n d P := by
  unfold largest
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
  exact le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 hK, hP⟩)

lemma largest_le {P : Finset (Table n) → Prop} {c : ℝ} (hc : 0 ≤ c) (H : ∀ K ⊆ tables n d, P K → (#K : ℝ) ≤ c * #(tables n d)) : largest n d P ≤ c := by
  unfold largest
  rcases (tables n d).eq_empty_or_nonempty with e | ne
  · rw [e]; simpa using hc
  have p : (0 : ℝ) < #(tables n d) := by exact_mod_cast card_pos.2 ne
  rw [div_le_iff₀ p]
  rcases ((tables n d).powerset.filter P).eq_empty_or_nonempty with e | ne'
  · rw [e]; simp only [sup_empty, Nat.bot_eq_zero, Nat.cast_zero]; positivity
  · obtain ⟨K, hK, e⟩ := exists_mem_eq_sup _ ne' (card : Finset (Table n) → ℕ)
    rw [e]
    obtain ⟨a, b⟩ := mem_filter.1 hK
    exact H K (mem_powerset.1 a) b

lemma largest_mono {P Q : Finset (Table n) → Prop} (H : ∀ K ⊆ tables n d, P K → Q K) : largest n d P ≤ largest n d Q := by
  unfold largest
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (sup_mono fun K hK => ?_)) (Nat.cast_nonneg _)
  obtain ⟨a, b⟩ := mem_filter.1 hK
  exact mem_filter.2 ⟨a, H K (mem_powerset.1 a) b⟩

/-- The greedy choice: keep one element and discard its neighbors. -/
lemma greedy {α : Type} (G : Finset α) (R : α → α → Prop) (re : ∀ X, R X X) (sy : ∀ X Y, R X Y → R Y X) {B : ℝ} (hB : ∀ X ∈ G, (#{Y ∈ G | R X Y} : ℝ) ≤ B) :
    ∃ K ⊆ G, (∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → ¬ R X Y) ∧ (#G : ℝ) ≤ #K * B := by
  obtain ⟨P, hP⟩ : ∃ P : Finset α → Prop, ∀ K, P K ↔ ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → ¬ R X Y := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨K, hK, mx⟩ := exists_max_image (G.powerset.filter P) card ⟨∅, mem_filter.2 ⟨by simp, (hP _).2 (by simp)⟩⟩
  obtain ⟨h1, h2⟩ := mem_filter.1 hK
  have h2 := (hP K).1 h2
  have h1 := mem_powerset.1 h1
  refine ⟨K, h1, h2, ?_⟩
  have cov : G ⊆ K.biUnion fun X => {Y ∈ G | R X Y} := by
    intro Y hY
    rw [mem_biUnion]
    by_contra q
    push Not at q
    have q' : ∀ X ∈ K, ¬ R X Y := fun X hX r => q X hX (mem_filter.2 ⟨hY, r⟩)
    have hYK : Y ∉ K := fun hk => q' Y hk (re Y)
    have := mx (insert Y K) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hY h1), (hP _).2 fun X hX Z hZ hXZ => by
      rcases mem_insert.1 hX with rfl | hX <;> rcases mem_insert.1 hZ with rfl | hZ
      · exact absurd rfl hXZ
      · exact fun r => q' Z hZ (sy _ _ r)
      · exact q' X (by assumption)
      · exact h2 X hX Z hZ hXZ⟩)
    rw [card_insert_of_notMem hYK] at this; omega
  calc (#G : ℝ) ≤ ∑ X ∈ K, (#{Y ∈ G | R X Y} : ℝ) := by exact_mod_cast (card_le_card cov).trans card_biUnion_le
    _ ≤ ∑ _X ∈ K, B := sum_le_sum fun X hX => hB X (h1 hX)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- The table seen from its rows (s = true) or from its columns. -/
def view (s : Bool) (X : Table n) : Table n := if s then X else BallsRows.flip X
lemma view_view (s : Bool) (X : Table n) : view s (view s X) = X := by cases s <;> rfl
lemma view_mem {s : Bool} {X : Table n} (h : X ∈ tables n d) : view s X ∈ tables n d := by
  cases s
  · have := (mem_filter.1 h).2; exact mem_filter.2 ⟨mem_univ _, this.2, this.1⟩
  · exact h

lemma cnt_view (s : Bool) (E : Table n → Prop) : cnt (tables n d) (fun X => E (view s X)) = cnt (tables n d) E := by
  unfold cnt
  congr 1
  refine card_bij (fun X _ => view s X) (fun X hX => ?_) (fun X _ Y _ e => ?_) fun Y hY => ?_
  · obtain ⟨a, b⟩ := BallsRows.mem_f.1 hX; exact BallsRows.mem_f.2 ⟨view_mem a, b⟩
  · rw [← view_view s X, e, view_view]
  · obtain ⟨a, b⟩ := BallsRows.mem_f.1 hY
    exact ⟨view s Y, BallsRows.mem_f.2 ⟨view_mem a, by show E (view s (view s Y)); rw [view_view]; exact b⟩, view_view s Y⟩

/-- Tables of a family that can be told apart after erasing the lines I on the side s have disjoint fibers there. -/
lemma piece {c : ℝ} (fill : ∀ (X : Table n), Regular X d → ∀ I : Finset (Fin n), #I = h → c * (n : ℝ) ^ (-(((h : ℝ) - 1) / 2)) * Real.exp (BallsFill.score I X) ≤ #(BallsFill.rowFiber d I X))
    (c0 : 0 ≤ c) (s : Bool) {K : Finset (Table n)} (hK : K ⊆ tables n d) {I : Finset (Fin n)} (hI : #I = h)
    (id : ∀ X ∈ K, ∀ Y ∈ K, (∀ i, i ∉ I → ∀ j, view s X i j = view s Y i j) → X = Y) {t : ℝ} (ht : ∀ X ∈ K, t ≤ BallsFill.score I (view s X))
    (E : Table n → Prop) (hE : ∀ X ∈ K, ∀ Y ∈ tables n d, (∀ i, i ∉ I → ∀ j, Y i j = view s X i j) → E Y) :
    #K * (c * (n : ℝ) ^ (-(((h : ℝ) - 1) / 2)) * Real.exp t) ≤ cnt (tables n d) E := by
  have dis : (K : Set (Table n)).PairwiseDisjoint fun X => BallsFill.rowFiber d I (view s X) := by
    intro X hX Y hY hXY
    rw [Function.onFun, disjoint_left]
    intro Z h1 h2
    have h1 := (mem_filter.1 h1).2
    have h2 := (mem_filter.1 h2).2
    exact hXY (id X hX Y hY fun i hi j => (h1 i hi j).symm.trans (h2 i hi j))
  have a : (∑ X ∈ K, #(BallsFill.rowFiber d I (view s X)) : ℕ) ≤ #{X ∈ tables n d | E X} := by
    rw [← card_biUnion dis]
    refine card_le_card fun Y hY => ?_
    obtain ⟨X, hX, h1⟩ := mem_biUnion.1 hY
    obtain ⟨h1, h2⟩ := mem_filter.1 h1
    exact mem_filter.2 ⟨h1, hE X hX Y h1 h2⟩
  have b : (∑ X ∈ K, (#(BallsFill.rowFiber d I (view s X)) : ℝ)) ≤ cnt (tables n d) E := by unfold cnt; exact_mod_cast a
  refine le_trans ?_ b
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun X hX => le_trans ?_ (fill (view s X) (mem_filter.1 (view_mem (hK hX))).2 I hI)
  have := ht X hX
  gcongr

/-- The function log binom(h, t). -/
abbrev flog (h : ℕ) : ℕ → ℝ := BallsTypical.flog h

/-- The score is n mu + tau W. -/
lemma score_eq {X : Table n} (hX : Regular X d) (n0 : 0 < n) {f : ℕ → ℝ} (h0 : BallsNormal.tau h (d / n) f ≠ 0) {I : Finset (Fin n)} (hI : #I = h) :
    ∑ j, f #{i ∈ I | X i j = true} = n * BallsNormal.bern h (d / n) f + BallsNormal.tau h (d / n) f * BallsGroup.W h (d / n) f X I := by
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  have s : ∑ j, ((#{i ∈ I | X i j = true} : ℝ) - h * ((d : ℝ) / n)) = 0 := by
    have e : ∑ j, #{i ∈ I | X i j = true} = h * d := by
      simp only [card_filter]
      rw [sum_comm]
      simp only [← card_filter]
      rw [sum_congr rfl fun i _ => hX.1 i, sum_const, hI, smul_eq_mul]
    rw [sum_sub_distrib, ← Nat.cast_sum, e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp; ring
  have one : ∀ j, f #{i ∈ I | X i j = true} = BallsNormal.bern h (d / n) f + BallsNormal.slope h (d / n) f * ((#{i ∈ I | X i j = true} : ℝ) - h * ((d : ℝ) / n)) +
      BallsNormal.tau h (d / n) f * BallsNormal.res h (d / n) f #{i ∈ I | X i j = true} := by
    intro j; unfold BallsNormal.res; field_simp; ring
  rw [sum_congr rfl fun j _ => one j, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, s, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold BallsGroup.W; ring

lemma fill_score {X : Table n} (hX : Regular X d) (n0 : 0 < n) (h0 : BallsNormal.tau h (d / n) (flog h) ≠ 0) {I : Finset (Fin n)} (hI : #I = h) :
    BallsFill.score I X = n * BallsFill.mean h (d / n) + BallsNormal.tau h (d / n) (flog h) * BallsGroup.W h (d / n) (flog h) X I := by
  have := score_eq hX n0 h0 hI
  rw [show BallsFill.mean h (d / n) = BallsNormal.bern h (d / n) (flog h) from rfl, ← this]
  unfold BallsFill.score BallsFill.ones; rw [hI]; rfl

/-- Refilling the rows I does not change the scores of the rows J outside I. -/
lemma keep_same {p : ℝ} {f : ℕ → ℝ} {X Y : Table n} {I J : Finset (Fin n)} (o : ∀ i, i ∉ I → ∀ j, Y i j = X i j) (hJ : Disjoint J I) :
    BallsGroup.W h p f Y J = BallsGroup.W h p f X J := by
  unfold BallsGroup.W
  refine sum_congr rfl fun j _ => ?_
  congr 2; refine filter_congr fun i hi => ?_
  rw [o i (disjoint_left.1 hJ hi) j]

/-- It changes the scores of the columns by a bounded amount. -/
lemma keep_other {p B : ℝ} {f : ℕ → ℝ} (hB : ∀ t ≤ h, |BallsNormal.res h p f t| ≤ B) {X Y : Table n} {I J : Finset (Fin n)} (hI : #I = h) (hJ : #J = h) (o : ∀ i, i ∉ I → ∀ j, Y i j = X i j) :
    BallsGroup.W h p f (BallsRows.flip Y) J ≤ BallsGroup.W h p f (BallsRows.flip X) J + 2 * h * B := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le _))
  have cJ : ∀ (Z : Table n) i, #{j ∈ J | BallsRows.flip Z j i = true} ≤ h := fun Z i => (card_filter_le _ _).trans hJ.le
  have key : BallsGroup.W h p f (BallsRows.flip Y) J - BallsGroup.W h p f (BallsRows.flip X) J ≤ ∑ i, if i ∈ I then 2 * B else 0 := by
    unfold BallsGroup.W
    rw [← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    split_ifs with hi
    · have a := (abs_le.1 (hB _ (cJ Y i))).2
      have b := (abs_le.1 (hB _ (cJ X i))).1
      linarith
    · have : #{j ∈ J | BallsRows.flip Y j i = true} = #{j ∈ J | BallsRows.flip X j i = true} := by
        congr 1; refine filter_congr fun j _ => ?_
        show Y i j = true ↔ X i j = true
        rw [o i hi j]
      rw [this, sub_self]
  rw [← sum_filter, sum_const, filter_mem_eq_inter, univ_inter, hI, nsmul_eq_mul] at key
  linarith

end BallsPack
