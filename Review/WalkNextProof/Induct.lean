module

public import Review.WalkMoreProof.Base
public import Review.WalkNextProof.Pair

@[expose] public section

/-!
# Merging the odds

The words that obey a signed tie have the odds of the merged matrix, where a double step
has the product of the two odds. If the merge keeps the rank, the gain in fair mass pays
for one more block. If it lowers the rank, nothing is lost.
-/

noncomputable section
namespace FiniteMath.WalkNext

open Finset
open scoped Classical
open LazyWalk LazyWalk.Exact

variable {I N R : Type} [Fintype I] {u : I → ℝ}

theorem odds_combine [Fintype R] (h0 : ∀ i, 0 ≤ u i) (A : Matrix N I ℚ) (q : Merge.Order I R)
    (same : Bool) :
    oddsW (merged u q) (Merge.combine A q (Merge.direction same)).col ≤ oddsW u A.col := by
  let embed (x : Option R → Step) : I → Step :=
    Merge.assemble q (x, Option.map (Merge.mate same) (x none))
  have hi : Function.Injective embed :=
    fun _ _ h => congrArg Prod.fst ((Merge.assemble q).injective h)
  let f (y : I → Step) := (∏ i, odd (u i) (y i)) * if stepSum A.col y = 0 then 1 else 0
  have hf (y : I → Step) : 0 ≤ f y :=
    mul_nonneg (prod_nonneg fun i _ => odd_nonneg (h0 i) _) (by split <;> norm_num)
  have hj (t : Step) : (jump (Option.map (Merge.mate same) t) : ℚ) =
      Merge.direction same * jump t := by
    cases t <;> simp [jump, Merge.mate_sign]
  calc
    _ = ∑ x, f (embed x) := by
      refine sum_congr (by ext; simp) fun x _ => ?_
      have hs : A.mulVec (fun i => (jump (embed x i) : ℚ)) =
          (Merge.combine A q (Merge.direction same)).mulVec (fun j => (jump (x j) : ℚ)) := by
        rw [Merge.on_slice A q (Merge.direction same) _ (by simp [embed, hj])]
        simp [embed]
      simp only [f]
      rw [stepSum_col, stepSum_col, hs]
      congr 1
      rw [← q.prod_comp (fun i => odd (u i) (embed x i)), Fintype.prod_option,
        Fintype.prod_option, Fintype.prod_option, ← mul_assoc]
      simp only [embed, Merge.assemble_none, Merge.assemble_some, merged]
      congr 1
      cases x none <;> simp [odd]
    _ = ∑ y ∈ univ.image embed, f y := (sum_image hi.injOn).symm
    _ ≤ ∑ y, f y := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hf y

theorem signMass_nonneg (A : Matrix N I ℚ) (b : N → ℚ) : 0 ≤ signMass A b :=
  div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)

theorem fair_le_one (A : Matrix N I ℚ) (b : N → ℚ) : 2^A.rank * signMass A b ≤ 1 := by
  have h := WalkMore.signMass_le_half A (fun j => (b j : ℝ))
  rw [WalkMore.signMass_cast] at h
  calc
    _ ≤ (2:ℝ)^A.rank * (1/2)^A.rank := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

/-- The word that stays put. -/
theorem one_le_odds (h0 : ∀ i, 0 ≤ u i) (A : Matrix N I ℚ) : 1 ≤ oddsW u A.col := by
  have h := single_le_sum (f := fun y : I → Step =>
    (∏ i, odd (u i) (y i)) * (if stepSum A.col y = 0 then 1 else 0))
    (fun y _ => mul_nonneg (prod_nonneg fun i _ => odd_nonneg (h0 i) _) (by split <;> norm_num))
    (mem_univ fun _ => none)
  have hz : stepSum A.col (fun _ => none) = 0 := by simp [stepSum, jump]
  simp only [hz, odd, prod_const_one, ite_true, mul_one] at h
  exact h

theorem sum_odds (u : I → ℝ) :
    ∑ y : I → Step, ∏ i, odd (u i) (y i) = ∏ i, (1 + 2 * u i) := by
  rw [← Fintype.prod_sum (fun i t => odd (u i) t)]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_option, sum_bits]
  simp only [odd]
  ring

theorem mulVec_of_rank_zero [Fintype N] {A : Matrix N I ℚ} (h : A.rank = 0) (x : I → ℚ) :
    A.mulVec x = 0 := by
  have hz : A.mulVecLin.range = ⊥ :=
    Submodule.finrank_eq_zero.mp (A.finrank_range_mulVecLin.trans h)
  have : A.mulVec x ∈ A.mulVecLin.range := ⟨x, rfl⟩
  rwa [hz, Submodule.mem_bot] at this

theorem low_singletons (u : I → ℝ) : low u (Fintype.card I) ≤ ∏ i, (1 + 2 * u i) := by
  rcases Nat.eq_zero_or_pos (Fintype.card I) with h | h
  · rw [h, low_zero]
    have := Fintype.card_eq_zero_iff.mp h
    rw [Fintype.prod_empty]
  · refine (low_le (f := id) Function.surjective_id rfl h).trans (le_of_eq ?_)
    refine prod_congr rfl fun i _ => ?_
    simp [fib]

variable [Fintype N]

omit [Fintype N] in
theorem oriented (A : Matrix N I ℚ) (b : N → ℚ) (hm : 0 < signMass A b) [Fintype R]
    (q : Merge.Order I R) (hc : 14 / 100 < |condPair A b (q none) (q (some none))|) :
    ∃ same : Bool,
      57/50 * signMass A b < signMass (Merge.combine A q (Merge.direction same)) b := by
  let c := condPair A b (q none) (q (some none))
  obtain ⟨same, hs⟩ : ∃ same : Bool, (if same then (1 : ℝ) else -1) * c = |c| := by
    rcases le_total 0 c with h | h
    · exact ⟨true, by simp [abs_of_nonneg h]⟩
    · exact ⟨false, by simp [abs_of_nonpos h]⟩
  refine ⟨same, ?_⟩
  rw [Merge.signMass_condPair A q same b hm, show
    (if same then (1 : ℝ) else -1) * condPair A b (q none) (q (some none)) = |c| from hs]
  exact mul_lt_mul_of_pos_right (by have : 14/100 < |c| := hc; linarith) hm

/-- The bound for the matrix A and a target b. -/
def Holds (A : Matrix N I ℚ) (b : N → ℚ) (u : I → ℝ) : Prop :=
  2^A.rank * signMass A b * low u (Fintype.card I - A.rank) ≤ oddsW u A.col

/-- In a reverse comparison some merge lowers the rank, if the bound holds for fewer
columns. -/
theorem drop_of_reverse (A : Matrix N I ℚ) (b : N → ℚ)
    (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1/30) (hk : 0 < A.rank)
    (ha : A.rank < Fintype.card I) (hm : 0 < signMass A b)
    (ih : ∀ {J : Type} [Fintype J] (B : Matrix N J ℚ) (v : J → ℝ), (∀ i, 0 ≤ v i) →
      (∀ i, v i ≤ 1/30) → Fintype.card J < Fintype.card I → Holds B b v)
    (hrev : oddsW u A.col ≤ 2^A.rank * signMass A b * low u (Fintype.card I - A.rank))
    (hs : oddsW u A.col < 2^A.rank * signMass A b * low u (Fintype.card I - A.rank) ∨
      ∀ i, 0 < u i) :
    ∃ (R : Type) (_ : Fintype R) (q : Merge.Order I R) (same : Bool),
      let B := Merge.combine A q (Merge.direction same)
      A.rank = B.rank + 1 ∧ Fintype.card I = Fintype.card (Option R) + 1 ∧
      2^B.rank * signMass B b = 2^A.rank * signMass A b ∧
      low u (Fintype.card I - A.rank) ≤ low (merged u q) (Fintype.card (Option R) - B.rank) ∧
      Holds B b (merged u q) ∧ oddsW (merged u q) B.col ≤ oddsW u A.col := by
  obtain ⟨i, j, hij, hc⟩ := forced A b h0 h1 hk ha hm hrev hs
  obtain ⟨R, inst, q, hi, hj⟩ := Merge.order_exists hij
  obtain ⟨same, hg⟩ := oriented A b hm q (by rw [hi, hj]; exact hc)
  have hcard := Merge.card_formula q
  refine ⟨R, inst, q, same, ?_⟩
  intro B
  have hB : Holds B b (merged u q) :=
    ih B _ (merged_nonneg h0 q) (merged_le h0 h1 q) (by omega)
  have hW : oddsW (merged u q) B.col ≤ oddsW u A.col := odds_combine h0 A q same
  have hBr : B.rank ≤ Fintype.card (Option R) := B.rank_le_card_width
  have hlow := low_pos (merged_nonneg h0 q) (a := Fintype.card (Option R) - B.rank)
    (Nat.sub_le _ _)
  rcases Merge.rank_cases A q (Merge.direction same) with hr | hr
  · exfalso
    change B.rank = A.rank at hr
    have hsplit := low_split h0 h1 q (a := Fintype.card (Option R) - B.rank) (Nat.sub_le _ _)
    rw [show Fintype.card (Option R) - B.rank + 1 = Fintype.card I - A.rank by omega] at hsplit
    have h3 := (hB.trans hW).trans hrev
    have h2 : (0:ℝ) < 2^A.rank := by positivity
    rw [hr] at h3 hsplit hlow
    have h4 := mul_le_mul_of_nonneg_left hsplit (by positivity : 0 ≤ 2^A.rank * signMass A b)
    have h5 : 2^A.rank * (57/50 * signMass A b) * low (merged u q) (Fintype.card (Option R) - A.rank)
        < 2^A.rank * signMass B b * low (merged u q) (Fintype.card (Option R) - A.rank) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hg h2) hlow
    have h6 : 0 < 2^A.rank * signMass A b * low (merged u q) (Fintype.card (Option R) - A.rank) := by
      positivity
    have h7 := h5.trans_le (h3.trans h4)
    nlinarith
  · change A.rank = B.rank + 1 at hr
    have hmB : 0 < signMass B b := lt_trans (by positivity) hg
    have hd : signMass B b = 2 * signMass A b :=
      Merge.double_of_drop A q same b (by change B.rank < A.rank; omega) hmB
    refine ⟨hr, hcard, ?_, ?_, hB, hW⟩
    · rw [hd, hr, pow_succ]; ring
    · have h := low_join (u := u) q (a := Fintype.card (Option R) - B.rank) (Nat.sub_le _ _)
      rw [show Fintype.card (Option R) - B.rank = Fintype.card I - A.rank by omega] at h ⊢
      exact h

omit [Fintype N] in
theorem bound_full (A : Matrix N I ℚ) (b : N → ℚ) (h0 : ∀ i, 0 ≤ u i)
    (h : A.rank = Fintype.card I) : Holds A b u := by
  rw [Holds, h, Nat.sub_self, low_zero, mul_one, ← h]
  exact (fair_le_one A b).trans (one_le_odds h0 A)

theorem rank_zero_low (A : Matrix N I ℚ) (u : I → ℝ) (hr : A.rank = 0) :
    low u (Fintype.card I - A.rank) ≤ oddsW u A.col := by
  rw [hr, Nat.sub_zero]
  refine (low_singletons u).trans (le_of_eq ?_)
  rw [← sum_odds u]
  refine sum_congr rfl fun y _ => ?_
  rw [stepSum_col, mulVec_of_rank_zero hr, ite_eq_left rfl, mul_one]

theorem bound_all (b : N → ℚ) (n : ℕ) : ∀ {I : Type} [Fintype I] (A : Matrix N I ℚ) (u : I → ℝ),
    (∀ i, 0 ≤ u i) → (∀ i, u i ≤ 1/30) → Fintype.card I = n → Holds A b u := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro I _ A u h0 h1 hn
    rcases A.rank_le_card_width.eq_or_lt with hr | hr
    · exact bound_full A b h0 hr
    have hlow := low_pos h0 (a := Fintype.card I - A.rank) (Nat.sub_le _ _)
    rcases Nat.eq_zero_or_pos A.rank with hz | hk
    · refine le_trans ?_ (rank_zero_low A u hz)
      exact mul_le_of_le_one_left hlow.le (fair_le_one A b)
    by_contra hbad
    have hlt := lt_of_not_ge hbad
    have hW := oddsW_nonneg h0 A.col
    have hm : 0 < signMass A b := by
      refine (signMass_nonneg A b).lt_of_ne fun h => ?_
      rw [← h, mul_zero, zero_mul] at hlt
      exact hlt.not_ge hW
    obtain ⟨R, _, q, same, hrk, hc, hM, hL, hB, hle⟩ := drop_of_reverse A b h0 h1 hk hr hm
      (fun B v h2 h3 h4 => ih _ (hn ▸ h4) B v h2 h3 rfl) hlt.le (.inl hlt)
    refine hbad (le_trans ?_ (hB.trans hle))
    rw [hM]
    exact mul_le_mul_of_nonneg_left hL (by positivity)

/-- The bound in odds. -/
theorem bound (A : Matrix N I ℚ) (b : N → ℚ) (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1/30) :
    2^A.rank * signMass A b * low u (Fintype.card I - A.rank) ≤ oddsW u A.col :=
  bound_all b _ A u h0 h1 rfl

/-- Equality at positive odds forces target zero and the largest fair mass. -/
theorem equality_all (b : N → ℚ) (n : ℕ) :
    ∀ {I : Type} [Fintype I] (A : Matrix N I ℚ) (u : I → ℝ),
    (∀ i, 0 < u i) → (∀ i, u i ≤ 1/30) → Fintype.card I = n → A.rank < Fintype.card I →
    2^A.rank * signMass A b * low u (Fintype.card I - A.rank) = oddsW u A.col →
      b = 0 ∧ 2^A.rank * signMass A b = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro I _ A u hp h1 hn hr he
    have h0 : ∀ i, 0 ≤ u i := fun i => (hp i).le
    have hlow := low_pos h0 (a := Fintype.card I - A.rank) (Nat.sub_le _ _)
    have hW := one_le_odds h0 A
    have hm : 0 < signMass A b := by
      refine (signMass_nonneg A b).lt_of_ne fun h => ?_
      rw [← h, mul_zero, zero_mul] at he
      linarith
    rcases Nat.eq_zero_or_pos A.rank with hz | hk
    · constructor
      · obtain ⟨x, hx⟩ := Merge.hits_range hm
        rw [← hx, Matrix.mulVecLin_apply, mulVec_of_rank_zero hz]
      · refine le_antisymm (fair_le_one A b) ?_
        have h2 := rank_zero_low A u hz
        rw [← he] at h2
        exact (le_mul_iff_one_le_left hlow).mp h2
    obtain ⟨R, _, q, same, hrk, hc, hM, hL, hB, hle⟩ := drop_of_reverse A b h0 h1 hk hr hm
      (fun B v h2 h3 _ => bound_all b _ B v h2 h3 rfl) he.ge (.inr hp)
    have h2 := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 2^A.rank * signMass A b)
    rw [← hM] at h2 ⊢
    refine ih (Fintype.card (Option R)) (by omega) _ _ (merged_pos hp q) (merged_le h0 h1 q) rfl
      (by omega) (le_antisymm hB ?_)
    rw [← hM] at he
    exact hle.trans (he.ge.trans h2)

end FiniteMath.WalkNext
