module

public import Review.NearFair.CopySpaces
public import Review.NearFair.MotifBonferroni

@[expose] public section

/-!
# The actual first-plus-second-scale structured union

The theorem concerns the union of concrete row and column motif events.
Its error includes every within-family, between-family, and opposite-side
intersection. The remaining unstructured rank event is handled separately.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

abbrev SecondLabel (n : ℕ) := Copy2Label n ⊕ CopyCircuitLabel n 3

def secondPattern {n : ℕ} : SecondLabel n → (Fin n → Bool) → Prop :=
  Sum.elim copy2Pattern copyCircuitPattern

def secondRelations {n : ℕ} : SecondLabel n → Fin 2 → Fin n → ℝ :=
  Sum.elim copy2Relations copyCircuitRelations

def copyCircuitFirstMomentAt (p : ℝ) (n r c : ℕ) : ℝ :=
  ∑ l : CopyCircuitLabel n r,
    prob (bernMat p (Fin n) (Fin c)) (columnEvent (copyCircuitPattern l))

def secondSquareFirstMoment (p : ℝ) (n : ℕ) : ℝ := 2 * copyCircuitFirstMomentAt p n 3 n

def secondStructuredEvent (n : ℕ) : (Fin n → Fin n → Bool) → Prop :=
  twoSidedUnion (secondPattern (n := n))

theorem secondStructuredEvent_iff {n : ℕ} (M : Fin n → Fin n → Bool) :
    secondStructuredEvent n M ↔ copy2StructuredEvent n M ∨
      (∃ l : CopyCircuitLabel n 3, columnEvent (copyCircuitPattern l) M) ∨
      (∃ l : CopyCircuitLabel n 3, columnEvent (copyCircuitPattern l) (fun i j => M j i)) := by
  constructor
  · rintro ⟨⟨side, l⟩, hl⟩
    cases side <;> cases l with
    | inl l => first
        | exact Or.inl ⟨(false, l), hl⟩
        | exact Or.inl ⟨(true, l), hl⟩
    | inr l => first
        | exact Or.inr (Or.inl ⟨l, hl⟩)
        | exact Or.inr (Or.inr ⟨l, hl⟩)
  · rintro (⟨⟨side, l⟩, hl⟩ | ⟨l, hl⟩ | ⟨l, hl⟩)
    · refine ⟨(side, Sum.inl l), ?_⟩
      cases side <;> exact hl
    · exact ⟨(false, Sum.inr l), hl⟩
    · exact ⟨(true, Sum.inr l), hl⟩

theorem secondRelations_independent {n : ℕ} (l : SecondLabel n) :
    LinearIndependent ℝ (secondRelations l) := by
  cases l with
  | inl l => exact copy2Relations_independent l
  | inr l => exact copyCircuitRelations_independent l

theorem secondPattern_relations {n : ℕ} (l : SecondLabel n)
    (x : Fin n → Bool) (hx : secondPattern l x) : relationPattern (secondRelations l) x := by
  cases l with
  | inl l => exact copy2Pattern_relations l x hx
  | inr l => exact copyCircuitPattern_relations l x hx

theorem secondPattern_inter_le {n : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (l l' : SecondLabel n) (hne : l ≠ l') :
    columnMass p (fun x => secondPattern l x ∧ secondPattern l' x) ≤ h ^ 3 := by
  cases l with
  | inl l =>
      cases l' with
      | inl l' =>
          exact copy2Pattern_inter_le hp0 hp1 hh hp hpc l l'
            (fun he => hne (congrArg Sum.inl he))
      | inr l' => exact copy2_copyCircuit_inter_le (by decide) hp0 hp1 hh hh1 hp hpc l l'
  | inr l =>
      cases l' with
      | inl l' =>
          exact (le_of_eq (prob_congr _ (fun _ => and_comm))).trans
            (copy2_copyCircuit_inter_le (by decide) hp0 hp1 hh hh1 hp hpc l' l)
      | inr l' =>
          exact copyCircuitPattern_inter_le (by decide) hp0 hp1 hh hh1 hp hpc l l'
            (fun he => hne (congrArg Sum.inr he))

theorem secondFirstMoment_eq (p : ℝ) (n : ℕ) :
    2 * (∑ l : SecondLabel n, columnMass p (secondPattern l) ^ n) =
      copy2SquareFirstMoment p n + secondSquareFirstMoment p n := by
  rw [copy2SquareFirstMoment_eq_twice]
  unfold secondSquareFirstMoment copyCircuitFirstMomentAt copy2FirstMoment
  simp_rw [prob_columnEvent]
  simp only [Fintype.sum_sum_type, Fintype.card_fin, secondPattern, Sum.elim_inl, Sum.elim_inr]
  ring

theorem secondSquareFirstMoment_half (n : ℕ) :
    secondSquareFirstMoment (1 / 2) n =
      (480 * (n.choose 6 : ℝ) + 320 * n.choose 5) * (3 / 16 : ℝ) ^ n :=
  second_firstMoment_fair n

theorem card_secondLabel_le {n : ℕ} (hn : 1 ≤ n) :
    (Fintype.card (SecondLabel n) : ℝ) ≤ 32 * (n : ℝ) ^ 6 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hf := card_copy2SquareLabel_le hn
  simp only [Copy2SquareLabel, Fintype.card_prod, Fintype.card_bool] at hf
  push_cast at hf
  have h46 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ hn' (by decide)
  have h2 : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow n 2
  have h4 : ((n - 1).choose 4 : ℝ) ≤ (n : ℝ) ^ 4 := by
    have hs : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    have hc : ((n - 1).choose 4 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ 4 := by
      exact_mod_cast Nat.choose_le_pow (n - 1) 4
    exact hc.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 4)
  have hprod := mul_le_mul h2 h4 (Nat.cast_nonneg _) (pow_nonneg h0 2)
  have hcircle : (Fintype.card (CopyCircuitLabel n 3) : ℝ) ≤ 16 * (n : ℝ) ^ 6 := by
    rw [card_copyCircuitLabel]
    norm_num
    nlinarith only [hprod]
  rw [Fintype.card_sum]
  push_cast
  linarith

theorem secondStructured_probability_error {n : ℕ} (hn : 4 ≤ n) {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h) :
    |prob (bernMat p (Fin n) (Fin n)) (secondStructuredEvent n) -
      (copy2SquareFirstMoment p n + secondSquareFirstMoment p n)| ≤
      4096 * (n : ℝ) ^ 12 * h ^ (3 * n) := by
  have hb := twoSidedUnion_probability_error hn hp0 hp1 hh hh1 hp hpc
    (secondPattern (n := n)) secondRelations secondRelations_independent
    secondPattern_relations (secondPattern_inter_le hp0 hp1 hh hh1 hp hpc)
  rw [secondFirstMoment_eq] at hb
  apply hb.trans
  have hc := card_secondLabel_le (n := n) (by omega)
  have hc2 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (Fintype.card (SecondLabel n) : ℝ))
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2)) 2
  have he : (2 * (32 * (n : ℝ) ^ 6)) ^ 2 = 4096 * (n : ℝ) ^ 12 := by ring
  rw [he] at hc2
  exact mul_le_mul_of_nonneg_right hc2 (pow_nonneg hh _)

theorem secondStructured_probability_error_near_fair {n : ℕ} (hn : 4 ≤ n)
    {p : ℝ} (hp : |p - 1 / 2| ≤ 1 / 100) :
    |prob (bernMat p (Fin n) (Fin n)) (secondStructuredEvent n) -
      (copy2SquareFirstMoment p n + secondSquareFirstMoment p n)| ≤
      4096 * (n : ℝ) ^ 12 * (132651 / 1000000 : ℝ) ^ n := by
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hb := secondStructured_probability_error (h := 51 / 100) hn hp0 hp1
    (by norm_num) (by norm_num) (by linarith [(abs_le.mp hp).2])
    (by linarith [(abs_le.mp hp).1])
  norm_num [pow_mul] at hb
  exact hb

/-- Uniform on a fixed bias window, the concrete union has first moment
`F + S` up to an exponential error strictly below the third scale. -/
theorem secondStructured_uniform_exponential_error :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ 1 / 100 →
      |prob (bernMat p (Fin n) (Fin n)) (secondStructuredEvent n) -
        (copy2SquareFirstMoment p n + secondSquareFirstMoment p n)| ≤ (14 / 100 : ℝ) ^ n := by
  obtain ⟨N, hN⟩ := exists_polynomial_geometric_bound
    (a := (132651 / 1000000 : ℝ)) (b := (14 / 100 : ℝ)) (B := (4096 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 12
  refine ⟨max 4 N, fun n hn p hp => ?_⟩
  exact (secondStructured_probability_error_near_fair (le_of_max_le_left hn) hp).trans
    (hN n (le_of_max_le_right hn))

theorem secondStructuredEvent_forces_rank_defect {n : ℕ}
    (M : Fin n → Fin n → Bool) (hM : secondStructuredEvent n M) :
    (signMatrixRect M).rank + 2 ≤ n := by
  obtain ⟨⟨side, l⟩, hl⟩ := hM
  cases side
  · cases l with
    | inl l => exact copy2_event_forces_rank_defect l M hl
    | inr l => exact copyCircuit_event_forces_rank_defect l M hl
  · cases l with
    | inl l =>
        have h := copy2_event_forces_rank_defect l (fun i j => M j i) hl
        change (signMatrixRect M).transpose.rank + 2 ≤ n at h
        simpa only [rank_transpose] using h
    | inr l =>
        have h := copyCircuit_event_forces_rank_defect l (fun i j => M j i) hl
        change (signMatrixRect M).transpose.rank + 2 ≤ n at h
        simpa only [rank_transpose] using h

/-- The explicit second family is a genuine lower bound for corank two,
including its full finite-size coefficient and all overlap corrections. -/
theorem secondRank_probability_lower {n : ℕ} (hn : 4 ≤ n) {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h) :
    copy2SquareFirstMoment p n + secondSquareFirstMoment p n -
        4096 * (n : ℝ) ^ 12 * h ^ (3 * n) ≤
      prob (bernMat p (Fin n) (Fin n)) (fun M => (signMatrixRect M).rank + 2 ≤ n) := by
  have he := secondStructured_probability_error hn hp0 hp1 hh hh1 hp hpc
  have hm := prob_mono (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).nonneg
    (secondStructuredEvent_forces_rank_defect (n := n))
  linarith [(abs_le.mp he).1]

end

end NearFair
