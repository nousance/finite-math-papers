module

public import Review.NearFair.SecondUnion
public import Review.NearFair.ThetaRelations

@[expose] public section

/-!
# Concrete third-scale motif family and first moment

The extra family comprises a copy with a six-circuit, and theta motifs.
The same canonical label events are used at every bias.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

abbrev ThirdLabel (n : ℕ) := SecondLabel n ⊕ (CopyCircuitLabel n 5 ⊕ ThetaLabel n)

def thirdPattern {n : ℕ} : ThirdLabel n → (Fin n → Bool) → Prop :=
  Sum.elim secondPattern (Sum.elim copyCircuitPattern thetaLabelPattern)

def thirdRelations {n : ℕ} : ThirdLabel n → Fin 2 → Fin n → ℝ :=
  Sum.elim secondRelations (Sum.elim copyCircuitRelations thetaRelations)

def thetaFirstMomentAt (p : ℝ) (n c : ℕ) : ℝ :=
  ∑ l : ThetaLabel n,
    prob (bernMat p (Fin n) (Fin c)) (columnEvent (thetaLabelPattern l))

def thirdSquareFirstMoment (p : ℝ) (n : ℕ) : ℝ :=
  2 * copyCircuitFirstMomentAt p n 5 n + 2 * thetaFirstMomentAt p n n

def thirdStructuredEvent (n : ℕ) : (Fin n → Fin n → Bool) → Prop :=
  twoSidedUnion (thirdPattern (n := n))

theorem thirdStructuredEvent_iff {n : ℕ} (M : Fin n → Fin n → Bool) :
    thirdStructuredEvent n M ↔ secondStructuredEvent n M ∨
      (∃ l : CopyCircuitLabel n 5, columnEvent (copyCircuitPattern l) M) ∨
      (∃ l : CopyCircuitLabel n 5, columnEvent (copyCircuitPattern l) (fun i j => M j i)) ∨
      (∃ l : ThetaLabel n, columnEvent (thetaLabelPattern l) M) ∨
      (∃ l : ThetaLabel n, columnEvent (thetaLabelPattern l) (fun i j => M j i)) := by
  constructor
  · rintro ⟨⟨side, l⟩, hl⟩
    cases side <;> rcases l with l | (l | l)
    · exact Or.inl ⟨(false, l), hl⟩
    · exact Or.inr (Or.inl ⟨l, hl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨l, hl⟩)))
    · exact Or.inl ⟨(true, l), hl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨l, hl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨l, hl⟩)))
  · rintro (⟨⟨side, l⟩, hl⟩ | ⟨l, hl⟩ | ⟨l, hl⟩ | ⟨l, hl⟩ | ⟨l, hl⟩)
    · refine ⟨(side, Sum.inl l), ?_⟩
      cases side <;> exact hl
    · exact ⟨(false, Sum.inr (Sum.inl l)), hl⟩
    · exact ⟨(true, Sum.inr (Sum.inl l)), hl⟩
    · exact ⟨(false, Sum.inr (Sum.inr l)), hl⟩
    · exact ⟨(true, Sum.inr (Sum.inr l)), hl⟩

theorem thirdRelations_independent {n : ℕ} (l : ThirdLabel n) :
    LinearIndependent ℝ (thirdRelations l) := by
  rcases l with l | (l | l)
  · exact secondRelations_independent l
  · exact copyCircuitRelations_independent l
  · exact thetaRelations_independent l

theorem thirdPattern_relations {n : ℕ} (l : ThirdLabel n)
    (x : Fin n → Bool) (hx : thirdPattern l x) : relationPattern (thirdRelations l) x := by
  rcases l with l | (l | l)
  · exact secondPattern_relations l x hx
  · exact copyCircuitPattern_relations l x hx
  · exact thetaPattern_relations l x hx

theorem thirdFirstMoment_eq (p : ℝ) (n : ℕ) :
    2 * (∑ l : ThirdLabel n, columnMass p (thirdPattern l) ^ n) =
      copy2SquareFirstMoment p n + secondSquareFirstMoment p n + thirdSquareFirstMoment p n := by
  have hs := secondFirstMoment_eq p n
  unfold thirdSquareFirstMoment copyCircuitFirstMomentAt thetaFirstMomentAt
  simp_rw [prob_columnEvent]
  simp only [Fintype.sum_sum_type, Fintype.card_fin, thirdPattern, Sum.elim_inl, Sum.elim_inr]
  simp only [Fintype.sum_sum_type] at hs
  linarith only [hs]

theorem thirdSquareFirstMoment_half (n : ℕ) :
    thirdSquareFirstMoment (1 / 2) n =
      (3584 * (n.choose 8 : ℝ) + 2688 * n.choose 7 + 960 * n.choose 6) * (5 / 32 : ℝ) ^ n :=
  third_firstMoment_fair n

theorem card_thirdLabel_le {n : ℕ} (hn : 1 ≤ n) :
    (Fintype.card (ThirdLabel n) : ℝ) ≤ 1024 * (n : ℝ) ^ 8 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs := card_secondLabel_le hn
  have h68 : (n : ℝ) ^ 6 ≤ (n : ℝ) ^ 8 := pow_le_pow_right₀ hn' (by decide)
  have h2 : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow n 2
  have h6 : ((n - 1).choose 6 : ℝ) ≤ (n : ℝ) ^ 6 := by
    have hsub : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    have hc : ((n - 1).choose 6 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ 6 := by
      exact_mod_cast Nat.choose_le_pow (n - 1) 6
    exact hc.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hsub 6)
  have hprod := mul_le_mul h2 h6 (Nat.cast_nonneg _) (pow_nonneg h0 2)
  have hcircle : (Fintype.card (CopyCircuitLabel n 5) : ℝ) ≤ 64 * (n : ℝ) ^ 8 := by
    rw [card_copyCircuitLabel]
    norm_num
    nlinarith only [hprod]
  have ht : (Fintype.card (ThetaLabel n) : ℝ) ≤ 480 * (n : ℝ) ^ 6 := by
    rw [card_thetaLabel]
    push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_pow n 6) (by norm_num)
  change (Fintype.card (SecondLabel n ⊕ (CopyCircuitLabel n 5 ⊕ ThetaLabel n)) : ℝ) ≤ _
  simp only [Fintype.card_sum, Nat.cast_add] at hs ⊢
  nlinarith [pow_nonneg h0 8]

theorem thirdStructuredEvent_forces_rank_defect {n : ℕ}
    (M : Fin n → Fin n → Bool) (hM : thirdStructuredEvent n M) :
    (signMatrixRect M).rank + 2 ≤ n := by
  obtain ⟨⟨side, l⟩, hl⟩ := hM
  cases side
  · rcases l with l | (l | l)
    · exact secondStructuredEvent_forces_rank_defect M ⟨(false, l), hl⟩
    · exact copyCircuit_event_forces_rank_defect l M hl
    · exact theta_event_forces_rank_defect l M hl
  · rcases l with l | (l | l)
    · exact secondStructuredEvent_forces_rank_defect M ⟨(true, l), hl⟩
    · have h := copyCircuit_event_forces_rank_defect l (fun i j => M j i) hl
      change (signMatrixRect M).transpose.rank + 2 ≤ n at h
      simpa only [rank_transpose] using h
    · have h := theta_event_forces_rank_defect l (fun i j => M j i) hl
      change (signMatrixRect M).transpose.rank + 2 ≤ n at h
      simpa only [rank_transpose] using h

end

end NearFair
