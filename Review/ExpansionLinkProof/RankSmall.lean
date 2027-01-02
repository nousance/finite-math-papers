module

public import Review.ExpansionLinkProof.RankTotals
public import Review.ExpansionLinkProof.Blocks
public import Review.ExpansionProof.LinkMotifRows

@[expose] public section

/-! # Witnesses at the smallest ranks and the four-by-four count -/

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkRank

open Finset Module
open scoped Classical Matrix
open FiniteMath.Boundary FiniteMath.Boundary.Expansion FiniteMath.Boundary.Links

variable {m n d : ℕ}

theorem board_transpose (x : Fin m → Fin n → Bool) : (board x)ᵀ = board fun j i => x i j := rfl

theorem types_le (hn : 0 < n) (x : Fin m → Fin n → Bool) (hr : (board x).rank = d) :
    2 * types (board x) ≤ 2^d := by
  rw [types_eq]
  refine (Fiber.twice_classes_le x hn).trans ((Core.card_le _).trans ?_)
  rw [show finrank ℝ (Submodule.span ℝ (Set.range (signMatrix x).row)) = d from
    (Matrix.finrank_span_range_row _).trans hr]

theorem low_witness (hd : 1 ≤ d) (h2 : d ≤ 2) (x : Fin m → Fin n → Bool)
    (hr : (board x).rank = d) : Witness (m-d) (board x) := by
  have hm : d ≤ m := hr ▸ Matrix.rank_le_height _
  have hn : d ≤ n := hr ▸ Matrix.rank_le_width _
  refine (witness_types (Nat.add_sub_of_le hm) hr).mpr ?_
  have h := types_le (by omega) x hr
  have h' := Fiber.rank_le_types (board x)
  rw [← types_eq, hr] at h'
  interval_cases d <;> norm_num at h <;> omega

theorem low_either (h3 : d ≤ 3) (x : Fin m → Fin n → Bool) (hr : (board x).rank = d) :
    Witness (m-d) (board x) ∨ Witness (n-d) (board x)ᵀ := by
  have hm : d ≤ m := hr ▸ Matrix.rank_le_height _
  have hn : d ≤ n := hr ▸ Matrix.rank_le_width _
  rw [witness_iff, witness_iff]
  exact Fiber.low_cover (Nat.add_sub_of_le hm) (Nat.add_sub_of_le hn) h3 x hr

/-- At rank one all four rows agree up to sign, so three of them do. -/
theorem one_witness (x : Fin 4 → Fin 4 → Bool) (hr : (board x).rank = 1) :
    Witness 2 (board x) := by
  obtain ⟨V, hV, hf⟩ := low_witness le_rfl (by decide) x hr
  obtain ⟨t, C, ht, rfl⟩ := Partition.mem_family.mp (maximal_iff.mp hV)
  have ht1 : t = 1 := by omega
  subst t
  have ha (i j : Fin 4) : Links.agree (board x) i j := by
    rcases (ExpansionLinkSupport.same_block C i j).mpr (Subsingleton.elim _ _) with h | h
    · exact Or.inl fun l => h _ (hf l)
    · exact Or.inr fun l => h _ (hf l)
  obtain ⟨W, hW, h⟩ := (triple_rows_iff (board x)).mpr
    ⟨Fin.castLEEmb (by decide : 3 ≤ 4), ha _ _, ha _ _⟩
  exact ⟨W, maximal_iff.mpr (mem_filter.mp hW).1, h⟩

theorem four_witness (x : Fin 4 → Fin 4 → Bool) (h : (board x).rank + 2 ≤ 4) :
    Witness 2 (board x) := by
  have hp := rank_pos (by decide) (by decide) x
  have hc : (board x).rank = 1 ∨ (board x).rank = 2 := by omega
  rcases hc with hr | hr
  · exact one_witness x hr
  · exact low_witness (by decide) le_rfl x hr

theorem low_split (hm : 0 < m) (hn : 0 < n) :
    (univ.filter fun x : Fin m → Fin n → Bool => (board x).rank + 2 ≤ 4).card =
      ranked m n 1 + ranked m n 2 := by
  simp only [ranked, count, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hp := rank_pos hm hn x
  simp only [and_true]
  split_ifs <;> omega

theorem four_low : (univ.filter fun x : Fin 4 → Fin 4 → Bool => (board x).rank + 2 ≤ 4).card =
    6400 := by
  rw [low_split (by decide) (by decide), t441, t442]

variable {k : ℕ}

theorem fits_rows (x : Fin n → Fin m → Bool) (V : Space m) :
    Fits V (board x)ᵀ ↔ ∀ j, ExpansionLinkSupport.signs (x j) ∈ V := Iff.rfl

theorem fits_card (n : ℕ) {V : Space m} (hV : Maximal k V) :
    (univ.filter fun x : Fin n → Fin m → Bool => Fits V (board x)ᵀ).card = 2^((m-k)*n) := by
  have h : (univ.filter fun x : Fin n → Fin m → Bool => Fits V (board x)ᵀ) =
      Fintype.piFinset fun _ : Fin n => ExpansionLinkSupport.accepted V := by
    ext x
    simp [ExpansionLinkSupport.accepted, fits_rows]
  rw [h, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
    show (ExpansionLinkSupport.accepted V).card = 2^(m-k) from hV.2, pow_mul]

theorem fits_card' (n : ℕ) {V : Space m} (hV : Maximal k V) :
    (univ.filter fun x : Fin m → Fin n → Bool => Fits V (board x)).card = 2^((m-k)*n) := by
  rw [← fits_card n hV]
  refine card_equiv (Equiv.piComm fun _ _ => Bool) fun x => ?_
  simp only [mem_filter, mem_univ, true_and]
  rfl

/-- Exchange the order of counting arrays and spaces. -/
theorem occurrences_eq (F : Finset (Space m)) (P : Space m → Prop) (hP : ∀ V, P V ↔ V ∈ F)
    (hF : ∀ V ∈ F, Maximal k V) :
    occurrences P = 2 * (F.card * 2^((m-k)*m)) := by
  have hn (A : Board m m) : {V | P V ∧ Fits V A}.ncard = ∑ V ∈ F, if Fits V A then 1 else 0 := by
    rw [← card_filter, ← Set.ncard_coe_finset]
    congr 1
    ext V
    simp [hP]
  unfold occurrences
  simp only [hn, sum_add_distrib]
  rw [sum_comm, sum_comm (s := univ) (t := F) (f := fun x V => if Fits V (board x)ᵀ then 1 else 0)]
  simp only [← card_filter]
  rw [sum_congr rfl fun V hV => fits_card' m (hF V hV), sum_congr rfl fun V hV => fits_card m (hF V hV),
    sum_const, smul_eq_mul, two_mul]

theorem support_card (s : ℕ) :
    ∀ V : Space m, (Maximal 2 V ∧ (univ.filter fun i => Pi.single i (1:ℝ) ∉ V).card = s) ↔
      V ∈ (Partition.family m 2).filter fun V => (active V).card = s := by
  intro V
  rw [mem_filter, maximal_iff]
  rfl

theorem triples_four : occurrences (m := 4) Triple = 8192 := by
  rw [occurrences_eq _ Triple (support_card 3) fun V hV => maximal_iff.mpr (mem_filter.mp hV).1,
    card_family_support]
  have h : 3 * (2-2).factorial * Partition.aCoeff 2 3 = 2 * Nat.factorial 3 := aCoeff_next le_rfl
  norm_num [Nat.factorial] at h
  have h' : Partition.aCoeff 2 3 = 4 := by omega
  rw [h']
  decide

theorem pairs_four : occurrences (m := 4) TwoPairs = 6144 := by
  rw [occurrences_eq _ TwoPairs (support_card 4) fun V hV => maximal_iff.mpr (mem_filter.mp hV).1,
    card_family_support]
  have h : Nat.factorial 2 * Partition.aCoeff 2 4 = Nat.factorial 4 := Partition.aCoeff_top 2
  norm_num [Nat.factorial] at h
  have h' : Partition.aCoeff 2 4 = 12 := by omega
  rw [h']
  decide

end FiniteMath.Verification.ExpansionLinkRank
end
