module

public import Review.ExpansionLinkProof.MatchingShape
public import Review.ExpansionProof.LinkSplitPlace

@[expose] public section

/-! # Exact counts by support, and the polynomial of the full count -/

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkMatching

open Finset Module
open scoped Classical
open FiniteMath.Boundary FiniteMath.Boundary.Expansion

variable {m k : ℕ}

theorem ncard_support (m k s : ℕ) :
    {V : Space m | Maximal k V ∧ support V = s}.ncard = m.choose s * Partition.aCoeff k s := by
  have h : {V : Space m | Maximal k V ∧ support V = s} =
      ↑((Partition.family m k).filter fun V => (active V).card = s) := by
    ext V
    rw [Set.mem_ofPred_eq, maximal_iff, mem_coe, mem_filter]
    rfl
  rw [h, Set.ncard_coe_finset, Links.card_family_support]

theorem matching_set (m k : ℕ) :
    {V : Space m | Matching k V} = {V : Space m | Maximal k V ∧ support V = 2*k} := by
  ext V
  exact ⟨fun h => ⟨h.1, (matching_iff h.1).mpr h⟩, fun h => (matching_iff h.1).mp h.2⟩

theorem triple_set (m : ℕ) (hk : 2 ≤ k) :
    {V : Space m | TripleAndPairs k V} = {V : Space m | Maximal k V ∧ support V = 2*k-1} := by
  ext V
  exact ⟨fun h => ⟨h.1, (triple_iff hk h.1).mpr h⟩, fun h => (triple_iff hk h.1).mp h.2⟩

theorem matching_ncard (m k : ℕ) :
    {V : Space m | Matching k V}.ncard * k.factorial = m.descFactorial (2*k) := by
  rw [matching_set, ncard_support, ← Links.card_family_support, Links.card_max_support]

theorem triple_ncard (m : ℕ) (hk : 2 ≤ k) :
    {V : Space m | TripleAndPairs k V}.ncard * (3 * (k-2).factorial) =
      2 * m.descFactorial (2*k-1) := by
  rw [triple_set m hk, ncard_support, Nat.descFactorial_eq_factorial_mul_choose, mul_assoc,
    mul_comm (Partition.aCoeff k (2*k-1)), Links.aCoeff_next hk]
  ring

theorem six_choose (m r : ℕ) :
    6 * m.choose 3 * (m-3).descFactorial r = m.descFactorial (r+3) := by
  have h : m.descFactorial 3 = 6 * m.choose 3 := Nat.descFactorial_eq_factorial_mul_choose m 3
  rw [← h, mul_comm]
  simpa using Nat.descFactorial_mul_descFactorial (n := m) (k := 3) (m := r+3) (by omega)

theorem triple_product (m : ℕ) (hk : 2 ≤ k) :
    {V : Space m | TripleAndPairs k V}.ncard * (k-2).factorial =
      4 * m.choose 3 * (m-3).descFactorial (2*k-4) := by
  have h := triple_ncard m hk
  have h' := six_choose m (2*k-4)
  rw [show 2*k-4+3 = 2*k-1 by omega] at h'
  rw [← h'] at h
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
  linarith

theorem triple_pos (m : ℕ) (hk : 2 ≤ k) :
    0 < {V : Space m | TripleAndPairs k V}.ncard ↔ 2*k-1 ≤ m := by
  have h := triple_ncard m hk
  have hf : 0 < 3 * (k-2).factorial := by positivity
  rw [← Nat.descFactorial_pos (n := m) (k := 2*k-1)]
  constructor
  · intro hp
    have := Nat.mul_pos hp hf
    omega
  · intro hp
    by_contra! h0
    rw [Nat.le_zero.mp h0] at h
    omega

theorem further (k : ℕ) (hm : 1 ≤ m) :
    {V : Space m | Maximal k V ∧ ¬ Matching k V ∧ ¬ TripleAndPairs k V}.ncard ≤
      (∑ s ∈ range (2*k-1), Partition.aCoeff k s) * m^(2*k-2) := by
  let F := (Partition.family m k).filter fun V => (active V).card ∈ range (2*k-1)
  have hsub : {V : Space m | Maximal k V ∧ ¬ Matching k V ∧ ¬ TripleAndPairs k V} ⊆ ↑F := by
    rintro V ⟨hV, h1, h2⟩
    refine mem_filter.mpr ⟨maximal_iff.mp hV, mem_range.mpr ?_⟩
    have hle := support_le hV
    rw [← matching_iff hV] at h1
    change support V < _
    by_cases hk : 2 ≤ k
    · rw [← triple_iff hk hV] at h2
      omega
    · have hz := Links.support_sum_zero (by omega : k ≤ 1) m
      have hr : support V ∈ range (2*k) := mem_range.mpr (by omega)
      have h0 := (sum_eq_zero_iff.mp hz) _ hr
      rw [← ncard_support] at h0
      have hf : {V : Space m | Maximal k V}.Finite :=
        (Partition.family m k).finite_toSet.subset fun W hW => maximal_iff.mp hW
      have hs : {W : Space m | Maximal k W ∧ support W = support V}.Finite :=
        hf.subset fun W hW => And.left hW
      have hmem := (Set.ncard_eq_zero hs).mp h0
      have hin : V ∈ {W : Space m | Maximal k W ∧ support W = support V} := ⟨hV, rfl⟩
      rw [hmem] at hin
      exact hin.elim
  have hF : F.card = ∑ s ∈ range (2*k-1), m.choose s * Partition.aCoeff k s := by
    have hmap : ∀ V ∈ F, (active V).card ∈ range (2*k-1) := fun V hV => (mem_filter.mp hV).2
    rw [card_eq_sum_card_fiberwise hmap]
    refine sum_congr rfl fun s hs => ?_
    rw [← Links.card_family_support, filter_filter]
    congr 1
    refine filter_congr fun V _ => ⟨And.right, fun h => ⟨h ▸ hs, h⟩⟩
  refine (Set.ncard_le_ncard hsub F.finite_toSet).trans ?_
  rw [Set.ncard_coe_finset, hF, sum_mul]
  refine sum_le_sum fun s hs => ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ ((Nat.choose_le_pow m s).trans
    (Nat.pow_le_pow_right hm (by have := mem_range.mp hs; omega)))

theorem two_triples (m : ℕ) : {V : Space m | TripleAndPairs 2 V}.ncard = 4 * m.choose 3 := by
  simpa using triple_product m (le_refl 2)

theorem two_matchings (m : ℕ) : {V : Space m | Matching 2 V}.ncard = 12 * m.choose 4 := by
  have h := matching_ncard m 2
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  norm_num [Nat.factorial] at h
  omega

theorem two_split {V : Space m} (hV : Maximal 2 V) : TripleAndPairs 2 V ↔ ¬ Matching 2 V := by
  rw [← matching_iff hV, ← triple_iff le_rfl hV]
  have h := Links.family_two_support (maximal_iff.mp hV)
  change support V = 3 ∨ support V = 4 at h
  omega

theorem two_total (m : ℕ) :
    {V : Space m | Maximal 2 V}.ncard = 4 * m.choose 3 + 12 * m.choose 4 := by
  have hf : {V : Space m | Maximal 2 V}.Finite :=
    (Partition.family m 2).finite_toSet.subset fun W hW => maximal_iff.mp hW
  have h : {V : Space m | Maximal 2 V} =
      {V : Space m | TripleAndPairs 2 V} ∪ {V : Space m | Matching 2 V} := by
    ext V
    constructor
    · intro hV
      by_cases hM : Matching 2 V
      · exact Or.inr hM
      · exact Or.inl ((two_split hV).mpr hM)
    · rintro (h | h) <;> exact h.1
  have hd : Disjoint {V : Space m | TripleAndPairs 2 V} {V : Space m | Matching 2 V} :=
    Set.disjoint_left.mpr fun V h h' => (two_split h.1).mp h h'
  rw [h, Set.ncard_union_eq hd (hf.subset fun V hV => hV.1) (hf.subset fun V hV => hV.1),
    two_triples, two_matchings]

theorem two_share (hm : 3 ≤ m) :
    ({V : Space m | TripleAndPairs 2 V}.ncard : ℝ) / {V : Space m | Maximal 2 V}.ncard =
      4 / (3*m - 5) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h : (n+3).choose 4 * 4 = (n+3).choose 3 * n := by
    simpa using Nat.choose_succ_right_eq (n+3) 3
  have h' : ((n+3).choose 4 : ℝ) * 4 = (n+3).choose 3 * n := by exact_mod_cast h
  have hp : (0:ℝ) < (n+3).choose 3 := by exact_mod_cast Nat.choose_pos (by omega)
  have hn : (0:ℝ) ≤ n := by positivity
  rw [two_total, two_triples]
  push_cast
  rw [div_eq_div_iff (by positivity) (by nlinarith)]
  linear_combination (-12 : ℝ) * h'

end FiniteMath.Verification.ExpansionLinkMatching
end
