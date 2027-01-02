module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Review.ExpansionTermsProof.FormsTable
public import Review.ExpansionTermsProof.PairVectors
public import Review.ExpansionSuppProof.Coefficients

@[expose] public section

/-! # The spaces behind the three largest terms

A relation space `H` on `n` labels has fair mass `h(H)`, the probability that `n` fair signs satisfy
all of its relations. For dimension `k` the number `β = 2^k h(H)` is at most one. These are all the
spaces with `β > 23/40`, and their numbers. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionTermsCounts

open Finset Module
open scoped Classical

variable {m n k : ℕ}

/-- Conditioning on the common sum `s`, for any lengths and overlap. -/
theorem joint_formula (A B : Finset (Fin m)) :
    joint A B = ∑ s ∈ Icc (-((A ∩ B).card : ℤ)) (A ∩ B).card,
      D (A ∩ B).card s * T (A.card - (A ∩ B).card) s * T (B.card - (A ∩ B).card) s := by
  exact joint_eq A B

#print axioms joint_formula

/-- The table. The overlap of two distinct supports always has an entry. -/
theorem two_forms (A B : Finset (Fin m)) (hne : A ≠ B)
    (h : (A.card, B.card) ∈ ({(3, 3), (3, 5), (5, 5)} : Finset (ℕ × ℕ))) :
    (entries A.card B.card)[(A ∩ B).card]? = some (joint A B) := by
  exact table_two A B hne h

#print axioms two_forms

/-- Two forms with three or five terms pass the cutoff only as triples with two common labels. -/
theorem two_survivors (A B : Finset (Fin m)) (hne : A ≠ B)
    (hA : A.card = 3 ∨ A.card = 5) (hB : B.card = 3 ∨ B.card = 5) :
    23/40 < joint A B ↔ A.card = 3 ∧ B.card = 3 ∧ (A ∩ B).card = 2 := by
  exact survivors_two A B hne hA hB

#print axioms two_survivors

/-! ## Relation spaces -/

/-! ### The same objects in the library -/

namespace Row

def old : Row → FiniteMath.Boundary.Expansion.Supp.Row
  | copies => .empty
  | four => .circuit 0
  | six => .circuit 1
  | pairs => .pairs 0

theorem old_rank (R : Row) : R.old.rank = R.r := by cases R <;> rfl
theorem old_size (R : Row) : R.old.size = R.s := by cases R <;> rfl
theorem old_beta (R : Row) : R.old.mass = R.beta := by
  obtain ⟨h1, h2, h3, -, -, -, h4, -⟩ := FiniteMath.Boundary.Expansion.Supp.mass_values
  cases R <;> assumption
theorem old_number (R : Row) : R.old.number = R.U := by
  obtain ⟨h1, h2, h3, -, -, -, h4, -⟩ := FiniteMath.Boundary.Expansion.Supp.number_values
  cases R <;> assumption

theorem old_injective : Function.Injective old := by
  intro R Q h
  cases R <;> cases Q <;> simp_all [old]

theorem beta_large (R : Row) : 23/40 < R.beta := by cases R <;> norm_num [beta]

/-- The other rows of the longer table have smaller mass. -/
theorem old_of_large (Q : FiniteMath.Boundary.Expansion.Supp.Row) :
    (∃ R : Row, R.old = Q) ∨ Q.mass ≤ 9/16 := by
  obtain ⟨-, -, -, h1, h2, h3, -, -⟩ := FiniteMath.Boundary.Expansion.Supp.mass_values
  cases Q with
  | empty => exact Or.inl ⟨copies, rfl⟩
  | circuit h =>
    fin_cases h
    · exact Or.inl ⟨four, rfl⟩
    · exact Or.inl ⟨six, rfl⟩
    · exact Or.inr (h1.trans_le (by norm_num))
  | apart => exact Or.inr h2.le
  | meeting => exact Or.inr h3.le
  | pairs t =>
    rcases t with _ | t
    · exact Or.inl ⟨pairs, rfl⟩
    · refine Or.inr ?_
      rw [FiniteMath.Boundary.Expansion.Supp.Row.mass]
      have h : (2 : ℝ) ^ 4 ≤ 2 ^ (t + 1 + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h' : (1 : ℝ) / 2 ^ (t + 1 + 3) ≤ 1 / 2 ^ 4 := one_div_le_one_div_of_le (by norm_num) h
      linarith

end Row

open FiniteMath.Boundary.Expansion in
theorem listed_old {K : Relations m} : K ∈ listed m k ↔
    Supp.perp K ∈ Correction.strict m k ∧ 23/40 < beta K := by
  have h : K ∈ Supp.C.listed m k ↔ Supp.perp K ∈ Correction.strict m k := Supp.C.mem_listed
  rw [← h]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, lt_trans (by norm_num) h2⟩, h2⟩
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩

open FiniteMath.Boundary.Expansion in
theorem beta_old {K : Relations m} (h : finrank ℝ K = k) : beta K = 2 ^ k * fair (Supp.perp K) := by
  subst h
  rfl

open FiniteMath.Boundary.Expansion in
theorem listed_row {K : Relations m} (hK : K ∈ listed m k) : ∃ R : Row, R.r ≤ k ∧
    classes K + k = m + R.r ∧ used K = R.s ∧ beta K = R.beta := by
  obtain ⟨h1, h2⟩ := listed_old.mp hK
  obtain ⟨Q, q1, q2, q3, q4⟩ := Supp.listed_row h1
  have hk : classes K = _ := Supp.C.classes_eq K
  have hs : used K = _ := Supp.C.used_eq K
  rw [beta_old hK.1, q4] at h2
  obtain ⟨R, rfl⟩ := (Row.old_of_large Q).resolve_right (by linarith)
  exact ⟨R, R.old_rank ▸ q1, by rw [hk, q2, R.old_rank], by rw [hs, q3, R.old_size],
    by rw [beta_old hK.1, q4, R.old_beta]⟩

theorem row_unique {R Q : Row} (h1 : R.r = Q.r) (h2 : R.s = Q.s) : R = Q :=
  Row.old_injective (FiniteMath.Boundary.Expansion.Supp.Row.ext_rank_size
    (by rw [R.old_rank, Q.old_rank, h1]) (by rw [R.old_size, Q.old_size, h2]))

open FiniteMath.Boundary.Expansion in
theorem core_old {s r : ℕ} (K : Relations s) :
    Core K ∧ K ∈ listed s r ↔ Supp.perp K ∈ Supp.cores s r ∧ 23/40 < beta K := by
  have h : Core K ↔ Supp.C.Core K := by
    refine and_congr_left fun _ => forall_congr' fun i => ?_
    simp [Supp.C.active]
  rw [Supp.mem_cores_strict, listed_old, h, Supp.C.core_iff]
  tauto

open FiniteMath.Boundary.Expansion in
theorem circuit_old (h : Fin 3) (K : Relations (2 * (h.val + 2))) :
    (∃ b : Fin (2 * (h.val + 2)) → Bool, K = Submodule.span ℝ {fun i => sign (b i)}) ↔
      Supp.perp K ∈ Supp.cores (2 * (h.val + 2)) 1 := by
  rw [← Supp.C.circuit_iff h K]
  refine exists_congr fun b => ?_
  have hb : Supp.C.circuit univ b = fun i => sign (b i) := funext fun i => ite_eq_left (mem_univ i)
  rw [hb]

open FiniteMath.Boundary.Expansion in
theorem shape_old (R : Row) (K : Relations R.s) :
    Shape R K ↔ Supp.perp K ∈ Supp.cores R.s R.r := by
  cases R with
  | copies => exact Supp.C.empty_iff K
  | four => exact circuit_old 0 K
  | six => exact circuit_old 1 K
  | pairs => exact Terms.pattern_iff K

open FiniteMath.Boundary.Expansion in
theorem shape_beta (R : Row) (K : Relations R.s) (hK : Shape R K) : beta K = R.beta := by
  have hc := (shape_old R K).mp hK
  obtain ⟨Q, h1, h2, h3⟩ := Supp.core_row hc
  have hQ : Q = R.old := Supp.Row.ext_rank_size (h2.trans R.old_rank.symm) (h1.trans R.old_size.symm)
  have hd : finrank ℝ K = R.r := (Supp.C.mem_listed.mpr ((Supp.mem_cores_strict _).mp hc).1).1
  rw [beta_old hd, h3, hQ, R.old_beta]

open FiniteMath.Boundary.Expansion in
theorem layer_old (R : Row) (K : Relations m) :
    (K ∈ listed m k ∧ classes K + k = m + R.r ∧ used K = R.s) ↔
      Supp.perp K ∈ (Correction.strict m k).filter fun V =>
        Lift.numClasses V + k = m + R.old.rank ∧ Supp.usedClasses V = R.old.size := by
  have hk : classes K = _ := Supp.C.classes_eq K
  have hs : used K = _ := Supp.C.used_eq K
  rw [mem_filter, listed_old, R.old_rank, R.old_size, ← hk, ← hs]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, ?_⟩, h2, h3⟩
    obtain ⟨Q, q1, q2, q3, q4⟩ := Supp.listed_row h1
    have hQ : Q = R.old := by
      refine Supp.row_unique (V := Supp.perp K) (d := k) (m := m) q2 q3 ?_ ?_
      · rw [← hk, h2, R.old_rank]
      · rw [← hs, h3, R.old_size]
    have hd : finrank ℝ K = k := (Supp.C.mem_listed.mpr h1).1
    rw [beta_old hd, q4, hQ, R.old_beta]
    exact R.beta_large

/-- The table of cores. Each row consists exactly of the named spaces. There are `U` of them on a
set of `s` labels, and all have the stated `β`. -/
theorem table (R : Row) :
    {H : Relations R.s | Core H ∧ H ∈ listed R.s R.r} = {H | Shape R H} ∧
    {H : Relations R.s | Shape R H}.ncard = R.U ∧
    ∀ H, Shape R H → beta H = R.beta := by
  have hset : {H : Relations R.s | Core H ∧ H ∈ listed R.s R.r} = {H | Shape R H} := by
    ext K
    change Core K ∧ K ∈ listed R.s R.r ↔ Shape R K
    rw [core_old, ← shape_old]
    exact ⟨And.left, fun h => ⟨h, (shape_beta R K h).symm ▸ R.beta_large⟩⟩
  refine ⟨hset, ?_, shape_beta R⟩
  have h : {H : Relations R.s | Shape R H} =
      {H | FiniteMath.Boundary.Expansion.Supp.perp H ∈
        FiniteMath.Boundary.Expansion.Supp.cores R.s R.r} := Set.ext (shape_old R)
  rw [h, FiniteMath.Boundary.Expansion.Supp.C.ncard_perp, ← R.old_number,
    ← FiniteMath.Boundary.Expansion.Supp.card_cores, R.old_size, R.old_rank]

#print axioms table

/-- The list is complete, on any number of labels and in any dimension. -/
theorem complete (H : Relations m) (hc : Core H) (hb : 23/40 < beta H) :
    ∃! R : Row, R.s = m ∧ R.r = finrank ℝ H := by
  obtain ⟨h1, -⟩ := (core_old (r := finrank ℝ H) H).mp ⟨hc, rfl, hb⟩
  obtain ⟨Q, q1, q2, q3⟩ := FiniteMath.Boundary.Expansion.Supp.core_row h1
  rw [beta_old rfl, q3] at hb
  obtain ⟨R, rfl⟩ := (Row.old_of_large Q).resolve_right (by linarith)
  rw [R.old_size] at q1
  rw [R.old_rank] at q2
  exact ⟨R, ⟨q1, q2⟩, fun P hP => row_unique (hP.2.trans q2.symm) (hP.1.trans q1.symm)⟩

#print axioms complete

/-- In the last row every relation involves at least four labels. -/
theorem pairs_support (H : Relations 6) (hH : Shape .pairs H) (w : Fin 6 → ℝ) (hw : w ∈ H)
    (h0 : w ≠ 0) : 4 ≤ (univ.filter fun i => w i ≠ 0).card := by
  obtain ⟨σ, b, h⟩ := hH
  exact FiniteMath.Boundary.Expansion.Terms.pattern_support h hw h0

#print axioms pairs_support

/-- No relation space at all has `β` between the values of the table and `9/16`. -/
theorem gap (H : Relations m) :
    beta H = 1 ∨ beta H = 3/4 ∨ beta H = 5/8 ∨ beta H ≤ 9/16 := by
  by_cases hb : 1/2 < beta H
  · have h1 := FiniteMath.Boundary.Expansion.Supp.C.mem_listed.mp
      (show H ∈ FiniteMath.Boundary.Expansion.Supp.C.listed m (finrank ℝ H) from ⟨rfl, hb⟩)
    obtain ⟨Q, -, -, -, q4⟩ := FiniteMath.Boundary.Expansion.Supp.listed_row h1
    rw [beta_old rfl, q4]
    rcases Row.old_of_large Q with ⟨R, rfl⟩ | h
    · rw [R.old_beta]
      cases R <;> simp [Row.beta]
    · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inr (by linarith)))

#print axioms gap

/-! ## The number of spaces -/

/-- A listed space has the numbers `b = m - k + r` and `s` of exactly one row, and its `β`. -/
theorem rows (H : Relations m) (hH : H ∈ listed m k) :
    ∃! R : Row, R.r ≤ k ∧ classes H + k = m + R.r ∧ used H = R.s ∧ beta H = R.beta := by
  obtain ⟨R, h1, h2, h3, h4⟩ := listed_row hH
  refine ⟨R, ⟨h1, h2, h3, h4⟩, fun Q hQ => row_unique ?_ (hQ.2.2.1.symm.trans h3)⟩
  have := hQ.2.1
  omega

#print axioms rows

/-- The number of spaces in a row, on one side of an `n × n` matrix. -/
theorem counts (hk : k ≤ n) (R : Row) (hR : R.r ≤ k) :
    {H ∈ listed n k | classes H + k = n + R.r ∧ used H = R.s}.ncard =
      let b := n - k + R.r
      Nat.stirlingSecond n b * 2 ^ (k - R.r) * b.choose R.s * R.U := by
  have h : {H ∈ listed n k | classes H + k = n + R.r ∧ used H = R.s} =
      {H | FiniteMath.Boundary.Expansion.Supp.perp H ∈
        (FiniteMath.Boundary.Expansion.Correction.strict n k).filter fun V =>
          FiniteMath.Boundary.Expansion.Lift.numClasses V + k = n + R.old.rank ∧
            FiniteMath.Boundary.Expansion.Supp.usedClasses V = R.old.size} :=
    Set.ext (layer_old R)
  rw [h, FiniteMath.Boundary.Expansion.Supp.C.ncard_perp,
    FiniteMath.Boundary.Expansion.Supp.card_row R.old (R.old_rank.symm ▸ hR) hk,
    R.old_rank, R.old_size, R.old_number]

#print axioms counts

open FiniteMath.Boundary.Expansion in
/-- A sum over the listed spaces is a sum over the four rows. -/
theorem sum_listed (hk : 2 ≤ k) (hn : k ≤ n) (e : ℕ) : ∑ᶠ K ∈ listed n k, mass K ^ e =
    ∑ R ∈ ({.copies, .four, .six, .pairs} : Finset Row),
      (Nat.stirlingSecond n (n - k + R.r) * 2 ^ (k - R.r) * (n - k + R.r).choose R.s * R.U : ℕ) *
        (R.beta / 2 ^ k) ^ e := by
  let A := ((Correction.strict n k).filter fun V => 23/40 < 2 ^ k * fair V).image
    (Supp.perp : FiniteMath.Boundary.Core.Space n → Relations n)
  have hA : listed n k = (A : Set (Relations n)) := by
    ext K
    rw [mem_coe, mem_image]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := listed_old.mp h
      exact ⟨_, mem_filter.mpr ⟨h1, beta_old h.1 ▸ h2⟩, Supp.perp_perp K⟩
    · rintro ⟨V, h, rfl⟩
      obtain ⟨h1, h2⟩ := mem_filter.mp h
      have h3 : Supp.perp (Supp.perp V) ∈ Correction.strict n k := by rwa [Supp.perp_perp]
      refine listed_old.mpr ⟨h3, ?_⟩
      rw [beta_old (Supp.C.mem_listed.mpr h3).1, Supp.perp_perp]
      exact h2
  let g : ℝ → ℝ := fun x => if 23/40 < 2 ^ k * x then x ^ e else 0
  have h1 : ∑ᶠ K ∈ listed n k, mass K ^ e = ∑ V ∈ Correction.strict n k, g (fair V) := by
    rw [hA, finsum_mem_coe_finset, sum_image Supp.perp_injective.injOn, sum_filter]
    refine sum_congr rfl fun V _ => ?_
    have hm : mass (Supp.perp V) = fair V := by
      change fair (Supp.perp (Supp.perp V)) = fair V
      rw [Supp.perp_perp]
    rw [hm]
  have hz (Q : Supp.Row) : (2 : ℝ) ^ k * (Q.mass / 2 ^ k) = Q.mass :=
    mul_div_cancel₀ _ (by positivity)
  rw [h1, Supp.sum_rows hn g]
  have hsub : ({.copies, .four, .six, .pairs} : Finset Row).image Row.old ⊆ Supp.rows k := by
    intro Q hQ
    obtain ⟨R, -, rfl⟩ := mem_image.mp hQ
    rw [Supp.mem_rows, R.old_rank]
    exact (by cases R <;> decide : R.r ≤ 2).trans hk
  rw [← sum_subset hsub fun Q _ hQ => ?_, sum_image Row.old_injective.injOn]
  · refine sum_congr rfl fun R _ => ?_
    rw [R.old_rank, R.old_size, R.old_number, R.old_beta]
    simp only [g]
    rw [ite_eq_left]
    rw [← R.old_beta, hz, R.old_beta]
    exact R.beta_large
  · have hs : Q.mass ≤ 9/16 := (Row.old_of_large Q).resolve_left fun ⟨R, hR⟩ =>
      hQ (mem_image.mpr ⟨R, by cases R <;> simp, hR⟩)
    simp only [g]
    rw [ite_eq_right, mul_zero]
    rw [hz]
    linarith

/-- Summed over both sides, the listed spaces give exactly the three terms of Theorem 1. -/
theorem three_terms (hk : 2 ≤ k) (hn : k ≤ n) :
    2 * ∑ᶠ K ∈ listed n k, mass K ^ n =
      let a : ℝ := (1/2) ^ k
      F k n * a ^ n + G k n * (3/4 * a) ^ n + H k n * (5/8 * a) ^ n := by
  have h1 : n - (k - 1) = n - k + 1 := by omega
  have h2 : n - (k - 2) = n - k + 2 := by omega
  have hp (x : ℝ) : x / 2 ^ k = x * (1/2) ^ k := by rw [one_div_pow, mul_one_div]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [sum_listed hk hn, sum_insert (by simp), sum_insert (by simp), sum_insert (by simp),
    sum_singleton, F, G, H, N, N, N, ite_eq_left hn, ite_eq_left (by omega : j + 2 - 1 ≤ n),
    ite_eq_left (by omega : j + 2 - 2 ≤ n), h1, h2]
  simp only [Row.r, Row.s, Row.U, Row.beta, add_zero, Nat.choose_zero_right, Nat.sub_zero,
    show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega, hp]
  push_cast
  ring

#print axioms three_terms

end FiniteMath.Verification.ExpansionTermsCounts
end
