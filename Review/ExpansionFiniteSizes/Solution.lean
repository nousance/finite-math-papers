module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Span.Defs
public import Review.ExpansionSecondProof.ExtraText
public import Review.ExpansionSecondProof.MeanMain

@[expose] public section

/-!
# Lower bounds at every size

The inequalities of "Checks at a fixed size" in The second term in the singularity probability of
a random sign matrix, and the expected numbers used there as references. The entries are
independent with values 0, +1 and −1 of masses ρ, (1−ρ)(1/2+δ) and (1−ρ)(1/2−δ). Fair signs are
ρ = δ = 0. There is no condition on the size.
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionFiniteSizes

open Finset
open scoped Classical

variable {n r : ℕ}

/-! ## Counts -/

/-- A signed set of k rows up to simultaneous reversal. The set of rows is p.1 and p.2 is the
set of those with a minus sign. The first row has a plus sign. -/
def Pattern (k : ℕ) (p : Finset (Fin r) × Finset (Fin r)) : Prop :=
  p.1.card = k ∧ p.2 ⊆ p.1 ∧ ∀ i ∈ p.2, ∃ j ∈ p.1, j < i

/-- The signed sum of the rows. -/
def signedSum (A : Fin r → Fin n → ℤ) (p : Finset (Fin r) × Finset (Fin r)) (j : Fin n) : ℤ :=
  ∑ i ∈ p.1, (if i ∈ p.2 then -1 else 1) * A i j

/-- The number of signed sets of k rows with sum zero. -/
def relations (k : ℕ) (A : Fin r → Fin n → ℤ) : ℕ :=
  (univ.filter fun p => Pattern k p ∧ ∀ j, signedSum A p j = 0).card

/-- The number N_k of prescriptions on either side of a square. -/
def prescriptions (k : ℕ) (A : Fin n → Fin n → ℤ) : ℕ :=
  relations k A + relations k fun i j => A j i

/-- The number of successful signed triples. -/
def triples (A : Fin r → Fin n → ℤ) : ℕ :=
  (univ.filter fun p => Pattern 3 p ∧ ∀ j, signedSum A p j = 1 ∨ signedSum A p j = -1).card

/-- The number of successful triples with a row that the sum copies up to sign. -/
def copies (A : Fin r → Fin n → ℤ) : ℕ :=
  (univ.filter fun q : (Finset (Fin r) × Finset (Fin r)) × Fin r =>
    (Pattern 3 q.1 ∧ ∀ j, signedSum A q.1 j = 1 ∨ signedSum A q.1 j = -1) ∧
      (signedSum A q.1 = A q.2 ∨ signedSum A q.1 = -A q.2)).card

/-- The rank over the real numbers. -/
def realRank (A : Fin n → Fin n → ℤ) : ℕ :=
  (Matrix.of fun i j => (A i j : ℝ) : Matrix (Fin n) (Fin n) ℝ).rank

/-- An extra vertex: a sign vector in the real span of the rows that differs from every row and
its negative. -/
def Extra (A : Fin r → Fin n → ℤ) (v : Fin n → ℤ) : Prop :=
  (∀ j, v j = 1 ∨ v j = -1) ∧
    (fun j => (v j : ℝ)) ∈ Submodule.span ℝ (Set.range fun i j => (A i j : ℝ)) ∧
    ∀ i, v ≠ A i ∧ v ≠ -A i

/-! ## Independent entries -/

/-- The values of the three letters. -/
def letter : Fin 3 → ℤ := ![0, 1, -1]

/-- The masses of the three letters. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

/-- The probability of an event for r independent rows of length n. -/
def probability (r n : ℕ) (ρ δ : ℝ) (E : (Fin r → Fin n → ℤ) → Prop) : ℝ :=
  ∑ X : Fin r → Fin n → Fin 3, if E (fun i j => letter (X i j)) then
    ∏ i, ∏ j, entry ρ δ (X i j) else 0

/-- The mean of a function of r independent rows of length n. -/
def mean (r n : ℕ) (ρ δ : ℝ) (f : (Fin r → Fin n → ℤ) → ℝ) : ℝ :=
  ∑ X : Fin r → Fin n → Fin 3, f (fun i j => letter (X i j)) * ∏ i, ∏ j, entry ρ δ (X i j)

/-- The probability that a signed sum of k independent copies, j of them with a minus sign,
vanishes. This is p_j for k = 2 and w_j for k = 4. -/
def vanish (ρ δ : ℝ) (k j : ℕ) : ℝ :=
  ∑ x : Fin k → Fin 3, if ∑ i : Fin k, (if (i : ℕ) < j then -1 else 1) * letter (x i) = 0 then
    ∏ i, entry ρ δ (x i) else 0

/-- The probability t_j that a signed sum of three independent copies, j of them with a minus
sign, is 1 or −1. -/
def success (ρ δ : ℝ) (j : ℕ) : ℝ :=
  ∑ x : Fin 3 → Fin 3, if |∑ i : Fin 3, (if (i : ℕ) < j then -1 else 1) * letter (x i)| = 1 then
    ∏ i, entry ρ δ (x i) else 0

open Function
open FiniteMath.SecondTerm (law3 entry3 letter3 rows Law Lab Q lv Rel Suc flip3 dot3 comb rk tail)
open FiniteMath.Verification.ExpansionSwitch (mass weight)

/-- The law of the rows. -/
def law (r n : ℕ) (ρ δ : ℝ) : (Fin r → Fin n → Fin 3) → ℝ :=
  weight fun _ : Fin r => weight fun _ : Fin n => entry3 ρ δ

theorem law_law {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (r n : ℕ) : Law (law r n ρ δ) :=
  Law.weight fun _ => Law.weight fun _ => law3 hρ hρ' hδ

theorem probability_eq (r n : ℕ) (ρ δ : ℝ) (E : (Fin r → Fin n → ℤ) → Prop) :
    probability r n ρ δ E = mass (law r n ρ δ) fun X => E (rows X) := rfl

theorem mean_eq (r n : ℕ) (ρ δ : ℝ) (f : (Fin r → Fin n → ℤ) → ℝ) :
    mean r n ρ δ f = FiniteMath.SecondTerm.mean (law r n ρ δ) fun X => f (rows X) :=
  sum_congr rfl fun X _ => by rw [mul_comm]; rfl

theorem vanish_eq (ρ δ : ℝ) (k j : ℕ) : vanish ρ δ k j = FiniteMath.SecondTerm.vk ρ δ k j :=
  FiniteMath.SecondTerm.sum_ite_eq_mass (weight fun _ : Fin k => entry3 ρ δ)
    fun x => ∑ i : Fin k, (if (i : ℕ) < j then -1 else 1) * letter (x i) = 0

theorem success_eq (ρ δ : ℝ) (j : ℕ) : success ρ δ j = FiniteMath.SecondTerm.tk ρ δ j :=
  FiniteMath.SecondTerm.sum_ite_eq_mass (weight fun _ : Fin 3 => entry3 ρ δ)
    fun x => |∑ i : Fin 3, (if (i : ℕ) < j then -1 else 1) * letter (x i)| = 1

theorem pattern_iff {k : ℕ} (q : Lab r) : Pattern k (q.1, q.2) ↔ q ∈ Q r k := by
  rw [FiniteMath.SecondTerm.mem_Q]
  unfold Pattern tail
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h₁, h₂⟩ i hi
    exact mem_filter.mpr ⟨h₁ hi, h₂ i hi⟩
  · intro h
    exact ⟨h.trans (filter_subset _ _), fun i hi => (mem_filter.mp (h hi)).2⟩

theorem signedSum_eq (X : Fin r → Fin n → Fin 3) (q : Lab r) (j : Fin n) :
    signedSum (rows X) (q.1, q.2) j = comb (lv q) X j := by
  unfold signedSum comb dot3
  rw [← sum_subset (subset_univ q.1) fun i _ hi => by
    rw [FiniteMath.SecondTerm.lv_zero hi, zero_mul]]
  refine sum_congr rfl fun i hi => ?_
  simp only [lv, FiniteMath.SecondTerm.sv]
  rw [ite_eq_left hi]; rfl

/-- Counting pairs of sets as labels. -/
theorem card_labels (E : Finset (Fin r) × Finset (Fin r) → Prop) [DecidablePred E]
    (K : Finset (Lab r))
    (h : ∀ q : Lab r, E (q.1, q.2) ↔ q ∈ K) : (univ.filter E).card = K.card := by
  symm
  refine card_bij (fun q _ => (q.1, q.2)) (fun q hq => mem_filter.mpr ⟨mem_univ _, (h q).mpr hq⟩)
    (fun q _ q' _ hqq => ?_) fun p hp => ⟨⟨p.1, p.2⟩, (h ⟨p.1, p.2⟩).mp (mem_filter.mp hp).2, rfl⟩
  obtain ⟨S, T⟩ := q
  obtain ⟨S', T'⟩ := q'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqq
  rfl

theorem relations_eq (k : ℕ) (X : Fin r → Fin n → Fin 3) :
    relations k (rows X) = ((Q r k).filter fun q => Rel (flip3 X) (lv q)).card := by
  unfold relations
  refine card_labels _ _ fun q => ?_
  rw [mem_filter, pattern_iff]
  simp only [signedSum_eq]
  rfl

theorem relations_eq' (k : ℕ) (X : Fin r → Fin n → Fin 3) :
    relations k (fun i j => rows X j i) = ((Q n k).filter fun q => Rel X (lv q)).card :=
  relations_eq k (flip3 X)

theorem triples_eq (X : Fin r → Fin n → Fin 3) :
    triples (rows X) = ((Q r 3).filter fun q => Suc (lv q) X).card := by
  unfold triples
  refine card_labels _ _ fun q => ?_
  rw [mem_filter, pattern_iff]
  simp only [signedSum_eq]
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  exact (abs_eq (by norm_num)).symm

theorem mean_card {Ω κ : Type} [Fintype Ω] (p : Ω → ℝ) (s : Finset κ) (E : κ → Ω → Prop) :
    FiniteMath.SecondTerm.mean p (fun x => ((s.filter fun k => E k x).card : ℝ)) =
      ∑ k ∈ s, mass p (E k) := by
  have h (x : Ω) : ((s.filter fun k => E k x).card : ℝ) = ∑ k ∈ s, if E k x then (1:ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  simp only [h]
  rw [FiniteMath.SecondTerm.mean_sum]
  exact sum_congr rfl fun k _ => by rw [FiniteMath.SecondTerm.mean_ite, one_mul]

theorem mean_prescriptions (n k : ℕ) (ρ δ : ℝ) : mean n n ρ δ (fun A => prescriptions k A) =
    2 * ∑ q ∈ Q n k, mass (law n n ρ δ) (fun M => Rel M (lv q)) := by
  rw [mean_eq]
  unfold prescriptions
  simp only [Nat.cast_add]
  rw [FiniteMath.SecondTerm.mean_add]
  simp only [relations_eq, relations_eq']
  rw [mean_card, mean_card, two_mul]
  congr 1
  exact sum_congr rfl fun q _ =>
    FiniteMath.SecondTerm.mass_flip3 (m := n) (n := n) (entry3 ρ δ) fun M => Rel M (lv q)

theorem choose_two_ge (a : ℕ) : (a:ℝ) - a.choose 2 ≤ 1 := by
  rw [Nat.cast_choose_two]
  rcases Nat.lt_or_ge a 2 with h | h
  · interval_cases a <;> norm_num
  · have : (2:ℝ) ≤ a := by exact_mod_cast h
    nlinarith

theorem mean_le_mass {Ω : Type} [Fintype Ω] {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (f : Ω → ℝ)
    (E : Ω → Prop) (h₁ : ∀ x, f x ≤ 1) (h₀ : ∀ x, ¬ E x → f x ≤ 0) :
    FiniteMath.SecondTerm.mean p f ≤ mass p E := by
  rw [← one_mul (mass p E), ← FiniteMath.SecondTerm.mean_ite]
  refine FiniteMath.SecondTerm.mean_mono hp fun x => ?_
  by_cases h : E x
  · rw [ite_eq_left h]; exact h₁ x
  · rw [ite_eq_right h]; exact h₀ x h

/-- The pointwise inequality. -/
theorem count_le (a b : ℕ) : (a:ℝ) - a.choose 2 - a * b ≤ 1 ∧
    (a = 0 ∨ b ≠ 0 → (a:ℝ) - a.choose 2 - a * b ≤ 0) := by
  have h₁ := choose_two_ge a
  have ha : (0:ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0:ℝ) ≤ b := Nat.cast_nonneg b
  have hc : (0:ℝ) ≤ a.choose 2 := Nat.cast_nonneg _
  constructor
  · nlinarith
  · rintro (rfl | hb')
    · simp
    · have : (1:ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb'
      nlinarith

theorem singular_of_four {X : Fin n → Fin n → Fin 3} (h : prescriptions 4 (rows X) ≠ 0) :
    realRank (rows X) < n := by
  have hr : realRank (rows X) = rk X := rfl
  rw [hr]
  refine FiniteMath.SecondTerm.singular_of_hits ?_
  unfold prescriptions at h
  rw [relations_eq, relations_eq'] at h
  rcases Nat.add_eq_zero_iff.not.mp h |> not_and_or.mp with h | h
  · obtain ⟨q, hq⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hq
    exact ⟨q, mem_union_right _ h₁, Or.inr h₂⟩
  · obtain ⟨q, hq⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hq
    exact ⟨q, mem_union_right _ h₁, Or.inl h₂⟩

/-! ## Expected numbers -/

theorem mean_pairs {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (n : ℕ) :
    mean n n ρ δ (fun A => prescriptions 2 A) =
      2 * n.choose 2 * (vanish ρ δ 2 0 ^ n + vanish ρ δ 2 1 ^ n) := by
  rw [mean_prescriptions, vanish_eq, vanish_eq]
  have h := FiniteMath.SecondTerm.sum_pairs (law3 hρ hρ' hδ) n
  unfold law
  rw [h]; ring

theorem mean_fours {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (n : ℕ) :
    mean n n ρ δ (fun A => prescriptions 4 A) =
      2 * n.choose 4 * (vanish ρ δ 4 0 ^ n + 4 * vanish ρ δ 4 1 ^ n + 3 * vanish ρ δ 4 2 ^ n) := by
  rw [mean_prescriptions, vanish_eq, vanish_eq, vanish_eq]
  have h := FiniteMath.SecondTerm.sum_fours (law3 hρ hρ' hδ) n
  unfold law
  rw [h]; ring

/-- The expected number T_r of successful triples. -/
theorem mean_triples {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (r n : ℕ) :
    mean r n ρ δ (fun A => triples A) =
      r.choose 3 * (success ρ δ 0 ^ n + 3 * success ρ δ 1 ^ n) := by
  rw [mean_eq, success_eq, success_eq]
  simp only [triples_eq]
  rw [mean_card]
  exact FiniteMath.SecondTerm.sum_suc (law3 hρ hρ' hδ) r n

/-! ## Lower bounds -/

/-- Singularity without a pair of equal or opposite rows or columns. -/
theorem singular_lower {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (n : ℕ) :
    mean n n ρ δ (fun A => (prescriptions 4 A : ℝ) - (prescriptions 4 A).choose 2 -
        prescriptions 4 A * prescriptions 2 A) ≤
      probability n n ρ δ (fun A => realRank A < n ∧ prescriptions 2 A = 0) := by
  rw [mean_eq, probability_eq]
  refine mean_le_mass (law_law hρ hρ' hδ n n).nonneg _ _ (fun X => (count_le _ _).1) fun X hX => ?_
  refine (count_le _ _).2 ?_
  by_contra! h
  exact hX ⟨singular_of_four h.1, h.2⟩

/-- The same without zero rows and zero columns. -/
theorem singular_lower_nonzero {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (n : ℕ) :
    mean n n ρ δ (fun A => (prescriptions 4 A : ℝ) - (prescriptions 4 A).choose 2 -
        prescriptions 4 A * prescriptions 2 A) - 2 * n * ρ^n ≤
      probability n n ρ δ (fun A => realRank A < n ∧ prescriptions 2 A = 0 ∧
        (∀ i, ∃ j, A i j ≠ 0) ∧ ∀ j, ∃ i, A i j ≠ 0) := by
  have h₁ := singular_lower hρ hρ' hδ n
  have hl := law3 hρ hρ' hδ
  have hrow := Law.weight (ι := Fin n) fun _ => hl
  have hlaw := law_law hρ hρ' hδ n n
  have hz : mass (law n n ρ δ) (fun X => ∃ i ∈ (univ : Finset (Fin n)), ∀ j, X i j = 0) ≤ n * ρ^n := by
    refine (FiniteMath.SecondTerm.mass_exists_mem_le_card hlaw.nonneg _ _ (c := ρ^n)
      fun i _ => ?_).trans_eq (by rw [card_univ, Fintype.card_fin])
    have h := FiniteMath.SecondTerm.mass_fresh (fun _ : Fin n => hrow) i (fun _ => True)
      (fun _ y => ∀ j, y j = 0) (fun _ _ => Iff.rfl) (fun _ _ => rfl) (c := ρ^n) fun _ _ => by
        refine le_of_eq ((FiniteMath.SecondTerm.mass_forall (fun _ : Fin n => entry3 ρ δ)
          fun _ a => a = 0).trans ?_)
        have h0 : mass (entry3 ρ δ) (fun a => a = 0) = ρ := by
          unfold mass
          exact (sum_eq_single 0 (fun a _ ha => ite_eq_right ha)
            fun h => absurd (mem_univ _) h).trans (ite_eq_left rfl)
        rw [h0, prod_const, card_univ, Fintype.card_fin]
    simp only [true_and] at h
    refine h.trans (mul_le_of_le_one_right (pow_nonneg hρ n) ?_)
    exact FiniteMath.SecondTerm.mass_le_one hlaw _
  have hz' : mass (law n n ρ δ) (fun X => ∃ j ∈ (univ : Finset (Fin n)), ∀ i, X i j = 0) ≤ n * ρ^n :=
    (le_of_eq (FiniteMath.SecondTerm.mass_flip3 (m := n) (n := n) (entry3 ρ δ)
      fun X => ∃ i ∈ (univ : Finset (Fin n)), ∀ j, X i j = 0)).trans hz
  have hsplit : probability n n ρ δ (fun A => realRank A < n ∧ prescriptions 2 A = 0) ≤
      probability n n ρ δ (fun A => realRank A < n ∧ prescriptions 2 A = 0 ∧
        (∀ i, ∃ j, A i j ≠ 0) ∧ ∀ j, ∃ i, A i j ≠ 0) +
      (mass (law n n ρ δ) (fun X => ∃ i ∈ (univ : Finset (Fin n)), ∀ j, X i j = 0) +
        mass (law n n ρ δ) (fun X => ∃ j ∈ (univ : Finset (Fin n)), ∀ i, X i j = 0)) := by
    rw [probability_eq, probability_eq]
    refine le_trans ?_ (add_le_add le_rfl (FiniteMath.SecondTerm.mass_or_le hlaw.nonneg _ _))
    refine le_trans ?_ (FiniteMath.SecondTerm.mass_or_le hlaw.nonneg _ _)
    refine FiniteMath.SecondTerm.mass_mono hlaw.nonneg fun X hX => ?_
    have h0 (a : Fin 3) : ¬ letter3 a ≠ 0 → a = 0 := by revert a; decide
    by_cases ha : ∀ i, ∃ j, rows X i j ≠ 0
    · by_cases hb : ∀ j, ∃ i, rows X i j ≠ 0
      · exact Or.inl ⟨hX.1, hX.2, ha, hb⟩
      · push Not at hb
        obtain ⟨j, hj⟩ := hb
        exact Or.inr (Or.inr ⟨j, mem_univ _, fun i => h0 _ (not_not.mpr (hj i))⟩)
    · push Not at ha
      obtain ⟨i, hi⟩ := ha
      exact Or.inr (Or.inl ⟨i, mem_univ _, fun j => h0 _ (not_not.mpr (hi j))⟩)
  linarith

/-- An extra vertex in the span of r rows. -/
theorem span_lower {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (r n : ℕ) :
    mean r n ρ δ (fun A => (triples A : ℝ) - (triples A).choose 2 - copies A) ≤
      probability r n ρ δ (fun A => ∃ v, Extra A v) := by
  rw [mean_eq, probability_eq]
  refine mean_le_mass (law_law hρ hρ' hδ r n).nonneg _ _ (fun X => ?_) fun X hX => ?_
  · have h₁ := choose_two_ge (triples (rows X))
    have h₂ : (0:ℝ) ≤ copies (rows X) := Nat.cast_nonneg _
    linarith
  · by_cases hT : triples (rows X) = 0
    · have h₂ : (0:ℝ) ≤ copies (rows X) := Nat.cast_nonneg _
      rw [hT]; simp
    · have h₁ := choose_two_ge (triples (rows X))
      have h₂ : (1:ℝ) ≤ copies (rows X) := by
        have : 1 ≤ copies (rows X) := by
          obtain ⟨p, hp⟩ := card_pos.mp (Nat.pos_of_ne_zero hT)
          have hp' := (mem_filter.mp hp).2
          by_contra h0
          have h0 : copies (rows X) = 0 := by omega
          have h0 := card_eq_zero.mp h0
          refine hX ⟨signedSum (rows X) p, hp'.2, ?_, fun i => ⟨fun h => ?_, fun h => ?_⟩⟩
          · rw [Submodule.mem_span_range_iff_exists_fun]
            refine ⟨fun i => if i ∈ p.1 then (if i ∈ p.2 then -1 else 1) else 0, funext fun j => ?_⟩
            rw [Finset.sum_apply]
            unfold signedSum
            push_cast
            simp only [Pi.smul_apply, smul_eq_mul, ite_mul, zero_mul]
            rw [← sum_filter, filter_mem_eq_inter, univ_inter]
          · have : (p, i) ∈ (∅ : Finset ((Finset (Fin r) × Finset (Fin r)) × Fin r)) := by
              rw [← h0]; exact mem_filter.mpr ⟨mem_univ _, hp', Or.inl h⟩
            exact absurd this (notMem_empty _)
          · have : (p, i) ∈ (∅ : Finset ((Finset (Fin r) × Finset (Fin r)) × Fin r)) := by
              rw [← h0]; exact mem_filter.mpr ⟨mem_univ _, hp', Or.inr h⟩
            exact absurd this (notMem_empty _)
        exact_mod_cast this
      linarith

end FiniteMath.Verification.ExpansionFiniteSizes
end
