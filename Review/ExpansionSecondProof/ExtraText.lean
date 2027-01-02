module

public import Review.ExpansionSecondProof.ExtraMain

@[expose] public section

/-! # Extra vertices and signed triples of integer rows -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Function Matrix Filter Topology
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight exchange)

variable {n r : ℕ}

def SignVec (v : Fin n → ℤ) : Prop := ∀ j, v j = 1 ∨ v j = -1

/-- A sign vector in the real span of the rows other than every row and its negative. -/
def ExtraV (A : Fin r → Fin n → ℤ) (v : Fin n → ℤ) : Prop :=
  SignVec v ∧ (fun j => (v j : ℝ)) ∈ Submodule.span ℝ (Set.range fun i j => (A i j : ℝ)) ∧
    ∀ i, v ≠ A i ∧ v ≠ -A i

/-- Three distinct indices with signs. -/
def IsTriple (S : Finset (Fin r)) (ε : Fin r → ℤ) : Prop :=
  S.card = 3 ∧ ∀ i, ε i = 1 ∨ ε i = -1

def tripleSum (A : Fin r → Fin n → ℤ) (S : Finset (Fin r)) (ε : Fin r → ℤ) (j : Fin n) : ℤ :=
  ∑ i ∈ S, ε i * A i j

/-- Two triples agree up to a common sign. -/
def SameTriple (S : Finset (Fin r)) (ε : Fin r → ℤ) (S' : Finset (Fin r)) (ε' : Fin r → ℤ) : Prop :=
  S' = S ∧ ((∀ i ∈ S, ε' i = ε i) ∨ ∀ i ∈ S, ε' i = -ε i)

def Regular (A : Fin r → Fin n → ℤ) : Prop :=
  (∀ v, ExtraV A v → ∃ S ε, IsTriple S ε ∧ v = tripleSum A S ε) ∧
  (∀ S ε S' ε', IsTriple S ε → SignVec (tripleSum A S ε) → IsTriple S' ε' →
    SignVec (tripleSum A S' ε') → SameTriple S ε S' ε') ∧
  ∀ S ε, IsTriple S ε → SignVec (tripleSum A S ε) →
    ExtraV A (tripleSum A S ε) ∧ ExtraV A (-tripleSum A S ε)

/-- The integer rows. -/
def rows (A : Fin r → Fin n → Fin 3) (i : Fin r) (j : Fin n) : ℤ := letter3 (A i j)

theorem extraV_iff (A : Fin r → Fin n → Fin 3) (v : Fin n → ℤ) :
    ExtraV (rows A) v ↔ ∃ y, (∀ j, letter3 (y j) = v j) ∧ Extra A y := by
  have hspan : (fun j => (v j : ℝ)) ∈ Submodule.span ℝ (Set.range fun i j => (rows A i j : ℝ)) ↔
      ∃ c : Fin r → ℝ, ∀ j, ∑ i, c i * (letter3 (A i j) : ℝ) = (v j : ℝ) := by
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine exists_congr fun c => ?_
    rw [funext_iff]
    refine forall_congr' fun j => ?_
    rw [Finset.sum_apply]
    rfl
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have hy (j) : letter3 (if v j = 1 then 1 else 2) = v j := by
      rcases h₁ j with h | h <;> rw [h] <;> simp [letter3]
    refine ⟨fun j => if v j = 1 then 1 else 2, hy, fun j => ?_, ?_, fun i s hs h => ?_⟩
    · dsimp only; split <;> decide
    · obtain ⟨c, hc⟩ := hspan.mp h₂
      exact ⟨c, fun j => by rw [hc j, hy]⟩
    · rcases (abs_eq (by norm_num)).mp hs with h' | h'
      · refine (h₃ i).1 (funext fun j => ?_)
        have := h j
        rw [hy, h', one_mul] at this; exact this
      · refine (h₃ i).2 (funext fun j => ?_)
        have := h j
        rw [hy, h'] at this
        rw [this, Pi.neg_apply]; unfold rows; ring
  · rintro ⟨y, hy, h₁, ⟨c, hc⟩, h₃⟩
    refine ⟨fun j => ?_, hspan.mpr ⟨c, fun j => by rw [hc j, hy]⟩, fun i => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [← hy j]
      have := h₁ j
      revert this
      generalize y j = a
      fin_cases a <;> simp [letter3]
    · exact h₃ i 1 (by norm_num) fun j => by rw [hy, h, one_mul]; rfl
    · exact h₃ i (-1) (by norm_num) fun j => by rw [hy, h, Pi.neg_apply]; unfold rows; ring

theorem exists_extraV_iff (A : Fin r → Fin n → Fin 3) :
    (∃ v, ExtraV (rows A) v) ↔ ∃ y, Extra A y := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨y, _, h⟩ := (extraV_iff A v).mp hv
    exact ⟨y, h⟩
  · rintro ⟨y, h⟩
    exact ⟨fun j => letter3 (y j), (extraV_iff A _).mpr ⟨y, fun _ => rfl, h⟩⟩

/-- The label of a signed triple. -/
theorem triple_lab {S : Finset (Fin r)} {ε : Fin r → ℤ} (h : IsTriple S ε) :
    ∃ q ∈ Q r 3, q.1 = S ∧ ∃ a : ℤ, |a| = 1 ∧ (∀ i ∈ S, ε i = a * lv q i) ∧
      ∀ (A : Fin r → Fin n → Fin 3) j, tripleSum (rows A) S ε j = a * comb (lv q) A j := by
  obtain ⟨hS, hε⟩ := h
  let z (i : Fin r) : ℤ := if i ∈ S then ε i else 0
  have hz₀ (i) : z i ≠ 0 ↔ i ∈ S := by
    by_cases h : i ∈ S
    · simp only [z, ite_eq_left h, h, iff_true]
      rcases hε i with h | h <;> rw [h] <;> norm_num
    · simp [z, h]
  have hsz : sz z = 3 := by
    unfold sz
    simp only [hz₀]
    rw [filter_mem_eq_inter, univ_inter, hS]
  have habs (j) (hj : z j ≠ 0) : |z j| = 1 := by
    have hj := (hz₀ j).mp hj
    simp only [z]; rw [ite_eq_left hj]
    rcases hε j with h | h <;> rw [h] <;> norm_num
  obtain ⟨q, hq, a, ha, hqa⟩ := exists_lab (by norm_num) hsz (c := 1) one_pos habs
  have hqS : q.1 = S := by
    ext i
    rw [← hz₀ i, ← lv_ne, hqa i]
    exact ⟨fun h => mul_ne_zero ha h, fun h => right_ne_zero_of_mul h⟩
  refine ⟨q, hq, hqS, a, ?_, fun i hi => ?_, fun A j => ?_⟩
  · obtain ⟨j, hj, hj1, _⟩ := first_mem (by norm_num) hq
    have h₁ := hqa j
    rw [hj1, mul_one] at h₁
    rw [← h₁]
    exact habs j (by rw [h₁]; exact ha)
  · rw [← hqa i]; simp only [z]; rw [ite_eq_left hi]
  · unfold tripleSum comb dot3
    rw [mul_sum, ← sum_subset (subset_univ S) fun i _ hi => by
      rw [lv_zero (by rw [hqS]; exact hi), zero_mul, mul_zero]]
    refine sum_congr rfl fun i hi => ?_
    have := hqa i
    simp only [z] at this
    rw [ite_eq_left hi] at this
    rw [this, mul_assoc]; rfl

theorem lab_triple {q : Lab r} (hq : q ∈ Q r 3) {s : ℤ} (hs : |s| = 1) :
    ∃ ε, IsTriple q.1 ε ∧ ∀ (A : Fin r → Fin n → Fin 3) j,
      tripleSum (rows A) q.1 ε j = s * comb (lv q) A j := by
  have hs' := (abs_eq (by norm_num)).mp hs
  refine ⟨fun i => s * (if i ∈ q.2 then -1 else 1), ⟨(mem_Q.mp hq).1, fun i => ?_⟩, fun A j => ?_⟩
  · dsimp only
    split <;> rcases hs' with h | h <;> rw [h] <;> norm_num
  · unfold tripleSum comb dot3
    rw [mul_sum, ← sum_subset (subset_univ q.1) fun i _ hi => by
      rw [lv_zero hi, zero_mul, mul_zero]]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_assoc]
    simp only [lv, sv]
    rw [ite_eq_left hi]; rfl

theorem suc_of_signVec {A : Fin r → Fin n → Fin 3} {q : Lab r} {a : ℤ} (ha : |a| = 1)
    {v : Fin n → ℤ} (h : ∀ j, v j = a * comb (lv q) A j) (hv : SignVec v) : Suc (lv q) A := by
  intro j
  have h₁ := congrArg abs (h j)
  rw [abs_mul, ha, one_mul] at h₁
  change |comb (lv q) A j| = 1
  rw [← h₁]
  rcases hv j with h | h <;> rw [h] <;> norm_num

theorem regular_of_not_exc {A : Fin r → Fin n → Fin 3} (hA : ¬ Exc A) : Regular (rows A) := by
  unfold Exc at hA
  push Not at hA
  obtain ⟨⟨hO, hC⟩, hP⟩ := hA
  refine ⟨fun v hv => ?_, fun S ε S' ε' h₁ h₂ h₃ h₄ => ?_, fun S ε h₁ h₂ => ?_⟩
  · obtain ⟨y, hy, hE⟩ := (extraV_iff A v).mp hv
    have ht : TriOf A y := by
      by_contra h; exact hO ⟨y, hE, h⟩
    obtain ⟨q, hq, s, hs, h⟩ := ht
    obtain ⟨ε, hε, hsum⟩ := lab_triple (n := n) hq hs
    exact ⟨q.1, ε, hε, funext fun j => by rw [hsum, ← hy, h j]; rfl⟩
  · obtain ⟨q, hq, hqS, a, ha, hqε, hsum⟩ := triple_lab (n := n) h₁
    obtain ⟨q', hq', hqS', a', ha', hqε', hsum'⟩ := triple_lab (n := n) h₃
    have s₁ := suc_of_signVec ha (hsum A) h₂
    have s₂ := suc_of_signVec ha' (hsum' A) h₄
    have he : q = q' := by
      by_contra hne; exact hP q hq q' hq' hne s₁ s₂
    subst he
    have hSS : S' = S := hqS'.symm.trans hqS
    refine ⟨hSS, ?_⟩
    rcases abs_eq_abs.mp (ha'.trans ha.symm) with h | h
    · left; intro i hi; rw [hqε i hi, hqε' i (hSS ▸ hi), h]
    · right; intro i hi; rw [hqε i hi, hqε' i (hSS ▸ hi), h]; ring
  · obtain ⟨q, hq, hqS, a, ha, hqε, hsum⟩ := triple_lab (n := n) h₁
    have s₁ := suc_of_signVec ha (hsum A) h₂
    refine ⟨(extraV_iff A _).mpr ⟨wordOf a (lv q) A, fun j => ?_, ?_⟩,
      (extraV_iff A _).mpr ⟨wordOf (-a) (lv q) A, fun j => ?_, ?_⟩⟩
    · rw [wordOf_spec ha s₁, hsum]
    · exact extra_of_suc hC hq s₁ ha (wordOf_spec ha s₁)
    · rw [wordOf_spec (by rw [abs_neg]; exact ha) s₁, Pi.neg_apply, hsum]; ring
    · exact extra_of_suc hC hq s₁ (s := -a) (by rw [abs_neg]; exact ha)
        (wordOf_spec (by rw [abs_neg]; exact ha) s₁)

/-- The extra vertices are one opposite pair, given by a triple unique up to a common sign. -/
def OnePair (A : Fin r → Fin n → ℤ) : Prop :=
  ∃ S ε, IsTriple S ε ∧ (∀ v, ExtraV A v ↔ v = tripleSum A S ε ∨ v = -tripleSum A S ε) ∧
    ∀ S' ε', IsTriple S' ε' → ExtraV A (tripleSum A S' ε') → SameTriple S ε S' ε'

theorem onePair_of_regular {A : Fin r → Fin n → ℤ} (hA : Regular A) (h : ∃ v, ExtraV A v) :
    OnePair A := by
  obtain ⟨h₁, h₂, h₃⟩ := hA
  obtain ⟨v, hv⟩ := h
  obtain ⟨S, ε, hS, rfl⟩ := h₁ v hv
  refine ⟨S, ε, hS, fun v' => ⟨fun hv' => ?_, ?_⟩, fun S' ε' hS' hv' => h₂ S ε S' ε' hS hv.1 hS' hv'.1⟩
  · obtain ⟨S', ε', hS', rfl⟩ := h₁ v' hv'
    obtain ⟨rfl, h | h⟩ := h₂ S ε S' ε' hS hv.1 hS' hv'.1
    · left; funext j; exact sum_congr rfl fun i hi => by rw [h i hi]
    · right; funext j
      rw [Pi.neg_apply]
      unfold tripleSum
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i hi => by rw [h i hi]; ring
  · rintro (rfl | rfl)
    · exact hv
    · exact (h₃ S ε hS hv.1).2

end FiniteMath.SecondTerm
end
