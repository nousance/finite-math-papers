module

public import Review.LostMoveProof.Response
public import Review.LostSampleProof.Empirical
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-!
# Products of functions of the counts in different batches
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace LostMove
open LostSample LostTypes LostRisk

variable {X : Type*} [Fintype X]

/-- Functions of disjoint groups of draws are independent. -/
theorem independent {T J : Type*} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J] (b : T → J) {P : X → ℝ}
    (Φ : ∀ j, ({t // b t = j} → X) → ℝ) :
    ∑ x : T → X, (∏ t, P (x t)) * ∏ j, Φ j (fun t => x t.1) =
      ∏ j, ∑ z : {t // b t = j} → X, (∏ t, P (z t)) * Φ j z := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  let e : (T → X) ≃ (∀ j, {t // b t = j} → X) :=
    ((Equiv.sigmaFiberEquiv b).arrowCongr (Equiv.refl X)).symm.trans (Equiv.piCurry fun _ _ => X)
  have he (x : T → X) (j) (t : {t // b t = j}) : e x j t = x t.1 := rfl
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [← (Equiv.sigmaFiberEquiv b).prod_comp, Fintype.prod_sigma]
  rfl

theorem draws_equiv {T : Type*} [Fintype T] [DecidableEq T] {K : ℕ} (hT : Fintype.card T = K) {P : X → ℝ}
    (P1 : ∑ x, P x = 1) (A : X → Prop) (F : ℕ → ℝ) :
    ∑ z : T → X, (∏ t, P (z t)) * F ((univ.filter fun t => A (z t)).card) =
      response K F (∑ x with A x, P x) := by
  subst hT
  rw [← response_eq P P1 A]
  have e := Fintype.equivFin T
  rw [← (e.arrowCongr (Equiv.refl X)).sum_comp]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  · rw [draws, ← e.prod_comp]
    simp [Equiv.arrowCongr]
  · congr 1
    rw [hits, ← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (e.subtypeEquiv fun t => by simp [Equiv.arrowCongr])

variable {ι : Type*} [Fintype ι]

theorem batch_card {n L : ℕ} (hL : 0 < L) (hn : L ≤ n) (i : Fin L) :
    Fintype.card {t : Fin n // t.val / (n/L) = i.val} = n/L := by
  have K0 : 0 < n/L := Nat.div_pos hn hL
  have le : (i.val+1) * (n/L) ≤ n := (Nat.mul_le_mul_right _ i.2).trans (Nat.mul_div_le n L)
  have e : {t : Fin n // t.val / (n/L) = i.val} ≃ Fin (n/L) :=
    { toFun := fun t => ⟨t.1.val % (n/L), Nat.mod_lt _ K0⟩
      invFun := fun s => ⟨⟨i.val * (n/L) + s.val, by
          have := s.2; rw [add_mul, one_mul] at le; omega⟩, by
        change (i.val * (n/L) + s.val) / (n/L) = i.val
        rw [mul_comm, Nat.mul_add_div K0, Nat.div_eq_of_lt s.2, add_zero]⟩
      left_inv := fun ⟨t, ht⟩ => by
        apply Subtype.ext
        apply Fin.ext
        change i.val * (n/L) + t.val % (n/L) = t.val
        rw [← ht, mul_comm]
        exact Nat.div_add_mod _ _
      right_inv := fun s => by
        apply Fin.ext
        change (i.val * (n/L) + s.val) % (n/L) = s.val
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.2] }
  rw [Fintype.card_congr e, Fintype.card_fin]

theorem total_one {T : Type*} [Fintype T] [DecidableEq T] {q : ι → ℝ} (q1 : ∑ i, q i = 1) :
    ∑ z : T → ι, (∏ t, q (z t)) * 1 = 1 := by
  simp only [mul_one]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ : T => univ) fun _ => q]
  simp [q1]

/-- The means of products over batches. -/
theorem batches {n L : ℕ} (hL : 0 < L) (hn : L ≤ n) {q : ι → ℝ} (q1 : ∑ i, q i = 1)
    (y : Fin L → ι) (H : Fin L → ℕ → ℝ) :
    ∑ x : Fin n → ι, (∏ t, q (x t)) * ∏ i, H i (table L x i (y i)) =
      ∏ i, response (n/L) (H i) (q (y i)) := by
  -- group the trials by batch; the last group holds the unused trials
  let b (t : Fin n) : Option (Fin L) := if h : t.val / (n/L) < L then some ⟨_, h⟩ else none
  have bi (t : Fin n) (i : Fin L) : b t = some i ↔ t.val / (n/L) = i.val := by
    by_cases h : t.val / (n/L) < L
    · simp [b, h, Fin.ext_iff]
    · simp only [b, h, dite_false, reduceCtorEq, false_iff]
      exact fun k => h (k ▸ i.2)
  let Φ : ∀ j, ({t // b t = j} → ι) → ℝ
    | none => fun _ => 1
    | some i => fun z => H i ((univ.filter fun t => z t = y i).card)
  have ind := independent b (P := q) Φ
  rw [Fintype.prod_option] at ind
  have drop {A B Y : ℝ} (h : Y = A * B) (hA : A = 1) : Y = B := by rw [h, hA, one_mul]
  replace ind := drop ind (by convert total_one (T := {t // b t = none}) q1)
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (ind.trans (Finset.prod_congr rfl fun i _ => ?_))
  · rw [Fintype.prod_option]
    simp only [Φ, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun i _ => congrArg _ ?_
    rw [table, ← Fintype.card_subtype, ← Fintype.card_subtype]
    refine Fintype.card_congr ⟨fun t => ⟨⟨t.1, (bi _ _).mpr t.2.1⟩, t.2.2⟩,
      fun t => ⟨t.1.1, (bi _ _).mp t.1.2, t.2⟩, fun _ => rfl, fun _ => rfl⟩
  · have c : Fintype.card {t // b t = some i} = n/L := by
      rw [← batch_card hL hn i]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun t => bi t i)
    have := draws_equiv c q1 (· = y i) (H i)
    refine Eq.trans ?_ (this.trans ?_)
    · refine Finset.sum_congr rfl fun z _ => ?_
      change _ * H i _ = _
      congr!
    · refine congrArg (response (n/L) (H i)) ?_
      rw [Finset.sum_filter, Finset.sum_eq_single (y i)]
      · exact ite_eq_left rfl
      · exact fun x _ hx => ite_eq_right hx
      · exact fun h => absurd (Finset.mem_univ _) h

/-- An increasing function of a count as a combination of thresholds. -/
theorem layers {n : ℕ} {F : ℕ → ℝ} (hF : Monotone F) (h0 : ∀ B, 0 ≤ F B ∧ F B ≤ 1) :
    ∃ w : Fin (n+1) → ℝ, (∀ a, 0 ≤ w a) ∧ ∑ a, w a ≤ 1 ∧
      ∀ B ≤ n, F B = ∑ a, w a * (if a.val ≤ B then 1 else 0) := by
  let w (a : ℕ) : ℝ := F a - if a = 0 then 0 else F (a-1)
  have sum (B : ℕ) : ∑ a ∈ range (B+1), w a = F B := by
    induction B with
    | zero => simp [w]
    | succ B ih => rw [Finset.sum_range_succ, ih]; simp [w]
  refine ⟨fun a => w a, fun a => ?_, ?_, fun B hB => ?_⟩
  · simp only [w]
    split_ifs
    · simpa using (h0 _).1
    · exact sub_nonneg.mpr (hF (Nat.sub_le _ _))
  · rw [Fin.sum_univ_eq_sum_range w (n+1), sum]
    exact (h0 n).2
  · rw [Fin.sum_univ_eq_sum_range (fun a => w a * if a ≤ B then 1 else 0) (n+1), ← sum B]
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext a
    simp only [Finset.mem_range, Finset.mem_filter]
    omega

variable {G : Subgroup (Equiv.Perm ι)}

/-- Law of the reports of a mixture. -/
def law (μ : Measure (Types G)) (n : ℕ) (r : Quotient (reportSetoid G n)) : ℝ :=
  ∫ t, chance G r.out t ∂μ

/-- Probabilities of threshold events through single results. -/
theorem reached_sum (μ : Measure (Types G)) {n : ℕ} (j : ℕ) (a : Fin j → ι → Fin (n+1)) :
    ∑ r, law μ n r * above' G r j a =
      ∑ x : Fin n → ι, blurred μ x * (if ∀ i s, (a i s : ℕ) ≤ table j x i s then 1 else 0) := by
  rw [← Finset.sum_fiberwise (s := univ) (g := fun x => (Quotient.mk (reportSetoid G n) x))]
  refine Finset.sum_congr rfl fun r _ => ?_
  have c (x : Fin n → ι) : Quotient.mk (reportSetoid G n) x = r ↔ alike G r.out x :=
    ⟨fun h => Quotient.exact (r.out_eq.trans h.symm), fun h => (Quotient.sound h).symm.trans r.out_eq⟩
  have sz {x : Fin n → ι} (h : alike G r.out x) : size G x = size G r.out := by
    unfold size
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun k => (reportSetoid G n).iseqv.trans h k,
      fun k => (reportSetoid G n).iseqv.trans ((reportSetoid G n).iseqv.symm h) k⟩
  simp only [c]
  rw [Finset.sum_congr rfl (g := fun x => law μ n r / size G r.out *
    (if ∀ i s, (a i s : ℕ) ≤ table j x i s then 1 else 0)) fun x hx => by
      have h := (Finset.mem_filter.mp hx).2
      rw [blurred_eq, sz h, ← report_alike μ h, law]]
  rw [← Finset.mul_sum, Finset.sum_boole, above', Finset.filter_filter]
  rw [div_mul_eq_mul_div, mul_div_assoc]
  rfl

theorem discrepancy_ge {n L : ℕ} (hL : 0 < L) (hn : L ≤ n) (p q : Quotient (reportSetoid G n) → ℝ)
    (a : Fin L → ι → Fin (n+1)) :
    |∑ r, p r * above' G r L a - ∑ r, q r * above' G r L a| ≤ 2^L * discrepancy G n p q := by
  obtain ⟨l, rfl⟩ : ∃ l, L = l+1 := ⟨L-1, by omega⟩
  have : Nonempty (Fin n) := ⟨⟨l, by omega⟩⟩
  have h1 := LostSample.le_sup (fun j : Fin n => (1/2:ℝ)^(j.val+1) * ⨆ a : Fin (j.val+1) → ι → Fin (n+1),
    |∑ r, p r * above' G r (j.val+1) a - ∑ r, q r * above' G r (j.val+1) a|) ⟨l, by omega⟩
  have h2 := LostSample.le_sup (fun a : Fin (l+1) → ι → Fin (n+1) =>
    |∑ r, p r * above' G r (l+1) a - ∑ r, q r * above' G r (l+1) a|) a
  have h3 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h2
    (by positivity : (0:ℝ) ≤ (1/2)^(l+1))).trans h1) (by positivity : (0:ℝ) ≤ 2^(l+1))
  rw [← mul_assoc, ← mul_pow] at h3
  norm_num at h3
  exact h3

/-- Means of products of increasing functions of the counts are close when the discrepancy is
small. -/
theorem products_close (μ ν : Measure (Types G)) {n L : ℕ} (hL : 0 < L) (hn : L ≤ n)
    (y : Fin L → ι) (H : Fin L → ℕ → ℝ) (mono : ∀ i, Monotone (H i))
    (box : ∀ i B, 0 ≤ H i B ∧ H i B ≤ 1) :
    |∑ x : Fin n → ι, blurred μ x * ∏ i, H i (table L x i (y i)) -
      ∑ x : Fin n → ι, blurred ν x * ∏ i, H i (table L x i (y i))| ≤
      2^L * discrepancy G n (law μ n) (law ν n) := by
  choose w w0 w1 hw using fun i => layers (n := n) (mono i) (box i)
  let A (a : Fin L → Fin (n+1)) (i : Fin L) (s : ι) : Fin (n+1) := if s = y i then a i else 0
  have tn (x : Fin n → ι) (i s) : table L x i s ≤ n := (Finset.card_le_univ _).trans (by simp)
  have ex (x : Fin n → ι) : ∏ i, H i (table L x i (y i)) = ∑ a : Fin L → Fin (n+1),
      (∏ i, w i (a i)) * (if ∀ i s, (A a i s : ℕ) ≤ table L x i s then 1 else 0) := by
    rw [Finset.prod_congr rfl fun i _ => hw i _ (tn x i (y i)), Finset.prod_univ_sum,
      Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    by_cases h : ∀ i s, (A a i s : ℕ) ≤ table L x i s
    · rw [ite_eq_left h]
      exact Finset.prod_eq_one fun i _ => ite_eq_left (by simpa [A] using h i (y i))
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i, s, hs⟩ := h
      refine Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right ?_)
      by_cases k : s = y i
      · subst k; simpa [A] using hs
      · simp [A, k] at hs
  have tot (μ : Measure (Types G)) : ∑ x : Fin n → ι, blurred μ x * ∏ i, H i (table L x i (y i)) =
      ∑ a : Fin L → Fin (n+1), (∏ i, w i (a i)) * ∑ r, law μ n r * above' G r L (A a) := by
    simp only [ex, reached_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have W0 (a : Fin L → Fin (n+1)) : 0 ≤ ∏ i, w i (a i) := Finset.prod_nonneg fun i _ => w0 i _
  have W1 : ∑ a : Fin L → Fin (n+1), ∏ i, w i (a i) ≤ 1 := by
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum fun _ : Fin L => univ]
    exact Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg fun _ _ => w0 i _) fun i _ => w1 i
  rw [tot, tot, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  have D0 : 0 ≤ 2^L * discrepancy G n (law μ n) (law ν n) :=
    (abs_nonneg _).trans (discrepancy_ge hL hn (law μ n) (law ν n) fun _ _ => 0)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ a : Fin L → Fin (n+1), (∏ i, w i (a i)) *
        (2^L * discrepancy G n (law μ n) (law ν n)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul, abs_of_nonneg (W0 a)]
        exact mul_le_mul_of_nonneg_left (discrepancy_ge hL hn _ _ _) (W0 a)
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left D0 W1

end LostMove
