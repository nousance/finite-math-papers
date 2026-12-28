module

public import FiniteMath.FiniteLaw.JSSMultiplicityUnion
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The conditional law of an event as a mixture over labelled sub-events

Let `A l` be events inside `E` in a finite weighted set. Choose a label with
probability proportional to the weight of its event and then sample from the
weights conditioned on that event. The resulting law weights each point by
the number of labels that contain it. Its total variation distance from the
weights conditioned on `E` is controlled by the pair intersections of the
labelled events and by the part of `E` that they do not cover.
-/

noncomputable section
namespace JSS.Conditional
open Finset
open scoped Classical

variable {Ω L : Type*} [Fintype Ω] [Fintype L]

/-- Total weight of an event. -/
def mass (μ : Ω → ℝ) (E : Ω → Prop) : ℝ := ∑ x, if E x then μ x else 0

/-- The weights conditioned on `E`. -/
def cond (μ : Ω → ℝ) (E : Ω → Prop) (x : Ω) : ℝ :=
  (if E x then μ x else 0) / mass μ E

def firstMoment (μ : Ω → ℝ) (A : L → Ω → Prop) : ℝ := ∑ l, mass μ (A l)

def mixture (μ : Ω → ℝ) (A : L → Ω → Prop) (x : Ω) : ℝ :=
  ∑ l, (mass μ (A l) / firstMoment μ A) * cond μ (A l) x

def pairCharge (μ : Ω → ℝ) (A : L → Ω → Prop) : ℝ :=
  (1 / 2) * ∑ l, ∑ m, if l = m then 0 else mass μ (fun x => A l x ∧ A m x)

def remainder (μ : Ω → ℝ) (A : L → Ω → Prop) (E : Ω → Prop) : ℝ :=
  mass μ (fun x => E x ∧ ¬∃ l, A l x)

def tv (p q : Ω → ℝ) : ℝ := (1 / 2) * ∑ x, |p x - q x|

/-- The number of labels whose event contains a point, as a real number. -/
def count (A : L → Ω → Prop) (x : Ω) : ℝ := ∑ l, if A l x then (1 : ℝ) else 0

theorem mass_nonneg {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) (E : Ω → Prop) : 0 ≤ mass μ E :=
  sum_nonneg fun x _ => by split <;> simp [hμ x]

theorem le_mass {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) {E : Ω → Prop} {x : Ω} (hx : E x) :
    μ x ≤ mass μ E := by
  unfold mass
  have h := single_le_sum (f := fun y => if E y then μ y else 0)
    (fun y _ => by split <;> simp [hμ y]) (mem_univ x)
  simpa [hx] using h

theorem mass_mono {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) {E E' : Ω → Prop}
    (h : ∀ x, E x → E' x) : mass μ E ≤ mass μ E' := by
  unfold mass
  refine sum_le_sum fun x _ => ?_
  by_cases hE : E x
  · simp [hE, h x hE]
  · by_cases hE' : E' x <;> simp [hE, hE', hμ x]

theorem mass_split (μ : Ω → ℝ) {E E' : Ω → Prop} (h : ∀ x, E' x → E x) :
    mass μ E = mass μ E' + mass μ (fun x => E x ∧ ¬E' x) := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hE' : E' x
  · simp [hE', h x hE']
  · by_cases hE : E x <;> simp [hE, hE']

omit [Fintype Ω] in
theorem count_nonneg (A : L → Ω → Prop) (x : Ω) : 0 ≤ count A x :=
  sum_nonneg fun l _ => by split <;> simp

omit [Fintype Ω] in
/-- The count is the cast of a natural number. -/
theorem count_eq_card (A : L → Ω → Prop) (x : Ω) :
    count A x = ((univ.filter (fun l => A l x)).card : ℝ) := by
  unfold count
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

omit [Fintype Ω] in
theorem count_pos_iff (A : L → Ω → Prop) (x : Ω) : 0 < count A x ↔ ∃ l, A l x := by
  rw [count_eq_card]
  constructor
  · intro h
    have : 0 < (univ.filter (fun l => A l x)).card := by exact_mod_cast h
    obtain ⟨l, hl⟩ := Finset.card_pos.mp this
    exact ⟨l, (mem_filter.mp hl).2⟩
  · rintro ⟨l, hl⟩
    have : 0 < (univ.filter (fun l => A l x)).card :=
      Finset.card_pos.mpr ⟨l, mem_filter.mpr ⟨mem_univ l, hl⟩⟩
    exact_mod_cast this

omit [Fintype Ω] in
/-- For a natural number `N`, `N - [N ≥ 1] ≤ (N^2 - N) / 2`. -/
theorem count_excess_le (A : L → Ω → Prop) (x : Ω) :
    count A x - (if ∃ l, A l x then (1 : ℝ) else 0) ≤
      (count A x ^ 2 - count A x) / 2 := by
  by_cases h : ∃ l, A l x
  · have hpos := (count_pos_iff A x).mpr h
    rw [count_eq_card] at hpos ⊢
    have h1 : 1 ≤ (univ.filter (fun l => A l x)).card := by exact_mod_cast hpos
    simp only [h, ite_true]
    rcases Nat.lt_or_ge (univ.filter (fun l => A l x)).card 2 with h2 | h2
    · have : (univ.filter (fun l => A l x)).card = 1 := by omega
      rw [this]
      norm_num
    · have h2' : (2 : ℝ) ≤ ((univ.filter (fun l => A l x)).card : ℝ) := by exact_mod_cast h2
      nlinarith
  · have h0 : count A x = 0 := by
      have := (count_pos_iff A x).not.mpr h
      exact le_antisymm (not_lt.mp this) (count_nonneg A x)
    simp [h, h0]

theorem firstMoment_eq_sum_count (μ : Ω → ℝ) (A : L → Ω → Prop) :
    firstMoment μ A = ∑ x, μ x * count A x := by
  unfold firstMoment mass count
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  split <;> simp

theorem union_mass_eq (μ : Ω → ℝ) (A : L → Ω → Prop) :
    mass μ (fun x => ∃ l, A l x) = ∑ x, μ x * (if ∃ l, A l x then (1 : ℝ) else 0) := by
  unfold mass
  refine sum_congr rfl fun x _ => ?_
  split <;> simp

omit [Fintype Ω] in
theorem count_sq_sub (A : L → Ω → Prop) (x : Ω) :
    (∑ l, ∑ m, ((if A l x then (1 : ℝ) else 0) * (if A m x then (1 : ℝ) else 0) -
      (if l = m then (if A l x then (1 : ℝ) else 0) else 0))) =
      count A x ^ 2 - count A x := by
  simp_rw [sum_sub_distrib]
  congr 1
  · unfold count
    rw [sq, sum_mul_sum]
  · unfold count
    refine sum_congr rfl fun l _ => ?_
    simp

theorem pairCharge_eq (μ : Ω → ℝ) (A : L → Ω → Prop) :
    pairCharge μ A = ∑ x, μ x * ((count A x ^ 2 - count A x) / 2) := by
  have hinner (l m : L) :
      (if l = m then 0 else mass μ (fun x => A l x ∧ A m x)) =
        ∑ x, μ x * ((if A l x then (1 : ℝ) else 0) * (if A m x then (1 : ℝ) else 0) -
          (if l = m then (if A l x then (1 : ℝ) else 0) else 0)) := by
    by_cases hlm : l = m
    · subst hlm
      simp only [ite_true]
      symm
      apply sum_eq_zero
      intro x _
      by_cases hA : A l x <;> simp [hA]
    · simp only [hlm, ite_false, sub_zero]
      unfold mass
      refine sum_congr rfl fun x _ => ?_
      by_cases hl : A l x <;> by_cases hm : A m x <;> simp [hl, hm]
  have hswap : (∑ l, ∑ m, ∑ x,
      μ x * ((if A l x then (1 : ℝ) else 0) * (if A m x then (1 : ℝ) else 0) -
        (if l = m then (if A l x then (1 : ℝ) else 0) else 0))) =
      ∑ x, μ x * (count A x ^ 2 - count A x) := by
    calc
      _ = ∑ l, ∑ x, ∑ m,
          μ x * ((if A l x then (1 : ℝ) else 0) * (if A m x then (1 : ℝ) else 0) -
            (if l = m then (if A l x then (1 : ℝ) else 0) else 0)) :=
        sum_congr rfl fun l _ => sum_comm
      _ = ∑ x, ∑ l, ∑ m,
          μ x * ((if A l x then (1 : ℝ) else 0) * (if A m x then (1 : ℝ) else 0) -
            (if l = m then (if A l x then (1 : ℝ) else 0) else 0)) := sum_comm
      _ = _ := sum_congr rfl fun x _ => by
        rw [← count_sq_sub A x, mul_sum]
        exact sum_congr rfl fun l _ => (mul_sum _ _ _).symm
  unfold pairCharge
  simp_rw [hinner]
  rw [hswap, mul_sum]
  exact sum_congr rfl fun x _ => by ring

/-- Bonferroni with the exact pair charge. -/
theorem firstMoment_sub_union_le {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) (A : L → Ω → Prop) :
    firstMoment μ A - mass μ (fun x => ∃ l, A l x) ≤ pairCharge μ A := by
  rw [firstMoment_eq_sum_count, union_mass_eq, pairCharge_eq, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (count_excess_le A x) (hμ x)

theorem pairCharge_nonneg {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) (A : L → Ω → Prop) :
    0 ≤ pairCharge μ A := by
  unfold pairCharge
  refine mul_nonneg (by norm_num) (sum_nonneg fun l _ => sum_nonneg fun m _ => ?_)
  split
  · exact le_rfl
  · exact mass_nonneg hμ _

/-- The mixture weights each point by the number of labels that contain it. -/
theorem mixture_eq {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) (A : L → Ω → Prop) (x : Ω) :
    mixture μ A x = μ x * count A x / firstMoment μ A := by
  unfold mixture cond count
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun l _ => ?_
  by_cases hA : A l x
  · simp only [hA, ite_true, mul_one]
    by_cases hm : mass μ (A l) = 0
    · have hx : μ x = 0 := le_antisymm (hm ▸ le_mass hμ hA) (hμ x)
      simp [hm, hx]
    · field_simp
  · simp [hA]

theorem mixture_nonneg {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) (A : L → Ω → Prop)
    (hF : 0 < firstMoment μ A) (x : Ω) : 0 ≤ mixture μ A x := by
  rw [mixture_eq hμ]
  exact div_nonneg (mul_nonneg (hμ x) (count_nonneg A x)) hF.le

theorem mixture_sum {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) (A : L → Ω → Prop)
    (hF : 0 < firstMoment μ A) : ∑ x, mixture μ A x = 1 := by
  simp_rw [mixture_eq hμ]
  rw [← sum_div, ← firstMoment_eq_sum_count, div_self hF.ne']

theorem cond_nonneg {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) (E : Ω → Prop) (x : Ω) :
    0 ≤ cond μ E x := by
  unfold cond
  exact div_nonneg (by split <;> simp [hμ x]) (mass_nonneg hμ E)

theorem cond_sum (μ : Ω → ℝ) (E : Ω → Prop) (hE : mass μ E ≠ 0) : ∑ x, cond μ E x = 1 := by
  unfold cond
  rw [← sum_div]
  exact div_self hE

/-- Total variation of two laws through their common mass. -/
theorem tv_eq_one_sub_min (p q : Ω → ℝ) (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) :
    tv p q = 1 - ∑ x, min (p x) (q x) := by
  unfold tv
  have h (x : Ω) : |p x - q x| = p x + q x - 2 * min (p x) (q x) := by
    rcases le_total (p x) (q x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]
      ring
  simp_rw [h]
  rw [sum_sub_distrib, sum_add_distrib, hp, hq, ← mul_sum]
  ring

theorem tv_triangle (p q r : Ω → ℝ) : tv p r ≤ tv p q + tv q r := by
  unfold tv
  rw [← mul_add, ← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by norm_num)
  have : p x - r x = (p x - q x) + (q x - r x) := by ring
  rw [this]
  exact abs_add_le _ _

/-- The mixture over labels approximates the weights conditioned on `E`. -/
theorem mixture_tv (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (A : L → Ω → Prop)
    (E : Ω → Prop) (hAE : ∀ l x, A l x → E x)
    (hgap : pairCharge μ A < firstMoment μ A) :
    tv (mixture μ A) (cond μ E) ≤
      max (pairCharge μ A / firstMoment μ A)
        (remainder μ A E / (firstMoment μ A - pairCharge μ A)) := by
  set F := firstMoment μ A with hFdef
  set B := pairCharge μ A with hBdef
  set c := mass μ (fun x => ∃ l, A l x) with hcdef
  set R := remainder μ A E with hRdef
  have hB0 : 0 ≤ B := pairCharge_nonneg hμ A
  have hF : 0 < F := hB0.trans_lt hgap
  have hFc : F - c ≤ B := firstMoment_sub_union_le hμ A
  have hc : 0 < c := by linarith
  have hsplit : mass μ E = c + R :=
    mass_split μ (fun x ⟨l, hl⟩ => hAE l x hl)
  have hR0 : 0 ≤ R := mass_nonneg hμ _
  have hE : 0 < mass μ E := by linarith
  have hcF : c ≤ F := by
    rw [hcdef, hFdef, union_mass_eq, firstMoment_eq_sum_count]
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hμ x)
    by_cases h : ∃ l, A l x
    · simp only [h, ite_true]
      have := (count_pos_iff A x).mpr h
      rw [count_eq_card] at this ⊢
      have h1 : 1 ≤ (univ.filter (fun l => A l x)).card := by exact_mod_cast this
      exact_mod_cast h1
    · simp only [h, ite_false]
      exact count_nonneg A x
  set D := max F (mass μ E) with hDdef
  have hD : 0 < D := hF.trans_le (le_max_left _ _)
  -- the common mass of the two laws
  have hmin : c / D ≤ ∑ x, min (mixture μ A x) (cond μ E x) := by
    rw [hcdef, union_mass_eq, sum_div]
    refine sum_le_sum fun x _ => ?_
    by_cases h : ∃ l, A l x
    · simp only [h, ite_true, mul_one]
      obtain ⟨l, hl⟩ := h
      have hcount : 1 ≤ count A x := by
        have := (count_pos_iff A x).mpr ⟨l, hl⟩
        rw [count_eq_card] at this ⊢
        have h1 : 1 ≤ (univ.filter (fun l => A l x)).card := by exact_mod_cast this
        exact_mod_cast h1
      refine le_min ?_ ?_
      · rw [mixture_eq hμ]
        calc
          μ x / D ≤ μ x / F := div_le_div_of_nonneg_left (hμ x) hF (le_max_left _ _)
          _ ≤ μ x * count A x / F :=
            div_le_div_of_nonneg_right (le_mul_of_one_le_right (hμ x) hcount) hF.le
      · unfold cond
        simp only [hAE l x hl, ite_true]
        exact div_le_div_of_nonneg_left (hμ x) hE (le_max_right _ _)
    · simp only [h, ite_false, mul_zero, zero_div]
      exact le_min (mixture_nonneg hμ A hF x) (cond_nonneg hμ E x)
  have htv : tv (mixture μ A) (cond μ E) ≤ 1 - c / D := by
    rw [tv_eq_one_sub_min _ _ (mixture_sum hμ A hF) (cond_sum μ E hE.ne')]
    linarith
  refine htv.trans ?_
  rcases le_total (mass μ E) F with h | h
  · have hDF : D = F := max_eq_left h
    rw [hDF]
    refine le_max_of_le_left ?_
    rw [one_sub_div hF.ne']
    exact div_le_div_of_nonneg_right hFc hF.le
  · have hDE : D = mass μ E := max_eq_right h
    rw [hDE]
    refine le_max_of_le_right ?_
    rw [one_sub_div hE.ne']
    have hnum : mass μ E - c = R := by linarith
    rw [hnum]
    exact div_le_div_of_nonneg_left hR0 (by linarith) (by linarith)

/-- Conditioning on a smaller event moves the law by the relative weight of
the part that is removed. -/
theorem tv_cond_subevent {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) {E E' : Ω → Prop}
    (h : ∀ x, E' x → E x) (hE : 0 < mass μ E) :
    tv (cond μ E) (cond μ E') ≤ mass μ (fun x => E x ∧ ¬E' x) / mass μ E := by
  have hsplit := mass_split μ h
  have hrem0 : 0 ≤ mass μ (fun x => E x ∧ ¬E' x) := mass_nonneg hμ _
  by_cases hE' : mass μ E' = 0
  · -- the smaller event has no weight: the bound is one
    have hrem : mass μ (fun x => E x ∧ ¬E' x) = mass μ E := by linarith
    rw [hrem, div_self hE.ne']
    unfold tv
    have hzero (x : Ω) : cond μ E' x = 0 := by
      unfold cond
      rw [hE', div_zero]
    simp_rw [hzero, sub_zero]
    have habs (x : Ω) : |cond μ E x| = cond μ E x := abs_of_nonneg (cond_nonneg hμ E x)
    simp_rw [habs]
    rw [cond_sum μ E hE.ne']
    norm_num
  · have hE'pos : 0 < mass μ E' := lt_of_le_of_ne (mass_nonneg hμ E') (Ne.symm hE')
    rw [tv_eq_one_sub_min _ _ (cond_sum μ E hE.ne') (cond_sum μ E' hE')]
    have hle : mass μ E' ≤ mass μ E := by linarith
    have hmin : mass μ E' / mass μ E ≤ ∑ x, min (cond μ E x) (cond μ E' x) := by
      have : mass μ E' / mass μ E = ∑ x, (if E' x then μ x else 0) / mass μ E := by
        rw [← sum_div]
        rfl
      rw [this]
      refine sum_le_sum fun x _ => ?_
      by_cases hx : E' x
      · unfold cond
        simp only [hx, h x hx, ite_true]
        exact le_min le_rfl (div_le_div_of_nonneg_left (hμ x) hE'pos hle)
      · simp only [hx, ite_false, zero_div]
        exact le_min (cond_nonneg hμ E x) (cond_nonneg hμ E' x)
    have : 1 - mass μ E' / mass μ E = mass μ (fun x => E x ∧ ¬E' x) / mass μ E := by
      rw [one_sub_div hE.ne']
      congr 1
      linarith
    linarith

end JSS.Conditional
