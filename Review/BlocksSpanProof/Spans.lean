module

public import Review.BlocksLinearProof.Main
public import FiniteMath.ChangingBlocks.Paired

set_option linter.unusedSectionVars false
@[expose] public section

/-! # The functions of the type that the reports show -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace ChangingBlocks

variable {ι : Type*} [Fintype ι]

/-- On the simplex a polynomial of degree at most n is a form of degree n. -/
def isForm (κ : Type*) [Fintype κ] (n : ℕ) (f : (κ → ℝ) → ℝ) : Prop :=
  ∃ w : (Fin n → κ) → ℝ, ∀ q : κ → ℝ, ∑ k, q k = 1 → f q = ∑ x, w x * ∏ j, q (x j)

theorem isForm.succ {κ : Type*} [Fintype κ] {n : ℕ} {f : (κ → ℝ) → ℝ} (h : isForm κ n f) :
    isForm κ (n+1) f := by
  obtain ⟨w, hw⟩ := h
  refine ⟨fun x => w fun i => x i.succ, fun q hq => ?_⟩
  rw [hw q hq, ← (Fin.consEquiv fun _ : Fin (n+1) => κ).sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_succ, Fin.prod_univ_succ, Fin.cons_zero]
  rw [← Finset.mul_sum, ← Finset.sum_mul, hq, one_mul]

theorem isForm.mono {κ : Type*} [Fintype κ] {n m : ℕ} (hn : n ≤ m) {f : (κ → ℝ) → ℝ}
    (h : isForm κ n f) : isForm κ m f := by
  induction hn with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem isForm.sum {κ α : Type*} [Fintype κ] {n : ℕ} (s : Finset α) {f : α → (κ → ℝ) → ℝ}
    (c : α → ℝ) (h : ∀ a ∈ s, isForm κ n (f a)) : isForm κ n fun q => ∑ a ∈ s, c a * f a q := by
  choose! w hw using h
  refine ⟨fun x => ∑ a ∈ s, c a * w a x, fun q hq => ?_⟩
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [hw a ha q hq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem mon_isForm {κ : Type*} [Fintype κ] (a : κ → ℕ) : isForm κ (∑ k, a k) (mon a) := by
  obtain ⟨y, hy⟩ := exists_count _ a rfl
  refine ⟨fun x => if x = y then 1 else 0, fun q _ => ?_⟩
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ite_true]
  rw [prod_count, hy]

theorem poly_isForm {κ : Type*} [Fintype κ] {n : ℕ} (P : MvPolynomial κ ℝ)
    (hP : P.totalDegree ≤ n) : isForm κ n fun q => MvPolynomial.eval q P := by
  have : (fun q => MvPolynomial.eval q P) =
      fun q => ∑ m ∈ P.support, P.coeff m * mon (fun k => m k) q := by
    funext q; rw [MvPolynomial.eval_eq']; rfl
  rw [this]
  refine isForm.sum _ _ fun m hm => (mon_isForm _).mono ?_
  refine le_trans ?_ ((MvPolynomial.le_totalDegree hm).trans hP)
  rw [Finsupp.sum_fintype _ _ (by simp)]

/-- On the simplex the function is a combination of the probabilities of reports. -/
def shown (R : Kind ι) (B : Finset ι) (n : ℕ) (F : (ι → ℝ) → ℝ) : Prop :=
  ∃ c : (Fin n → ι) → ℝ, ∀ p ∈ simplex ι, F p = ∑ x, c x * chance R B x p

theorem shown.sum {R : Kind ι} {B : Finset ι} {n : ℕ} {α : Type*} (s : Finset α)
    {f : α → (ι → ℝ) → ℝ} (c : α → ℝ) (h : ∀ a ∈ s, shown R B n (f a)) :
    shown R B n fun p => ∑ a ∈ s, c a * f a p := by
  choose! w hw using h
  refine ⟨fun x => ∑ a ∈ s, c a * w a x, fun p hp => ?_⟩
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [hw a ha p hp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem shown_of_mul {R : Kind ι} {B : Finset ι} {n : ℕ} {F : (ι → ℝ) → ℝ} (x : Fin n → ι) (a : ℝ)
    (h : ∀ p ∈ simplex ι, F p = a * chance R B x p) : shown R B n F :=
  ⟨fun y => if y = x then a else 0, fun p hp => by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ite_true]; exact h p hp⟩

theorem shown.congr {R : Kind ι} {B : Finset ι} {n : ℕ} {F G : (ι → ℝ) → ℝ} (h : shown R B n F)
    (e : ∀ p ∈ simplex ι, G p = F p) : shown R B n G := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun p hp => (e p hp).trans (hc p hp)⟩

/-- The probability of a report as a polynomial. -/
def chancePoly (R : Kind ι) (B : Finset ι) {n : ℕ} (x : Fin n → ι) : MvPolynomial ι ℝ :=
  ∑ y : Fin n → ι with R B n x y, ∏ j, MvPolynomial.X (y j)

theorem eval_chancePoly (R : Kind ι) (B : Finset ι) {n : ℕ} (x : Fin n → ι) (p : ι → ℝ) :
    MvPolynomial.eval p (chancePoly R B x) = chance R B x p := by
  unfold chancePoly chance
  simp

theorem chancePoly_degree (R : Kind ι) (B : Finset ι) {n : ℕ} (x : Fin n → ι) :
    (chancePoly R B x).totalDegree ≤ n := by
  refine MvPolynomial.totalDegree_finsetSum_le fun y _ => ?_
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => (MvPolynomial.totalDegree_X _).le).trans ?_
  simp

theorem combination_degree {n : ℕ} (R : Kind ι) (B : Finset ι) (c : (Fin n → ι) → ℝ) :
    (∑ x, MvPolynomial.C (c x) * chancePoly R B x).totalDegree ≤ n := by
  refine MvPolynomial.totalDegree_finsetSum_le fun x _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact chancePoly_degree R B x

theorem eval_combination {n : ℕ} (R : Kind ι) (B : Finset ι) (c : (Fin n → ι) → ℝ) (p : ι → ℝ) :
    MvPolynomial.eval p (∑ x, MvPolynomial.C (c x) * chancePoly R B x) =
      ∑ x, c x * chance R B x p := by
  simp [eval_chancePoly]

theorem simplex_perm {p : ι → ℝ} (hp : p ∈ simplex ι) (σ : Equiv.Perm ι) :
    (fun i => p (σ i)) ∈ simplex ι := ⟨fun i => hp.1 _, (Equiv.sum_comp σ p).trans hp.2⟩

/-- All labels: the polynomials of degree at most n. -/
theorem kept_span (n : ℕ) (F : (ι → ℝ) → ℝ) :
    shown kept ∅ n F ↔ ∃ P : MvPolynomial ι ℝ, P.totalDegree ≤ n ∧
      ∀ p ∈ simplex ι, F p = MvPolynomial.eval p P := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨_, combination_degree kept ∅ c, fun p hp => (hc p hp).trans
      (eval_combination kept ∅ c p).symm⟩
  · rintro ⟨P, hP, e⟩
    obtain ⟨w, hw⟩ := poly_isForm P hP
    refine (shown.sum univ w fun x _ => ?_ : shown kept ∅ n fun p => ∑ x, w x * ∏ j, p (x j)).congr
      fun p hp => (e p hp).trans (hw p hp.2)
    refine shown_of_mul x ((univ.filter fun y : Fin n → ι => kept ∅ n x y).card : ℝ)⁻¹ fun p _ => ?_
    rw [chance_kept, inv_mul_cancel_left₀ (size_kept ∅ x), prod_count]

/-- Lost labels: the polynomials of degree at most n that do not change on the simplex when
the slots of B are renamed. -/
theorem lost_span (B : Finset ι) (n : ℕ) (F : (ι → ℝ) → ℝ) :
    shown lost B n F ↔ ∃ P : MvPolynomial ι ℝ, P.totalDegree ≤ n ∧
      (∀ p ∈ simplex ι, F p = MvPolynomial.eval p P) ∧
      ∀ σ : Equiv.Perm ι, (∀ i ∉ B, σ i = i) → ∀ p ∈ simplex ι,
        MvPolynomial.eval (fun i => p (σ i)) P = MvPolynomial.eval p P := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨_, combination_degree lost B c, fun p hp => (hc p hp).trans
      (eval_combination lost B c p).symm, fun σ hσ p _ => ?_⟩
    rw [eval_combination, eval_combination]
    exact Finset.sum_congr rfl fun x _ => by rw [chance_lost_perm hσ x p]
  · rintro ⟨P, hP, e, inv⟩
    obtain ⟨w, hw⟩ := poly_isForm P hP
    set G := LostLabels.renamings (merge B)
    have G0 : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have avg : ∀ p ∈ simplex ι, F p = ∑ x : Fin n → ι,
        ((Fintype.card G : ℝ)⁻¹ * w x) * LostLabels.average (merge B) x p := by
      intro p hp
      have h : ∀ σ : G, F p = ∑ x : Fin n → ι, w x * ∏ j, p (σ.1 (x j)) := by
        intro σ
        rw [e p hp, ← inv σ.1 ((merge_rename B σ.1).mp σ.2) p hp]
        exact hw _ (simplex_perm hp σ.1).2
      have s := Finset.sum_congr rfl fun (σ : G) (_ : σ ∈ univ) => h σ
      rw [Finset.sum_const, card_univ, nsmul_eq_mul, Finset.sum_comm] at s
      rw [eq_comm, ← mul_right_inj' G0, s, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_assoc, mul_inv_cancel_left₀ G0, LostLabels.average, Finset.mul_sum]
    refine (shown.sum univ (fun x => (Fintype.card G : ℝ)⁻¹ * w x) fun x _ => ?_ :
      shown lost B n fun p => ∑ x : Fin n → ι, ((Fintype.card G : ℝ)⁻¹ * w x) *
        LostLabels.average (merge B) x p).congr avg
    refine shown_of_mul x (Fintype.card G / LostLabels.size (merge B) x) fun p _ => ?_
    rw [LostLabels.average_eq, lost_chance]

/-- Pooled blocks: the polynomials of degree at most n in the coordinates outside B. -/
theorem pooled_span (B : Finset ι) (n : ℕ) (F : (ι → ℝ) → ℝ) :
    shown pooled B n F ↔ ∃ P : MvPolynomial {i // i ∉ B} ℝ, P.totalDegree ≤ n ∧
      ∀ p ∈ simplex ι, F p = MvPolynomial.eval (fun i => p i.1) P := by
  constructor
  · intro ⟨c, hc⟩
    -- the total of B is one minus the sum outside
    let S : MvPolynomial {i // i ∉ B} ℝ := 1 - ∑ i, MvPolynomial.X i
    let y : ι → MvPolynomial {i // i ∉ B} ℝ := fun i =>
      if h : i ∈ B then S else MvPolynomial.X ⟨i, h⟩
    have Sd : S.totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
      exact MvPolynomial.totalDegree_finsetSum_le fun _ _ => (MvPolynomial.totalDegree_X _).le
    have yd : ∀ i, (y i).totalDegree ≤ 1 := by
      intro i; simp only [y]; split_ifs
      · exact Sd
      · exact (MvPolynomial.totalDegree_X _).le
    have ye : ∀ p ∈ simplex ι, ∀ i, MvPolynomial.eval (fun i => p i.1) (y i) = spread B p i := by
      intro p hp i
      simp only [y, spread]
      split_ifs with h
      · simp only [S, map_sub, map_one, map_sum, MvPolynomial.eval_X]
        have h1 := Finset.sum_add_sum_compl B p
        rw [hp.2] at h1
        have h2 : ∑ i : {i // i ∉ B}, p i.1 = ∑ i ∈ Bᶜ, p i :=
          (Finset.sum_subtype Bᶜ (fun i => Finset.mem_compl) p).symm
        rw [h2]; linarith
      · rw [MvPolynomial.eval_X]
    refine ⟨∑ x, MvPolynomial.C (c x * (LostLabels.size id fun j => merge B (x j) : ℕ)) *
      ∏ j, y (x j), ?_, fun p hp => ?_⟩
    · refine MvPolynomial.totalDegree_finsetSum_le fun x _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      exact (Finset.sum_le_card_nsmul _ _ 1 fun j _ => yd _).trans (by simp)
    · rw [hc p hp, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul, MvPolynomial.eval_C, map_prod]
      simp only [ye p hp]
      rw [prod_count, mul_assoc, ← pooled_event]
      rfl
  · rintro ⟨P, hP, e⟩
    let f : {i // i ∉ B} → Option ι := fun i => some i.1
    have e1 : ∀ p ∈ simplex ι, F p =
        MvPolynomial.eval (push B p) (MvPolynomial.rename f P) := by
      intro p hp
      rw [e p hp, MvPolynomial.eval_rename]
      congr 1
      exact congrArg _ (funext fun i => (push_some i.2 p).symm)
    obtain ⟨w, hw⟩ := poly_isForm (MvPolynomial.rename f P)
      ((MvPolynomial.totalDegree_rename_le _ _).trans hP)
    refine (shown.sum univ w fun z _ => ?_ :
      shown pooled B n fun p => ∑ z, w z * ∏ j, push B p (z j)).congr
        fun p hp => (e1 p hp).trans (hw _ (push_simplex B hp).2)
    by_cases k : ∃ x : Fin n → ι, ∀ j, merge B (x j) = z j
    · obtain ⟨x, hx⟩ := k
      have pos : ((LostLabels.size id fun j => merge B (x j) : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (LostLabels.size_pos _ _).ne'
      refine shown_of_mul x ((LostLabels.size id fun j => merge B (x j) : ℕ) : ℝ)⁻¹ fun p _ => ?_
      change _ = _ * ∑ y : Fin n → ι with pooled B n x y, ∏ j, p (y j)
      rw [pooled_event, inv_mul_cancel_left₀ pos, ← prod_count]
      exact Finset.prod_congr rfl fun j _ => by rw [← hx j, push_merge]
    · push Not at k
      obtain ⟨j, hj⟩ : ∃ j, ∀ i, merge B i ≠ z j := by
        by_contra no
        push Not at no
        choose x hx using no
        obtain ⟨j, hj⟩ := k x
        exact hj (hx j)
      refine ⟨0, fun p _ => ?_⟩
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      refine Finset.prod_eq_zero (mem_univ j) ?_
      unfold push
      rw [Finset.filter_eq_empty_iff.mpr fun i _ => hj i, Finset.sum_empty]

/-! ## Laws -/

variable {μ ν : Measure (ι → ℝ)}

theorem integral_shown (hμ : isLaw μ) {R : Kind ι} {B : Finset ι} {n : ℕ} {F : (ι → ℝ) → ℝ}
    {c : (Fin n → ι) → ℝ} (h : ∀ p ∈ simplex ι, F p = ∑ x, c x * chance R B x p) :
    ∫ p, F p ∂μ = ∑ x, c x * ∫ p, chance R B x p ∂μ := by
  rw [integral_congr_ae (hμ.2.mono fun p hp => h p hp),
    integral_finsetSum _ fun x _ => (hμ.integrable (by unfold chance; fun_prop)).const_mul _]
  simp only [integral_const_mul]

/-- A polynomial of degree at most n that is symmetric in B on the simplex. -/
def symmetricOn (B : Finset ι) (n : ℕ) (P : MvPolynomial ι ℝ) : Prop :=
  P.totalDegree ≤ n ∧ ∀ σ : Equiv.Perm ι, (∀ i ∉ B, σ i = i) → ∀ p ∈ simplex ι,
    MvPolynomial.eval (fun i => p (σ i)) P = MvPolynomial.eval p P

theorem chancePoly_symmetric (B : Finset ι) {n : ℕ} (x : Fin n → ι) :
    symmetricOn B n (chancePoly lost B x) :=
  ⟨chancePoly_degree _ _ _, fun σ hσ p _ => by
    rw [eval_chancePoly, eval_chancePoly, chance_lost_perm hσ x p]⟩

/-- Two laws have the same reports with lost labels exactly when they give the same integral
to every sum of polynomials, one symmetric polynomial for each block. -/
theorem same_reports_iff (b n : ℕ) (w : Finset ι → ℝ) (hw : isDraw (allBlocks ι b) w)
    (hμ : isLaw μ) (hν : isLaw ν) :
    sameReports lost w n μ ν ↔ ∀ Q : Finset ι → MvPolynomial ι ℝ,
      (∀ B, B.card = b → symmetricOn B n (Q B)) →
      ∫ p, ∑ B ∈ univ.powersetCard b, MvPolynomial.eval p (Q B) ∂μ =
        ∫ p, ∑ B ∈ univ.powersetCard b, MvPolynomial.eval p (Q B) ∂ν := by
  constructor
  · intro h Q hQ
    rw [integral_finsetSum _ fun B _ => eval_integrable hμ (Q B),
      integral_finsetSum _ fun B _ => eval_integrable hν (Q B)]
    refine Finset.sum_congr rfl fun B hB => ?_
    have hB := (Finset.mem_powersetCard.mp hB).2
    obtain ⟨c, hc⟩ := (lost_span B n fun p => MvPolynomial.eval p (Q B)).mpr
      ⟨Q B, (hQ B hB).1, fun _ _ => rfl, (hQ B hB).2⟩
    rw [integral_shown hμ hc, integral_shown hν hc]
    exact Finset.sum_congr rfl fun x _ => by rw [h.chances hw hB x]
  · intro h B x
    unfold report
    by_cases hB : B.card = b
    · have := h (fun C => if C = B then chancePoly lost B x else 0) fun C _ => by
        by_cases e : C = B
        · simp only [e, ite_true]; exact chancePoly_symmetric B x
        · simp only [e, ite_false]; exact ⟨by simp, by simp⟩
      have one : ∀ p, ∑ C ∈ univ.powersetCard b,
          MvPolynomial.eval p (if C = B then chancePoly lost B x else 0) = chance lost B x p := by
        intro p
        rw [Finset.sum_eq_single_of_mem B
          (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB⟩)
          fun C _ ne => by rw [ite_eq_right ne, map_zero], ite_eq_left rfl, eval_chancePoly]
      simp only [one] at this
      rw [this]
    · have : w B = 0 := le_antisymm (not_lt.mp fun p => hB ((hw.2.2 B).mp p)) (hw.1 B)
      rw [this, zero_mul, zero_mul]

/-- The sums of symmetric polynomials are all polynomials of degree at most n exactly
below d(m, b). -/
theorem sums_all (b : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι) (n : ℕ) :
    (∀ P : MvPolynomial ι ℝ, P.totalDegree ≤ n → ∃ Q : Finset ι → MvPolynomial ι ℝ,
      (∀ B, B.card = b → symmetricOn B n (Q B)) ∧
      ∀ p ∈ simplex ι, MvPolynomial.eval p P =
        ∑ B ∈ univ.powersetCard b, MvPolynomial.eval p (Q B)) ↔
      n < degree (Fintype.card ι) b := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨μ, ν, hμ, hν, zero, ne⟩ := hidden_pair (ι := ι) b hb hm.le
    have same : ∀ B : Finset ι, B.card = b → ∀ y : Fin n → ι,
        ∫ p, chance lost B y p ∂μ = ∫ p, chance lost B y p ∂ν := by
      intro B hB y
      have r : readable lost B (univ.filter fun z => lost B n y z) := by
        intro u v h
        simp only [Finset.mem_filter, mem_univ, true_and]
        have tr : ∀ {x y z : Fin n → ι}, lost B n x y → lost B n y z → lost B n x z := by
          rintro x y z ⟨σ, o, h⟩ ⟨τ, o', h'⟩
          refine ⟨τ.trans σ, fun i hi => ?_, fun i => ?_⟩
          · rw [Equiv.trans_apply, o' i hi, o i hi]
          · rw [Equiv.trans_apply, h, h']
        exact ⟨fun a => tr a h, fun a => tr a (lost_symm h)⟩
      have h1 := (le_distance (μ := μ) (ν := ν) r).trans
        ((distance_le_worst lost hB n).trans (zero n).le)
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h1)
    refine ne n (not_lt.mp hn) ?_
    have all : ∀ x : Fin n → ι, moment μ ν (count x) = 0 := by
      intro x
      obtain ⟨Q, hQ, e⟩ := h (∏ j, MvPolynomial.X (x j)) (by
        refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
        exact (Finset.sum_le_card_nsmul _ _ 1 fun j _ => (MvPolynomial.totalDegree_X _).le).trans
          (by simp))
      rw [← seq_moment, gap_congr hμ hν (g := fun p => ∑ B ∈ univ.powersetCard b,
        MvPolynomial.eval p (Q B)) fun p hp => by rw [← e p hp]; simp]
      rw [gap_sum hμ hν (univ.powersetCard b) (f := fun B p => MvPolynomial.eval p (Q B))
        fun B => eval_continuous (Q B)]
      refine Finset.sum_eq_zero fun B hB => ?_
      have hB := (Finset.mem_powersetCard.mp hB).2
      obtain ⟨c, hc⟩ := (lost_span B n fun p => MvPolynomial.eval p (Q B)).mpr
        ⟨Q B, (hQ B hB).1, fun _ _ => rfl, (hQ B hB).2⟩
      unfold gap
      rw [integral_shown hμ hc, integral_shown hν hc, sub_eq_zero]
      exact Finset.sum_congr rfl fun x _ => by rw [same B hB x]
    have t := labelled_total hμ hν n
    unfold total at t
    simp only [all, abs_zero, Finset.sum_const_zero] at t
    linarith
  · intro hn P hP
    obtain ⟨w, hw⟩ := poly_isForm P hP
    have mem : (fun p => ∑ x : Fin n → ι, w x * mon (count x) p) ∈ seenSpan lost b n := by
      have : (fun p => ∑ x : Fin n → ι, w x * mon (count x) p) =
          ∑ x : Fin n → ι, w x • mon (count x) := by
        funext p; simp [Finset.sum_apply]
      rw [this]
      exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (mon_lost hb hn (sum_count x))
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp mem
    refine ⟨fun B => if h : B.card = b then
      ∑ y, MvPolynomial.C (c (⟨B, h⟩, y)) * chancePoly lost B y else 0, fun B hB => ?_,
      fun p hp => ?_⟩
    · simp only [hB, dite_true]
      refine ⟨combination_degree lost B _, fun σ hσ p _ => ?_⟩
      rw [eval_combination, eval_combination]
      exact Finset.sum_congr rfl fun x _ => by rw [chance_lost_perm hσ x p]
    · refine (hw p hp.2).trans ?_
      have h1 := congrFun hc p
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
      simp only [prod_count]
      rw [← h1, Fintype.sum_prod_type]
      symm
      refine Finset.sum_bij' (fun B hB => ⟨B, (Finset.mem_powersetCard.mp hB).2⟩) (fun B _ => B.1)
        (fun _ _ => mem_univ _)
        (fun B _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, B.2⟩)
        (fun _ _ => rfl) (fun _ _ => rfl) fun B hB => ?_
      rw [dite_eq_left (Finset.mem_powersetCard.mp hB).2, eval_combination]

/-- Some coordinate takes at least m/(b-1) values on a nonempty paired set. -/
theorem values (b : ℕ) (hb : 2 ≤ b) (hm : b ≤ Fintype.card ι) (Z : Finset (ι → ℝ)) (s : ℝ)
    (sums : ∀ z ∈ Z, ∑ i, z i = s) (nonempty : Z.Nonempty) (pairs : paired (allBlocks ι b) Z) :
    ∃ i, Fintype.card ι ≤ (Z.image fun z => z i).card * (b-1) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨k, _, top⟩ := (univ : Finset ι).exists_max_image
    (fun i => (Z.image fun z => z i).card) univ_nonempty
  refine ⟨k, ?_⟩
  by_contra no
  obtain ⟨i, _, hi⟩ := many_values hb (T := (univ : Finset ι)) (v := (Z.image fun z => z k).card) (by rw [card_univ]; omega) sums
    nonempty fun z hz B _ hB => pairs z hz B hB
  have := top i (mem_univ i)
  omega

end ChangingBlocks
